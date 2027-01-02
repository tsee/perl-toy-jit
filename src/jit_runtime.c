#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_runtime.h"
#include "jit_sub.h"
#include "jit_stateful_sub.h"

#if defined(__GNUC__) || defined(__clang__)
static U32
jit_atomic_load_u32(const U32 *p)
{
    return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}
static void
jit_atomic_store_u32(U32 *p, U32 v)
{
    __atomic_store_n(p, v, __ATOMIC_RELEASE);
}
#else
static U32
jit_atomic_load_u32(const volatile U32 *p)
{
    return *p;
}
static void
jit_atomic_store_u32(volatile U32 *p, U32 v)
{
    *p = v;
}
#endif

#define JIT_INITIAL_BUCKETS 1024

static U32    g_disabled_threads  = 0;
static bool   g_abi_ok            = FALSE;
static bool   g_enabled           = FALSE;
static bool   g_hooks_installed   = FALSE;
static U32    g_threshold         = 50;
static UV     g_max_code_bytes    = (UV)32 * 1024 * 1024;
static U32    g_trace_flags       = 0;
static char   g_trace_filter[160] = "";

static peep_t        g_orig_rpeepp     = NULL;
static Perl_ophook_t g_orig_opfreehook = NULL;

static UV g_rpeep_calls           = 0;
static UV g_opfree_calls          = 0;
static UV g_candidates_registered = 0;
static UV g_regions_compiled      = 0;
static UV g_regions_rejected      = 0;
static UV g_regions_disabled      = 0;
static UV g_entry_bailouts        = 0;
static UV g_mid_deopts            = 0;
static UV g_cold_exits            = 0;
static UV g_arena_bytes_mapped    = 0;
static UV g_code_bytes_used       = 0;

static JitEntry   **g_buckets       = NULL;
static size_t       g_num_buckets   = 0;
static size_t       g_num_entries   = 0;

static JitSubSlot **g_slot_buckets     = NULL;
static size_t       g_num_slot_buckets = 0;
static U32          g_num_slots        = 0;

static JitStatefulFrame *g_stateful_frame   = NULL;
static U8                g_loop_catch_throw = 0;
static I32               g_pending_jmp_ret  = 0;
static bool              g_top_ssub_bypass  = FALSE;

static JitRejectBucket g_rejects[JIT_MAX_REJECT_BUCKETS];
static U32             g_num_rejects = 0;

#ifdef USE_ITHREADS
static perl_mutex       g_table_mutex;
static bool             g_mutex_inited = FALSE;
#  define JIT_LOCK()    do { if (g_mutex_inited) MUTEX_LOCK(&g_table_mutex); } while (0)
#  define JIT_UNLOCK()  do { if (g_mutex_inited) MUTEX_UNLOCK(&g_table_mutex); } while (0)
#else
#  define JIT_LOCK()    NOOP
#  define JIT_UNLOCK()  NOOP
#endif

#ifdef MULTIPLICITY
static PerlInterpreter *g_owner_thx = NULL;
#endif

static size_t
jit_hash_op(const OP *op, size_t mask)
{
    uintptr_t x = (uintptr_t)op;
    x ^= x >> 33;
    x *= (uintptr_t)0xff51afd7ed558ccdULL;
    x ^= x >> 33;
    return (size_t)x & mask;
}

static void
jit_table_init_locked(void)
{
    if (!g_buckets) {
        g_num_buckets = JIT_INITIAL_BUCKETS;
        g_buckets = (JitEntry **)calloc(g_num_buckets, sizeof(JitEntry *));
    }
}

static void
jit_table_rehash_locked(void)
{
    size_t new_cap = g_num_buckets * 2;
    JitEntry **new_buckets = (JitEntry **)calloc(new_cap, sizeof(JitEntry *));
    size_t i;
    if (!new_buckets) {
        return;
    }
    for (i = 0; i < g_num_buckets; i++) {
        JitEntry *e = g_buckets[i];
        while (e) {
            JitEntry *next = e->next;
            size_t b = jit_hash_op(e->entry_op, new_cap - 1);
            e->next = new_buckets[b];
            new_buckets[b] = e;
            e = next;
        }
    }
    free(g_buckets);
    g_buckets = new_buckets;
    g_num_buckets = new_cap;
}

static JitEntry *
jit_table_find_locked(const OP *op)
{
    size_t b;
    JitEntry *e;
    if (!g_buckets || g_num_buckets == 0) {
        return NULL;
    }
    b = jit_hash_op(op, g_num_buckets - 1);
    for (e = g_buckets[b]; e != NULL; e = e->next) {
        if (e->entry_op == op) {
            return e;
        }
    }
    return NULL;
}

void
jit_region_retain(JitRegion *reg)
{
    if (reg) {
        reg->refcnt++;
    }
}

void
jit_region_release(pTHX_ JitRegion *reg, bool release_svs)
{
    if (!reg) {
        return;
    }
    if (reg->refcnt > 1) {
        reg->refcnt--;
        return;
    }
    reg->sub_alive = 0;
    if (reg->pinned_sub_regs) {
        U16 i;
        for (i = 0; i < reg->num_pinned_sub_regs; i++) {
            if (reg->pinned_sub_regs[i]) {
                jit_region_release(aTHX_ reg->pinned_sub_regs[i], release_svs);
            }
        }
        free(reg->pinned_sub_regs);
        reg->pinned_sub_regs = NULL;
        reg->num_pinned_sub_regs = 0;
    }
    if (release_svs && !PL_dirty && reg->call_guards) {
        U16 i;
        for (i = 0; i < reg->num_call_guards; i++) {
            if (reg->call_guards[i].cv) {
                SV *gsv = (SV *)reg->call_guards[i].cv;
                if (UNLIKELY(g_loop_catch_throw)) sv_2mortal(gsv);
                else SvREFCNT_dec_NN(gsv);
            }
        }
    }
    if (release_svs && !PL_dirty && reg->cclass_specs) {
        U16 i;
        for (i = 0; i < reg->num_cclass_specs; i++) {
            if (reg->cclass_specs[i].expected_rx) {
                SV *rsv = (SV *)reg->cclass_specs[i].expected_rx;
                if (UNLIKELY(g_loop_catch_throw)) sv_2mortal(rsv);
                else ReREFCNT_dec(reg->cclass_specs[i].expected_rx);
            }
            if (reg->cclass_specs[i].priv_rx) {
                SV *rsv = (SV *)reg->cclass_specs[i].priv_rx;
                if (UNLIKELY(g_loop_catch_throw)) sv_2mortal(rsv);
                else ReREFCNT_dec(reg->cclass_specs[i].priv_rx);
            }
        }
    }
    if (release_svs && !PL_dirty && reg->tok_rx_specs) {
        U16 i;
        for (i = 0; i < reg->num_tok_rx_specs; i++) {
            if (reg->tok_rx_specs[i].expected_rx) {
                SV *rsv = (SV *)reg->tok_rx_specs[i].expected_rx;
                if (UNLIKELY(g_loop_catch_throw)) sv_2mortal(rsv);
                else ReREFCNT_dec(reg->tok_rx_specs[i].expected_rx);
            }
            if (reg->tok_rx_specs[i].priv_rx) {
                SV *rsv = (SV *)reg->tok_rx_specs[i].priv_rx;
                if (UNLIKELY(g_loop_catch_throw)) sv_2mortal(rsv);
                else ReREFCNT_dec(reg->tok_rx_specs[i].priv_rx);
            }
        }
    }
    if (release_svs && !PL_dirty && reg->pinned_svs) {
        U16 i;
        for (i = 0; i < reg->num_pinned_svs; i++) {
            if (reg->pinned_svs[i]) {
                if (UNLIKELY(g_loop_catch_throw)) sv_2mortal(reg->pinned_svs[i]);
                else SvREFCNT_dec_NN(reg->pinned_svs[i]);
            }
        }
    }
    if (reg->perl_call_sites) {
        U16 i;
        for (i = 0; i < reg->num_perl_call_sites; i++) {
            U8 k;
            if (reg->perl_call_sites[i].sub_slot) {
                jit_sub_slot_release(reg->perl_call_sites[i].sub_slot);
            }
            for (k = 0; k < JIT_METHOD_PIC_SIZE; k++) {
                JitMethodPicEntry *pe = &reg->perl_call_sites[i].pic[k];
                if (pe->sub_slot) {
                    jit_sub_slot_release(pe->sub_slot);
                }
                if (release_svs && !PL_dirty && pe->stash) {
                    SV *st_sv = (SV *)pe->stash;
                    if (UNLIKELY(g_loop_catch_throw)) sv_2mortal(st_sv);
                    else SvREFCNT_dec_NN(st_sv);
                }
            }
        }
    }
    if (reg->stateful_loop_sites) {
        U16 i;
        for (i = 0; i < reg->num_stateful_loop_sites; i++) {
            if (reg->stateful_loop_sites[i].cached_reg) {
                jit_region_release(aTHX_ reg->stateful_loop_sites[i].cached_reg, release_svs);
            }
        }
        free(reg->stateful_loop_sites);
        reg->stateful_loop_sites = NULL;
        reg->num_stateful_loop_sites = 0;
    }
    free(reg->snapshots);
    free(reg->slots_buf);
    free(reg->call_guards);
    free(reg->cclass_specs);
    free(reg->tok_rx_specs);
    free(reg->trans_specs);
    free(reg->subst_specs);
    free(reg->perl_call_sites);
    free(reg->anon_sites);
    free(reg->isa_pics);
    free(reg->pinned_svs);
    free(reg->stateful_locals);
    free(reg);
}

JitRegion *
jit_runtime_lookup_op_region(pTHX_ OP *entry_op)
{
    JitEntry *e;
    JitRegion *res = NULL;
    PERL_UNUSED_CONTEXT;
    if (!entry_op || !jit_runtime_is_enabled()) {
        return NULL;
    }
    JIT_LOCK();
    e = jit_table_find_locked(entry_op);
    if (e && e->state == JIT_STATE_COMPILED && e->region
        && e->region->code_fn && e->region->sub_alive
        && e->region->deopt_count < JIT_MAX_ENTRY_DEOPTS) {
        res = e->region;
    }
    JIT_UNLOCK();
    return res;
}

OP *
jit_cv_first_op(CV *cv)
{
    OP *first;
    if (!cv || SvTYPE((SV *)cv) != SVt_PVCV || CvISXSUB(cv)
        || CvCLONE(cv) || CvLVALUE(cv) || CvCONST(cv)
        || !CvSTART(cv) || !CvROOT(cv)) {
        return NULL;
    }
    first = CvSTART(cv);
    while (first && (first->op_type == OP_NEXTSTATE || first->op_type == OP_NULL)) {
        first = first->op_next;
    }
    return first;
}

static JitSubSlot *
jit_slot_find_locked(const OP *first_op)
{
    size_t b;
    JitSubSlot *s;
    if (!g_slot_buckets || g_num_slot_buckets == 0 || !first_op) {
        return NULL;
    }
    b = jit_hash_op(first_op, g_num_slot_buckets - 1);
    for (s = g_slot_buckets[b]; s != NULL; s = s->next) {
        if (s->first_op == first_op) {
            return s;
        }
    }
    return NULL;
}

static void
jit_slot_rehash_locked(void)
{
    size_t new_cap = g_num_slot_buckets * 2;
    JitSubSlot **nb = (JitSubSlot **)calloc(new_cap, sizeof(JitSubSlot *));
    size_t i;
    if (!nb) {
        return;
    }
    for (i = 0; i < g_num_slot_buckets; i++) {
        JitSubSlot *s = g_slot_buckets[i];
        while (s) {
            JitSubSlot *nxt = s->next;
            size_t b = jit_hash_op(s->first_op, new_cap - 1);
            s->next = nb[b];
            nb[b]   = s;
            s       = nxt;
        }
    }
    free(g_slot_buckets);
    g_slot_buckets     = nb;
    g_num_slot_buckets = new_cap;
}

JitSubSlot *
jit_sub_slot_get_or_create(pTHX_ OP *first_op, CV *cv)
{
    JitSubSlot *s;
    bool is_cloned;
    if (!first_op || !cv || SvTYPE((SV *)cv) != SVt_PVCV
        || CvCLONE(cv) || !CvROOT(cv)) {
        return NULL;
    }
    is_cloned = CvCLONED(cv) ? TRUE : FALSE;
    JIT_LOCK();
    if (!g_slot_buckets) {
        g_num_slot_buckets = 64;
        g_slot_buckets = (JitSubSlot **)calloc(g_num_slot_buckets, sizeof(JitSubSlot *));
        if (!g_slot_buckets) {
            g_num_slot_buckets = 0;
            JIT_UNLOCK();
            return NULL;
        }
    }
    s = jit_slot_find_locked(first_op);
    if (!s) {
        JitEntry *e;
        size_t b;
        if (((size_t)g_num_slots + 1) * 4 > g_num_slot_buckets * 3) {
            jit_slot_rehash_locked();
        }
        s = (JitSubSlot *)calloc(1, sizeof(JitSubSlot));
        if (!s) {
            JIT_UNLOCK();
            return NULL;
        }
        s->first_op    = first_op;
        s->callee_cv   = is_cloned ? NULL : cv;
        s->cv_root     = CvROOT(cv);
        s->refcnt      = 1; /* table ref */
        s->sub_gen     = PL_sub_generation;
        s->in_table    = 1;
        s->is_cloned   = is_cloned ? 1 : 0;
        s->lw_frame.cv = is_cloned ? NULL : cv;
        /* If first_op is already compiled as an eligible loop-wrapper, bind now */
        if (!is_cloned) {
            e = jit_table_find_locked(first_op);
            if (e && e->state == JIT_STATE_COMPILED && e->region && e->region->sub_alive) {
                if (e->region->loop_sub_eligible) {
                    s->kind   = JIT_SLOT_LOOP_WRAPPER;
                    s->region = e->region;
                }
            }
        }
        b = jit_hash_op(first_op, g_num_slot_buckets - 1);
        s->next = g_slot_buckets[b];
        g_slot_buckets[b] = s;
        jit_atomic_store_u32(&g_num_slots, g_num_slots + 1);
    }
    else if (is_cloned) {
        /* Distinct CvCLONED closures sharing the same CvROOT share one JitSubSlot */
        if (!s->is_cloned || s->cv_root != CvROOT(cv)) {
            JIT_UNLOCK();
            return NULL;
        }
    }
    else if (s->is_cloned || s->callee_cv != cv) {
        JIT_UNLOCK();
        return NULL;
    }
    s->refcnt++; /* caller ref */
    JIT_UNLOCK();
    return s;
}

void
jit_sub_slot_release(JitSubSlot *slot)
{
    bool do_free = FALSE;
    if (!slot) {
        return;
    }
    JIT_LOCK();
    if (slot->refcnt > 0 && --slot->refcnt == 0) {
        do_free = TRUE;
    }
    JIT_UNLOCK();
    if (do_free) {
        free(slot);
    }
}

void
jit_sub_slot_publish(pTHX_ OP *first_op, JitRegion *reg, U8 kind,
                     JitStatefulSubFn stateful_fn)
{
    JitSubSlot *s;
    if (!first_op || !reg) {
        return;
    }
    JIT_LOCK();
    s = jit_slot_find_locked(first_op);
    if (s) {
        s->kind        = kind;
        s->region      = reg;
        s->stateful_fn = stateful_fn;
        s->sub_gen     = PL_sub_generation;
    }
    JIT_UNLOCK();
}

JitRegion *
jit_sub_slot_claim_or_attach_stateful(pTHX_ JitSubSlot *slot,
                                      JitRegion *new_reg,
                                      JitStatefulSubFn stateful_fn)
{
    JitRegion *res = NULL;
    PERL_UNUSED_CONTEXT;
    if (!slot) {
        return NULL;
    }
    JIT_LOCK();
    if (slot->in_table && !jit_atomic_load_u32(&g_disabled_threads)) {
        if (slot->kind == JIT_SLOT_STATEFUL_SUB && slot->region
            && slot->region->sub_alive && slot->stateful_fn) {
            slot->region->refcnt++;
            res = slot->region;
        }
        else if (new_reg && stateful_fn && slot->kind == JIT_SLOT_NONE) {
            slot->kind          = JIT_SLOT_STATEFUL_SUB;
            slot->region        = new_reg;
            slot->owns_region   = 1;
            slot->compile_tried = 1;
            slot->stateful_fn   = stateful_fn;
            slot->sub_gen       = PL_sub_generation;
            new_reg->refcnt++; /* 1 ref for slot, caller keeps its own ref */
            res = new_reg;
        }
    }
    JIT_UNLOCK();
    return res;
}

typedef struct JitTopOuterCx {
    struct JitTopOuterCx *prev;
    JitStatefulRet       *sret;
    CV                   *cv;
    PAD                  *cv_pad;
    OP                   *deopt_op;
    SV                  **extra_argv;
    SSize_t               extra_argc;
    I32                   cxix;
    I32                   old_depth;
    bool                  has_locals;
    bool                  popped;
} JitTopOuterCx;

#define JIT_SSUB_DEOPT_RESUME_OP 4

static JitTopOuterCx *g_top_outer_cx = NULL;

static void
jit_region_disable_adaptive(pTHX_ JitRegion *reg, const char *why)
{
    JitEntry *entry;
    bool did_disable = FALSE;
    if (!reg || jit_atomic_load_u32(&g_disabled_threads)) {
        return;
    }
    JIT_LOCK();
    if (reg->sub_alive) {
        reg->sub_alive = 0;
        if (reg->entry_op && reg->orig_ppaddr
            && reg->entry_op->op_ppaddr != reg->orig_ppaddr) {
            reg->entry_op->op_ppaddr = reg->orig_ppaddr;
            did_disable = TRUE;
        }
        if (reg->entry_op) {
            entry = jit_table_find_locked(reg->entry_op);
            if (entry && entry->region == reg) {
                entry->state = JIT_STATE_DEOPTED;
            }
        }
        if (did_disable) {
            g_regions_disabled++;
        }
    }
    JIT_UNLOCK();
    if (did_disable && UNLIKELY(g_trace_flags & JIT_TRACE_DEOPT)) {
        const char *f = PL_curcop ? CopFILE(PL_curcop) : "?";
        if (jit_runtime_trace_match(f)) {
            fprintf(stderr,
                    "[jit:disable] reason=%s normal=%u cold=%u bail=%u at %s:%ld\n",
                    why ? why : "adaptive",
                    (unsigned)reg->normal_exits,
                    (unsigned)reg->cold_exit_count,
                    (unsigned)reg->ssub_bailouts,
                    f ? f : "?", PL_curcop ? (long)CopLINE(PL_curcop) : 0L);
        }
    }
}

void
jit_runtime_record_mapgrep_deopt(pTHX_ JitRegion *reg)
{
    g_mid_deopts++;
    if (reg && reg->sub_alive) {
        reg->deopt_count++;
        if (reg->deopt_count >= JIT_MAX_MID_DEOPTS) {
            jit_region_disable_adaptive(aTHX_ reg, "mapgrep_deopt");
        }
    }
}

static void
jit_ssub_record_outcome(pTHX_ JitRegion *reg, bool did_deopt)
{
    if (!reg || !reg->sub_alive) {
        return;
    }
    if (LIKELY(!did_deopt)) {
        reg->normal_exits++;
        return;
    }
    reg->cold_exit_count++;
    if ((reg->cold_exit_count >= JIT_MAX_CONSEC_SSUB_DEOPTS && reg->normal_exits == 0)
        || (reg->cold_exit_count >= JIT_MIN_ADAPTIVE_SSUB_DEOPTS
            && reg->cold_exit_count * 3 >= (reg->normal_exits + reg->cold_exit_count))) {
        jit_region_disable_adaptive(aTHX_ reg, "ssub_deopt_storm");
    }
}

static void
jit_ssub_record_bailout(pTHX_ JitRegion *reg)
{
    if (!reg || !reg->sub_alive) {
        return;
    }
    reg->ssub_bailouts++;
    if (reg->ssub_bailouts >= JIT_MIN_ADAPTIVE_SSUB_BAIL
        && reg->ssub_bailouts * 2 >= (reg->normal_exits + reg->ssub_bailouts)) {
        jit_region_disable_adaptive(aTHX_ reg, "ssub_bail_storm");
    }
}

bool
jit_ssub_slurp_hv(pTHX_ SV *hv_sv, const JitStatefulRet *ret, U8 first_idx)
{
    HV *hv;
    bool from_extra;
    SSize_t n, k;

    if (!hv_sv || !ret || SvTYPE(hv_sv) != SVt_PVHV
        || SvMAGICAL(hv_sv) || SvREADONLY(hv_sv)) {
        return FALSE;
    }
    hv = (HV *)hv_sv;
    from_extra = (g_top_outer_cx && g_top_outer_cx->sret == ret
                  && g_top_outer_cx->extra_argv != NULL) ? TRUE : FALSE;
    if (from_extra) {
        n = g_top_outer_cx->extra_argc;
    }
    else {
        n = (ret->argc > first_idx) ? (SSize_t)(ret->argc - first_idx) : 0;
    }
    if (n < 0 || (n & 1) != 0) {
        return FALSE;
    }
    /* Validate all keys and values before mutating hv so bailout is atomic */
    if (from_extra) {
        SV **argv = g_top_outer_cx->extra_argv;
        for (k = 0; k < n; k += 2) {
            SV *ksv = argv[k];
            SV *vsv = argv[k + 1];
            if (!ksv || !SvOK(ksv) || SvROK(ksv) || SvGMAGICAL(ksv) || SvAMAGIC(ksv)) {
                return FALSE;
            }
            if (vsv && SvGMAGICAL(vsv)) {
                return FALSE;
            }
        }
        hv_clear(hv);
        if (n > 8) {
            hv_ksplit(hv, (IV)(n / 2));
        }
        for (k = 0; k < n; k += 2) {
            SV *ksv = argv[k];
            SV *vsv = argv[k + 1];
            SV *vcopy = vsv ? newSVsv(vsv) : newSV(0);
            if (!hv_store_ent(hv, ksv, vcopy, 0)) {
                SvREFCNT_dec(vcopy);
            }
        }
    }
    else {
        for (k = 0; k < n; k += 2) {
            U8 ki = (U8)(first_idx + k);
            U8 vi = (U8)(first_idx + k + 1);
            U8 kt = ret->arg_types[ki];
            U8 vt = ret->arg_types[vi];
            if (kt == 4) {
                SV *ksv = ret->args[ki].sv;
                if (!ksv || !SvOK(ksv) || SvROK(ksv) || SvGMAGICAL(ksv) || SvAMAGIC(ksv)) {
                    return FALSE;
                }
            }
            else if (kt != 1 && kt != 2 && kt != 3) {
                return FALSE;
            }
            if (vt == 4) {
                SV *vsv = ret->args[vi].sv;
                if (vsv && SvGMAGICAL(vsv)) {
                    return FALSE;
                }
            }
            else if (vt != 1 && vt != 2 && vt != 3) {
                return FALSE;
            }
        }
        hv_clear(hv);
        for (k = 0; k < n; k += 2) {
            U8 ki = (U8)(first_idx + k);
            U8 vi = (U8)(first_idx + k + 1);
            U8 kt = ret->arg_types[ki];
            U8 vt = ret->arg_types[vi];
            SV *ksv;
            SV *vcopy;
            if (kt == 4) {
                ksv = ret->args[ki].sv;
            }
            else if (kt == 1) {
                ksv = sv_2mortal(newSViv(ret->args[ki].iv));
            }
            else if (kt == 2) {
                ksv = sv_2mortal(newSVnv(ret->args[ki].nv));
            }
            else {
                ksv = ret->args[ki].iv ? &PL_sv_yes : &PL_sv_no;
            }
            if (vt == 4) {
                SV *vsv = ret->args[vi].sv;
                vcopy = vsv ? newSVsv(vsv) : newSV(0);
            }
            else if (vt == 1) {
                vcopy = newSViv(ret->args[vi].iv);
            }
            else if (vt == 2) {
                vcopy = newSVnv(ret->args[vi].nv);
            }
            else {
                vcopy = newSVsv(ret->args[vi].iv ? &PL_sv_yes : &PL_sv_no);
            }
            if (!hv_store_ent(hv, ksv, vcopy, 0)) {
                SvREFCNT_dec(vcopy);
            }
        }
    }
    return TRUE;
}

OP *
jit_stateful_top_dispatch(pTHX_ JitRegion *reg)
{
    I32 cxix;
    PERL_CONTEXT *cx;
    CV *cv;
    AV *av;
    U8 gimme;
    I32 old_depth;
    SSize_t actual_argc;
    SSize_t ai;
    U8 i, n_pinned;
    OP *retop;
    PAD *cv_pad, *prev_pad;
    JitStatefulRet sret;
    SV *pinned_args[JIT_STATEFUL_MAX_ARGS];
    JitTopOuterCx top_cx;
    bool has_locals;
    bool is_slurp_hv;
    I32 rc;

    if (UNLIKELY(!reg || !reg->sub_inner_fn || !reg->sub_alive
                 || g_top_ssub_bypass || g_stateful_frame != NULL
                 || g_loop_catch_throw != 0
                 || PL_perldb || PL_sig_pending || PL_dirty
                 || jit_atomic_load_u32(&g_disabled_threads)
#ifndef NO_TAINT_SUPPORT
                 || PL_tainting
#endif
                 || cxstack_ix < 0)) {
        return reg->orig_ppaddr(aTHX);
    }
#ifdef PERL_RC_STACK
    if (UNLIKELY(!(SvFLAGS(PL_curstack) & SVpav_REAL)
                 || PL_curstackinfo->si_stack_nonrc_base != 0)) {
        return reg->orig_ppaddr(aTHX);
    }
#endif
    cxix = cxstack_ix;
    cx   = &cxstack[cxix];
    if (UNLIKELY(CxTYPE(cx) != CXt_SUB || CxMULTICALL(cx) || !CxHASARGS(cx))) {
        jit_ssub_record_bailout(aTHX_ reg);
        return reg->orig_ppaddr(aTHX);
    }
    cv = cx->blk_sub.cv;
    if (UNLIKELY(!cv || SvTYPE((SV *)cv) != SVt_PVCV || CvISXSUB(cv)
                 || CvCLONE(cv) || CvLVALUE(cv) || CvCONST(cv)
                 || CvROOT(cv) != reg->sub_cv_root)) {
        jit_ssub_record_bailout(aTHX_ reg);
        return reg->orig_ppaddr(aTHX);
    }
    if (!(reg->sub_flags & JIT_SUB_CLONED_OK) && UNLIKELY(cv != reg->sub_cv)) {
        jit_ssub_record_bailout(aTHX_ reg);
        return reg->orig_ppaddr(aTHX);
    }
    old_depth = cx->blk_sub.olddepth;
    if (UNLIKELY(old_depth < 0)) {
        return reg->orig_ppaddr(aTHX);
    }
    if (UNLIKELY(old_depth > 0)) {
        I32 jx;
        for (jx = cxix - 1; jx >= 0; jx--) {
            if (CxTYPE(&cxstack[jx]) == CXt_SUB && cxstack[jx].blk_sub.cv == cv) {
                return reg->orig_ppaddr(aTHX);
            }
        }
    }
    gimme = cx->blk_gimme;
    if (UNLIKELY(gimme == G_LIST && (reg->sub_flags & JIT_SUB_HAS_TAIL_RET))) {
        jit_ssub_record_bailout(aTHX_ reg);
        return reg->orig_ppaddr(aTHX);
    }
    has_locals = (reg->num_stateful_locals > 0 || (reg->sub_flags & JIT_SUB_CLONED_OK))
                 ? TRUE : FALSE;
    if (has_locals) {
        PADLIST *pl = CvPADLIST(cv);
        I32 new_d = old_depth + 1;
        if (UNLIKELY(!pl || new_d > PadlistMAX(pl) || !PadlistARRAY(pl)[new_d])) {
            return reg->orig_ppaddr(aTHX);
        }
    }

    av = GvAV(PL_defgv);
    if (UNLIKELY(!av
                 || (SvFLAGS(av) & (SVTYPEMASK | SVs_GMG | SVs_SMG | SVs_RMG | SVf_AMAGIC)) != SVt_PVAV)) {
        jit_ssub_record_bailout(aTHX_ reg);
        return reg->orig_ppaddr(aTHX);
    }
    actual_argc = AvFILLp(av) + 1;
    if (actual_argc < 0) actual_argc = 0;
    is_slurp_hv = (reg->sub_flags & JIT_SUB_SLURP_HV) ? TRUE : FALSE;
    if (is_slurp_hv) {
        if (actual_argc > (SSize_t)reg->sub_argc
            && UNLIKELY(((actual_argc - (SSize_t)reg->sub_argc) & 1) != 0)) {
            jit_ssub_record_bailout(aTHX_ reg);
            return reg->orig_ppaddr(aTHX);
        }
    }
    else if (UNLIKELY(actual_argc > JIT_STATEFUL_MAX_ARGS)) {
        jit_ssub_record_bailout(aTHX_ reg);
        return reg->orig_ppaddr(aTHX);
    }
    if ((reg->sub_flags & JIT_SUB_EXACT_ARITY)
        && UNLIKELY(actual_argc < (SSize_t)reg->sub_min_argc
                    || actual_argc > (SSize_t)reg->sub_argc)) {
        jit_ssub_record_bailout(aTHX_ reg);
        return reg->orig_ppaddr(aTHX);
    }
    if (actual_argc > 0 && UNLIKELY(!AvARRAY(av))) {
        return reg->orig_ppaddr(aTHX);
    }
    for (ai = 0; ai < actual_argc; ai++) {
        SV *arg = AvARRAY(av)[ai];
        if (arg && UNLIKELY(SvGMAGICAL(arg))) {
            jit_ssub_record_bailout(aTHX_ reg);
            return reg->orig_ppaddr(aTHX);
        }
    }

    n_pinned = is_slurp_hv
        ? (U8)((actual_argc < (SSize_t)reg->sub_argc) ? actual_argc : (SSize_t)reg->sub_argc)
        : (U8)actual_argc;

    /* Keep CXt_SUB live on PL_cxstack while stateful_fn runs so caller()
     * in any outgoing Perl call-out sees the exact frame depth and metadata. */
    sret.sv        = NULL;
    sret.push_av   = NULL;
    sret.callee_cv = cv;
    sret.want      = (gimme == G_VOID) ? 0 : ((gimme == G_LIST) ? 2 : 1);
    sret.argc      = n_pinned;
    sret.did_deopt = 0;
    for (i = 0; i < n_pinned; i++) {
        SV *arg = AvARRAY(av)[i];
        if (!arg) arg = &PL_sv_undef;
        SvREFCNT_inc_simple_void_NN(arg);
        pinned_args[i]    = arg;
        sret.arg_types[i] = 4; /* JT_SV */
        sret.args[i].sv   = arg;
    }

    SvREFCNT_inc_simple_void_NN((SV *)cv);
    reg->refcnt++;
    retop    = cx->blk_sub.retop;
    cv_pad   = PL_comppad;
    prev_pad = cx->blk_sub.prevcomppad;

    top_cx.prev       = g_top_outer_cx;
    top_cx.sret       = &sret;
    top_cx.cv         = cv;
    top_cx.cv_pad     = cv_pad;
    top_cx.deopt_op   = NULL;
    top_cx.extra_argv = (is_slurp_hv && actual_argc > (SSize_t)reg->sub_argc)
                        ? (AvARRAY(av) + reg->sub_argc) : NULL;
    top_cx.extra_argc = (is_slurp_hv && actual_argc > (SSize_t)reg->sub_argc)
                        ? (actual_argc - (SSize_t)reg->sub_argc) : 0;
    top_cx.cxix       = cxix;
    top_cx.old_depth  = old_depth;
    top_cx.has_locals = has_locals;
    top_cx.popped     = FALSE;
    g_top_outer_cx    = &top_cx;

    if (has_locals) {
        /* stateful_fn increments CvDEPTH and switches PL_comppad on entry */
        CvDEPTH(cv) = old_depth;
        PL_comppad  = prev_pad;
        PL_curpad   = prev_pad ? PadARRAY(prev_pad) : NULL;
    }

    rc = ((JitStatefulSubFn)reg->sub_inner_fn)(aTHX_ &sret);
    g_top_outer_cx = top_cx.prev;

    if (UNLIKELY(rc == JIT_SSUB_DEOPT_RESUME_OP && top_cx.deopt_op != NULL)) {
        /* Direct-to-Perl deopt: CXt_SUB, locals, marks, and stack are already
         * materialized on Perl's active runloop — return deopt_op directly with
         * ZERO nested CALLRUNOPS / JMPENV (preserves non-local last/next/redo!). */
        OP *resume_op = top_cx.deopt_op;
        JitPpFn orig_fn = reg->orig_ppaddr;
        OP *entry_op = reg->entry_op;
        jit_ssub_record_outcome(aTHX_ reg, TRUE);
        jit_region_release(aTHX_ reg, TRUE);
        SvREFCNT_dec_NN((SV *)cv);
        for (i = 0; i < n_pinned; i++) {
            if (LIKELY(SvREFCNT(pinned_args[i]) > 1)) {
                SvREFCNT_dec_NN(pinned_args[i]);
            }
            else {
                SAVEFREESV(pinned_args[i]);
            }
        }
        PL_op = resume_op;
        if (UNLIKELY(resume_op == entry_op)) {
            return orig_fn(aTHX);
        }
        return resume_op;
    }

    if (LIKELY(rc > 0)) {
        SV *ret_sv = NULL;
        bool need_slow_copy = FALSE;
        bool push_ret = (gimme == G_SCALAR || (gimme == G_LIST && rc == 1)) ? TRUE : FALSE;
        jit_ssub_record_outcome(aTHX_ reg, sret.did_deopt ? TRUE : FALSE);
        if (push_ret) {
            SV *r = (rc == 1 && sret.sv) ? sret.sv : &PL_sv_undef;
            if (SvTEMP(r) && SvREFCNT(r) == 1 && !SvMAGICAL(r)) {
                ret_sv = r;
            }
            else if (!SvMAGICAL(r)) {
                ret_sv = sv_mortalcopy(r);
            }
            else {
                ret_sv = r;
                need_slow_copy = TRUE;
            }
        }
        if (!top_cx.popped) {
            if (has_locals) {
                CvDEPTH(cv) = old_depth + 1;
                PL_comppad  = cv_pad;
                PL_curpad   = cv_pad ? PadARRAY(cv_pad) : NULL;
            }
            cx = &cxstack[cxix];
            rpp_popfree_to(PL_stack_base + cx->blk_oldsp);
            if (PL_savestack_ix > cx->blk_oldsaveix) {
                LEAVE_SCOPE(cx->blk_oldsaveix);
                cx = &cxstack[cxix];
            }
            cx_popsub(cx);
            cx = &cxstack[cxix];
            cx_popblock(cx);
            cxstack_ix--;
        }
        jit_region_release(aTHX_ reg, TRUE);
        if (UNLIKELY(need_slow_copy)) {
            for (i = 0; i < n_pinned; i++) {
                SAVEFREESV(pinned_args[i]);
            }
            SAVEFREESV((SV *)cv);
            ret_sv = sv_mortalcopy(ret_sv);
        }
        else {
            SvREFCNT_dec_NN((SV *)cv);
            for (i = 0; i < n_pinned; i++) {
                if (LIKELY(SvREFCNT(pinned_args[i]) > 1)) {
                    SvREFCNT_dec_NN(pinned_args[i]);
                }
                else {
                    /* Defer possible DESTROY so later pinned_args cannot leak on throw */
                    SAVEFREESV(pinned_args[i]);
                }
            }
        }
        if (push_ret) {
            rpp_extend(1);
            rpp_push_1(ret_sv);
        }
        return retop;
    }

    if (rc < 0) {
        jit_region_release(aTHX_ reg, TRUE);
        ENTER;
        for (i = 0; i < n_pinned; i++) {
            SAVEFREESV(pinned_args[i]);
        }
        SAVEFREESV((SV *)cv);
        LEAVE;
        JMPENV_JUMP((int)(-rc));
    }

    /* Ultra-rare rc == 0 prologue bailout: CXt_SUB is still live on cxstack */
    if (has_locals && !top_cx.popped) {
        CvDEPTH(cv) = old_depth + 1;
        PL_comppad  = cv_pad;
        PL_curpad   = cv_pad ? PadARRAY(cv_pad) : NULL;
    }
    jit_region_release(aTHX_ reg, TRUE);
    SvREFCNT_dec_NN((SV *)cv);
    for (i = 0; i < n_pinned; i++) {
        SvREFCNT_dec_NN(pinned_args[i]);
    }
    return reg->orig_ppaddr(aTHX);
}

static void
jit_region_free(pTHX_ JitRegion *reg, bool release_svs)
{
    if (reg) {
        reg->sub_alive = 0;
    }
    jit_region_release(aTHX_ reg, release_svs);
}

JitRegion *
jit_runtime_lookup_sub_region(pTHX_ CV *cv)
{
    OP *first;
    JitEntry *e;
    JitRegion *res = NULL;

    if (!cv || SvTYPE((SV *)cv) != SVt_PVCV || CvISXSUB(cv)
        || CvCLONE(cv) || CvCLONED(cv) || CvLVALUE(cv) || CvCONST(cv)
        || !CvSTART(cv)) {
        return NULL;
    }
    first = CvSTART(cv);
    while (first && (first->op_type == OP_NEXTSTATE || first->op_type == OP_NULL)) {
        first = first->op_next;
    }
    if (!first) {
        return NULL;
    }

    JIT_LOCK();
    e = jit_table_find_locked(first);
    if (e && e->state == JIT_STATE_COMPILED && e->region
        && e->region->sub_cv == cv
        && !(e->region->sub_flags & (JIT_SUB_CLONED_OK | JIT_SUB_HAS_OUTER | JIT_SUB_IS_STATEFUL))
        && e->region->sub_inner_fn != NULL
        && e->region->sub_alive
        && e->region->deopt_count < JIT_MAX_ENTRY_DEOPTS) {
        if (e->region->sub_gen == PL_sub_generation) {
            res = e->region;
        }
        else if (!e->region->sub_self_gv
                 || (isGV_with_GP(e->region->sub_self_gv) && GvGP(e->region->sub_self_gv)
                     && GvCVu(e->region->sub_self_gv) == cv)) {
            e->region->sub_gen = PL_sub_generation;
            res = e->region;
        }
    }
    JIT_UNLOCK();
    return res;
}

static void
jit_table_register_candidate(pTHX_ OP *op)
{
    JitEntry *e;
    size_t b;

    if (!op || op->op_ppaddr == jit_profile_trampoline) {
        return;
    }

    JIT_LOCK();
    jit_table_init_locked();
    if (!g_buckets) {
        JIT_UNLOCK();
        return;
    }
    if (jit_table_find_locked(op)) {
        JIT_UNLOCK();
        return;
    }
    if (g_num_entries >= g_num_buckets) {
        jit_table_rehash_locked();
    }
    e = (JitEntry *)calloc(1, sizeof(JitEntry));
    if (!e) {
        JIT_UNLOCK();
        return;
    }
    e->entry_op    = op;
    e->orig_ppaddr = op->op_ppaddr;
    e->hits        = 0;
    e->state       = JIT_STATE_PROFILING;
    e->region      = NULL;

    b = jit_hash_op(op, g_num_buckets - 1);
    e->next = g_buckets[b];
    g_buckets[b] = e;
    g_num_entries++;
    g_candidates_registered++;

    op->op_ppaddr = jit_profile_trampoline;
    JIT_UNLOCK();
}

static void
jit_table_evict_op(pTHX_ OP *op)
{
    size_t b;
    JitEntry **pp;
    JitEntry *victim = NULL;
    JitSubSlot *slot_victim = NULL;
    JitRegion *slot_owned_reg = NULL;

    PERL_UNUSED_CONTEXT;
    if (!op) {
        return;
    }

    JIT_LOCK();
    g_opfree_calls++;
    if (g_buckets && g_num_buckets > 0) {
        b = jit_hash_op(op, g_num_buckets - 1);
        pp = &g_buckets[b];
        while (*pp) {
            if ((*pp)->entry_op == op) {
                victim = *pp;
                *pp = victim->next;
                g_num_entries--;
                break;
            }
            pp = &(*pp)->next;
        }
    }
    if (g_slot_buckets && g_num_slot_buckets > 0) {
        size_t sb = jit_hash_op(op, g_num_slot_buckets - 1);
        JitSubSlot **spp = &g_slot_buckets[sb];
        while (*spp) {
            if ((*spp)->first_op == op) {
                slot_victim = *spp;
                *spp = slot_victim->next;
                slot_victim->next        = NULL;
                slot_victim->in_table    = 0;
                if (slot_victim->owns_region && slot_victim->region) {
                    slot_owned_reg           = slot_victim->region;
                    slot_victim->owns_region = 0;
                }
                slot_victim->region      = NULL;
                slot_victim->stateful_fn = NULL;
                slot_victim->callee_cv   = NULL;
                jit_atomic_store_u32(&g_num_slots, g_num_slots - 1);
                break;
            }
            spp = &(*spp)->next;
        }
    }
    JIT_UNLOCK();

    if (slot_owned_reg && !jit_atomic_load_u32(&g_disabled_threads)) {
        jit_region_free(aTHX_ slot_owned_reg, TRUE);
    }
    if (slot_victim) {
        jit_sub_slot_release(slot_victim);
    }
    if (victim) {
        if (!jit_atomic_load_u32(&g_disabled_threads)) {
            jit_region_free(aTHX_ victim->region, TRUE);
            free(victim);
        }
    }
}

static void
jit_slot_evict_only(pTHX_ OP *op)
{
    JitSubSlot *slot_victim = NULL;
    JitRegion *slot_owned_reg = NULL;
    if (!op) {
        return;
    }
    JIT_LOCK();
    if (g_slot_buckets && g_num_slot_buckets > 0) {
        size_t sb = jit_hash_op(op, g_num_slot_buckets - 1);
        JitSubSlot **spp = &g_slot_buckets[sb];
        while (*spp) {
            if ((*spp)->first_op == op) {
                slot_victim = *spp;
                *spp = slot_victim->next;
                slot_victim->next        = NULL;
                slot_victim->in_table    = 0;
                if (slot_victim->owns_region && slot_victim->region) {
                    slot_owned_reg           = slot_victim->region;
                    slot_victim->owns_region = 0;
                }
                slot_victim->region      = NULL;
                slot_victim->stateful_fn = NULL;
                slot_victim->callee_cv   = NULL;
                jit_atomic_store_u32(&g_num_slots, g_num_slots - 1);
                break;
            }
            spp = &(*spp)->next;
        }
    }
    JIT_UNLOCK();
    if (slot_owned_reg && !jit_atomic_load_u32(&g_disabled_threads)) {
        jit_region_free(aTHX_ slot_owned_reg, TRUE);
    }
    if (slot_victim) {
        jit_sub_slot_release(slot_victim);
    }
}

static void
jit_table_restore_all(pTHX)
{
    size_t i;
    PERL_UNUSED_CONTEXT;

    JIT_LOCK();
    if (g_buckets) {
        for (i = 0; i < g_num_buckets; i++) {
            JitEntry *e;
            for (e = g_buckets[i]; e != NULL; e = e->next) {
                if (e->entry_op && e->orig_ppaddr) {
                    e->entry_op->op_ppaddr = e->orig_ppaddr;
                }
                if (e->region) {
                    e->region->sub_alive = 0;
                }
            }
        }
    }
    if (g_slot_buckets) {
        for (i = 0; i < g_num_slot_buckets; i++) {
            JitSubSlot *s;
            for (s = g_slot_buckets[i]; s != NULL; s = s->next) {
                if (s->owns_region && s->region) {
                    s->region->sub_alive = 0;
                }
            }
        }
    }
    JIT_UNLOCK();
}

static void
jit_table_rehook_all(pTHX)
{
    size_t i;
    PERL_UNUSED_CONTEXT;

    JIT_LOCK();
    if (g_buckets) {
        for (i = 0; i < g_num_buckets; i++) {
            JitEntry *e;
            for (e = g_buckets[i]; e != NULL; e = e->next) {
                if (!e->entry_op) {
                    continue;
                }
                if (e->state == JIT_STATE_COMPILED && e->region && e->region->code_fn) {
                    e->entry_op->op_ppaddr = e->region->code_fn;
                    if (e->region->deopt_count < JIT_MAX_ENTRY_DEOPTS) {
                        e->region->sub_alive = 1;
                    }
                }
                else if (e->state == JIT_STATE_PROFILING) {
                    e->entry_op->op_ppaddr = jit_profile_trampoline;
                }
            }
        }
    }
    if (g_slot_buckets) {
        for (i = 0; i < g_num_slot_buckets; i++) {
            JitSubSlot *s;
            for (s = g_slot_buckets[i]; s != NULL; s = s->next) {
                if (s->owns_region && s->region && s->region->deopt_count < JIT_MAX_ENTRY_DEOPTS) {
                    s->region->sub_alive = 1;
                }
            }
        }
    }
    JIT_UNLOCK();
}

#define JIT_OPSET_INLINE_CAP 64

typedef struct JitOpSet {
    OP    **slots;
    size_t  cap;
    size_t  count;
    OP     *inline_slots[JIT_OPSET_INLINE_CAP];
} JitOpSet;

typedef struct JitRpeepFrame {
    JitOpSet  set;
    JitOpSet *prev;
} JitRpeepFrame;

static JitOpSet *g_active_rpeep_set = NULL;

static void
jit_opset_init(JitOpSet *s)
{
    memset(s->inline_slots, 0, sizeof(s->inline_slots));
    s->slots = s->inline_slots;
    s->cap   = JIT_OPSET_INLINE_CAP;
    s->count = 0;
}

static void
jit_opset_free(JitOpSet *s)
{
    if (s->slots && s->slots != s->inline_slots) {
        free(s->slots);
    }
    s->slots = NULL;
    s->cap   = 0;
    s->count = 0;
}

static bool
jit_opset_insert(JitOpSet *s, OP *op)
{
    size_t mask;
    size_t idx;

    if (!op) {
        return FALSE;
    }
    if ((s->count + 1) * 2 > s->cap) {
        size_t new_cap = s->cap * 2;
        OP **new_slots = (OP **)calloc(new_cap, sizeof(OP *));
        size_t i;
        if (!new_slots) {
            return FALSE;
        }
        mask = new_cap - 1;
        for (i = 0; i < s->cap; i++) {
            OP *old = s->slots[i];
            if (old) {
                size_t j = jit_hash_op(old, mask);
                while (new_slots[j] != NULL) {
                    j = (j + 1) & mask;
                }
                new_slots[j] = old;
            }
        }
        if (s->slots != s->inline_slots) {
            free(s->slots);
        }
        s->slots = new_slots;
        s->cap   = new_cap;
    }

    mask = s->cap - 1;
    idx  = jit_hash_op(op, mask);
    while (s->slots[idx] != NULL) {
        if (s->slots[idx] == op) {
            return FALSE;
        }
        idx = (idx + 1) & mask;
    }
    s->slots[idx] = op;
    s->count++;
    return TRUE;
}

static void
jit_rpeep_frame_cleanup(pTHX_ void *ptr)
{
    JitRpeepFrame *f = (JitRpeepFrame *)ptr;
    PERL_UNUSED_CONTEXT;
    jit_opset_free(&f->set);
    g_active_rpeep_set = f->prev;
}

static void
jit_rpeep_cb(pTHX_ OP *o)
{
    OP *cur;
    bool was_opt = (o != NULL && o->op_opt != 0);
    bool active;
    bool pushed_frame = FALSE;
    JitRpeepFrame frame;

    active = (g_abi_ok && g_enabled && !jit_atomic_load_u32(&g_disabled_threads));
    if (active && !was_opt && !g_active_rpeep_set) {
        jit_opset_init(&frame.set);
        frame.prev = g_active_rpeep_set;
        g_active_rpeep_set = &frame.set;
        ENTER;
        SAVEDESTRUCTOR_X(jit_rpeep_frame_cleanup, &frame);
        pushed_frame = TRUE;
    }

    if (g_orig_rpeepp) {
        g_orig_rpeepp(aTHX_ o);
    }

    if (!was_opt && g_abi_ok && g_enabled
        && !jit_atomic_load_u32(&g_disabled_threads) && g_active_rpeep_set) {
        g_rpeep_calls++;
        for (cur = o; cur != NULL; cur = cur->op_next) {
            if (!jit_opset_insert(g_active_rpeep_set, cur)) {
                break;
            }
            if (cur->op_type == OP_ENTERITER || cur->op_type == OP_ENTERLOOP
                || cur->op_type == OP_MAPSTART || cur->op_type == OP_GREPSTART) {
                jit_table_register_candidate(aTHX_ cur);
            }
            else if (cur == o || (o->op_type == OP_NEXTSTATE && cur == o->op_next)) {
                if (cur->op_type == OP_MULTIPARAM) {
                    jit_table_register_candidate(aTHX_ cur);
                }
                else if (cur->op_type == OP_PADRANGE
                         && (cur->op_flags & OPf_SPECIAL)
                         && (cur->op_private & OPpLVAL_INTRO)
                         && cur->op_next && cur->op_next->op_type == OP_AASSIGN) {
                    jit_table_register_candidate(aTHX_ cur);
                }
                else if (cur->op_type == OP_SHIFT
                         && !(cur->op_flags & OPf_KIDS)
                         && cur->op_next && cur->op_next->op_type == OP_PADSV_STORE
                         && (cur->op_next->op_private & OPpLVAL_INTRO)) {
                    jit_table_register_candidate(aTHX_ cur);
                }
                else if (cur->op_type == OP_MULTIDEREF
                         && cur->op_next
                         && (cur->op_next->op_type == OP_LEAVESUB
                             || cur->op_next->op_type == OP_DEFINED
                             || cur->op_next->op_type == OP_NOT
                             || cur->op_next->op_type == OP_REF
                             || cur->op_next->op_type == OP_LENGTH
                             || cur->op_next->op_type == OP_ORD
                             || cur->op_next->op_type == OP_DOR
                             || cur->op_next->op_type == OP_AND
                             || cur->op_next->op_type == OP_OR
                             || cur->op_next->op_type == OP_COND_EXPR
                             || cur->op_next->op_type == OP_CONST
                             || cur->op_next->op_type == OP_PADSV
                             || cur->op_next->op_type == OP_AELEMFAST
                             || cur->op_next->op_type == OP_AELEMFAST_LEX
                             || cur->op_next->op_type == OP_MULTIDEREF
                             || cur->op_next->op_type == OP_RV2AV
                             || cur->op_next->op_type == OP_RV2HV
                             || cur->op_next->op_type == OP_UC
                             || cur->op_next->op_type == OP_LC
                             || cur->op_next->op_type == OP_TRANSR)) {
                    jit_table_register_candidate(aTHX_ cur);
                }
                else if (cur->op_type == OP_AELEMFAST
                         && PL_curpad && cGVOPx_gv(cur) == PL_defgv
                         && cur->op_next
                         && (cur->op_next->op_type == OP_LEAVESUB
                             || cur->op_next->op_type == OP_TRANSR
                             || cur->op_next->op_type == OP_UC
                             || cur->op_next->op_type == OP_LC
                             || cur->op_next->op_type == OP_REF
                             || cur->op_next->op_type == OP_DEFINED
                             || cur->op_next->op_type == OP_NOT
                             || cur->op_next->op_type == OP_RV2AV
                             || cur->op_next->op_type == OP_RV2HV
                             || cur->op_next->op_type == OP_CONST
                             || cur->op_next->op_type == OP_PADSV_STORE)) {
                    jit_table_register_candidate(aTHX_ cur);
                }
                else if (cur->op_type == OP_AELEMFAST_LEX
                         && PL_curpad && PL_comppad_name && cur->op_targ != 0
                         && (I8)cur->op_private >= 0
                         && !(cur->op_flags & OPf_MOD)
                         && cur->op_targ <= (PADOFFSET)PadnamelistMAX(PL_comppad_name)
                         && PadnamelistARRAY(PL_comppad_name)[cur->op_targ]
                         && PadnameOUTER(PadnamelistARRAY(PL_comppad_name)[cur->op_targ])
                         && cur->op_next
                         && (cur->op_next->op_type == OP_LEAVESUB
                             || cur->op_next->op_type == OP_DEFINED
                             || cur->op_next->op_type == OP_NOT
                             || cur->op_next->op_type == OP_REF
                             || cur->op_next->op_type == OP_LENGTH
                             || cur->op_next->op_type == OP_ORD
                             || cur->op_next->op_type == OP_DOR
                             || cur->op_next->op_type == OP_AND
                             || cur->op_next->op_type == OP_OR
                             || cur->op_next->op_type == OP_COND_EXPR
                             || cur->op_next->op_type == OP_CONST
                             || cur->op_next->op_type == OP_PADSV
                             || cur->op_next->op_type == OP_RV2AV
                             || cur->op_next->op_type == OP_RV2HV
                             || cur->op_next->op_type == OP_UC
                             || cur->op_next->op_type == OP_LC
                             || cur->op_next->op_type == OP_TRANSR)) {
                    jit_table_register_candidate(aTHX_ cur);
                }
                else if (cur->op_type == OP_PADAV
                         && PL_curpad && PL_comppad_name && cur->op_targ != 0
                         && !(cur->op_flags & OPf_MOD)
                         && !(cur->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
                         && cur->op_targ <= (PADOFFSET)PadnamelistMAX(PL_comppad_name)
                         && PadnamelistARRAY(PL_comppad_name)[cur->op_targ]
                         && PadnameOUTER(PadnamelistARRAY(PL_comppad_name)[cur->op_targ])
                         && cur->op_next
                         && (cur->op_next->op_type == OP_AV2ARYLEN
                             || cur->op_next->op_type == OP_LEAVESUB
                             || cur->op_next->op_type == OP_COND_EXPR
                             || cur->op_next->op_type == OP_AND
                             || cur->op_next->op_type == OP_OR
                             || cur->op_next->op_type == OP_NOT
                             || cur->op_next->op_type == OP_CONST
                             || cur->op_next->op_type == OP_PADSV)) {
                    jit_table_register_candidate(aTHX_ cur);
                }
                else if (cur->op_type == OP_GV
                         && cur->op_next && cur->op_next->op_type == OP_RV2AV
                         && PL_curpad && cGVOPx_gv(cur) == PL_defgv) {
                    jit_table_register_candidate(aTHX_ cur);
                }
                else if (cur->op_type == OP_PUSHMARK
                         && cur->op_next
                         && (cur->op_next->op_type == OP_MULTIDEREF
                             || cur->op_next->op_type == OP_AELEMFAST)) {
                    jit_table_register_candidate(aTHX_ cur);
                }
            }
        }
    }

    if (pushed_frame) {
        LEAVE;
    }
}

static void
jit_opfree_cb(pTHX_ OP *o)
{
    if (g_abi_ok
#ifdef MULTIPLICITY
        && aTHX == g_owner_thx
#endif
    ) {
        if (o->op_type == OP_ENTERITER || o->op_type == OP_ENTERLOOP
            || o->op_type == OP_MAPSTART || o->op_type == OP_GREPSTART
            || o->op_type == OP_MULTIPARAM || o->op_type == OP_PADRANGE
            || o->op_type == OP_SHIFT || o->op_type == OP_MULTIDEREF
            || o->op_type == OP_GV || o->op_type == OP_AELEMFAST
            || o->op_type == OP_AELEMFAST_LEX || o->op_type == OP_PADAV
            || o->op_type == OP_PUSHMARK || o->op_type == OP_NULL) {
            jit_table_evict_op(aTHX_ o);
        }
        else if (jit_atomic_load_u32(&g_num_slots) > 0) {
            jit_slot_evict_only(aTHX_ o);
        }
    }
    if (g_orig_opfreehook) {
        g_orig_opfreehook(aTHX_ o);
    }
}

static void
jit_write_json_escaped(FILE *fp, const char *s)
{
    const char *p;
    fputc('"', fp);
    for (p = s ? s : ""; *p; p++) {
        if (*p == '"' || *p == '\\') {
            fputc('\\', fp);
            fputc(*p, fp);
        }
        else if ((unsigned char)*p >= 0x20) {
            fputc(*p, fp);
        }
    }
    fputc('"', fp);
}

static void
jit_dump_profile_json(pTHX)
{
    const char *dir = getenv("PERL_JIT_PROFILE_DIR");
    char path[512];
    FILE *fp;
    U32 i;
    if (!dir || !*dir) {
        return;
    }
    snprintf(path, sizeof(path), "%s/jit-%ld.json", dir, (long)PerlProc_getpid());
    fp = fopen(path, "w");
    if (!fp) {
        return;
    }
    fprintf(fp, "{\n  \"stats\": {\n");
    fprintf(fp, "    \"candidates_registered\": %lu,\n", (unsigned long)g_candidates_registered);
    fprintf(fp, "    \"regions_compiled\": %lu,\n", (unsigned long)g_regions_compiled);
    fprintf(fp, "    \"regions_rejected\": %lu,\n", (unsigned long)g_regions_rejected);
    fprintf(fp, "    \"regions_disabled\": %lu,\n", (unsigned long)g_regions_disabled);
    fprintf(fp, "    \"entry_bailouts\": %lu,\n", (unsigned long)g_entry_bailouts);
    fprintf(fp, "    \"mid_deopts\": %lu,\n", (unsigned long)g_mid_deopts);
    fprintf(fp, "    \"cold_exits\": %lu,\n", (unsigned long)g_cold_exits);
    fprintf(fp, "    \"arena_bytes_mapped\": %lu,\n", (unsigned long)g_arena_bytes_mapped);
    fprintf(fp, "    \"code_bytes_used\": %lu\n", (unsigned long)g_code_bytes_used);
    fprintf(fp, "  },\n  \"rejections\": [\n");
    JIT_LOCK();
    for (i = 0; i < g_num_rejects; i++) {
        const JitRejectBucket *b = &g_rejects[i];
        const char *opname = (b->bad_op != OP_NULL && b->bad_op < OP_max)
                             ? PL_op_name[b->bad_op] : "";
        fprintf(fp, "    {\"stage\": ");
        jit_write_json_escaped(fp, b->stage);
        fprintf(fp, ", \"reason\": ");
        jit_write_json_escaped(fp, b->reason);
        fprintf(fp, ", \"op\": ");
        jit_write_json_escaped(fp, opname);
        fprintf(fp, ", \"count\": %lu, \"file\": ", (unsigned long)b->count);
        jit_write_json_escaped(fp, b->sample_file);
        fprintf(fp, ", \"line\": %ld}%s\n", (long)b->sample_line,
                (i + 1 < g_num_rejects) ? "," : "");
    }
    JIT_UNLOCK();
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
}

static void
jit_atexit_cb(pTHX_ void *ptr)
{
    size_t i;
    PERL_UNUSED_ARG(ptr);

#ifdef MULTIPLICITY
    if (aTHX != g_owner_thx) {
        return;
    }
#endif

    g_enabled = FALSE;
    if (g_hooks_installed) {
        if (PL_rpeepp == jit_rpeep_cb) {
            PL_rpeepp = g_orig_rpeepp;
        }
        if (PL_opfreehook == jit_opfree_cb) {
            PL_opfreehook = g_orig_opfreehook;
        }
        g_hooks_installed = FALSE;
    }

    jit_dump_profile_json(aTHX);
    jit_table_restore_all(aTHX);

    if (!jit_atomic_load_u32(&g_disabled_threads)) {
        JitEntry   **old_buckets      = NULL;
        size_t       old_num_buckets  = 0;
        JitSubSlot **old_slots        = NULL;
        size_t       old_num_slots    = 0;

        jit_codegen_atexit();
        JIT_LOCK();
        g_num_rejects      = 0;
        old_buckets        = g_buckets;
        old_num_buckets    = g_num_buckets;
        g_buckets          = NULL;
        g_num_buckets      = 0;
        g_num_entries      = 0;
        old_slots          = g_slot_buckets;
        old_num_slots      = g_num_slot_buckets;
        g_slot_buckets     = NULL;
        g_num_slot_buckets = 0;
        jit_atomic_store_u32(&g_num_slots, 0);
        JIT_UNLOCK();

        if (old_buckets) {
            for (i = 0; i < old_num_buckets; i++) {
                JitEntry *e = old_buckets[i];
                while (e) {
                    JitEntry *next = e->next;
                    jit_region_free(aTHX_ e->region, FALSE);
                    free(e);
                    e = next;
                }
            }
            free(old_buckets);
        }
        if (old_slots) {
            for (i = 0; i < old_num_slots; i++) {
                JitSubSlot *s = old_slots[i];
                while (s) {
                    JitSubSlot *nxt = s->next;
                    JitRegion *oreg = (s->owns_region && s->region) ? s->region : NULL;
                    s->in_table    = 0;
                    s->owns_region = 0;
                    s->region      = NULL;
                    s->stateful_fn = NULL;
                    if (oreg) {
                        jit_region_free(aTHX_ oreg, FALSE);
                    }
                    jit_sub_slot_release(s);
                    s = nxt;
                }
            }
            free(old_slots);
        }
    }
#ifdef MULTIPLICITY
    g_owner_thx = NULL;
#endif
}

void
jit_runtime_boot(pTHX)
{
    const char *abi_err = NULL;
    const char *disable_env = getenv("PERL_JIT_DISABLE");
    const char *thresh_env  = getenv("PERL_JIT_THRESHOLD");
    const char *max_mb_env  = getenv("PERL_JIT_MAX_CODE_MB");
    const char *trace_env   = getenv("PERL_JIT_TRACE");
    const char *filter_env  = getenv("PERL_JIT_FILTER");

#ifdef USE_ITHREADS
    if (!g_mutex_inited) {
        MUTEX_INIT(&g_table_mutex);
        g_mutex_inited = TRUE;
    }
#endif

#ifdef MULTIPLICITY
    if (g_owner_thx && g_owner_thx != aTHX) {
        g_enabled = FALSE;
        jit_atomic_store_u32(&g_disabled_threads, 1);
        return;
    }
    g_owner_thx = aTHX;
#endif

    if (thresh_env && *thresh_env) {
        long v = strtol(thresh_env, NULL, 10);
        if (v >= 1 && v <= 1000000L) {
            g_threshold = (U32)v;
        }
    }
    if (max_mb_env && *max_mb_env) {
        long mb = strtol(max_mb_env, NULL, 10);
        if (mb >= 1 && mb <= 1024L) {
            g_max_code_bytes = (UV)mb * 1024 * 1024;
        }
    }
    if (filter_env && *filter_env) {
        snprintf(g_trace_filter, sizeof(g_trace_filter), "%s", filter_env);
    }
    if (trace_env && *trace_env) {
        const char *p = trace_env;
        g_trace_flags = 0;
        while (*p) {
            const char *end;
            size_t len;
            while (*p == ',' || *p == ' ' || *p == '\t') p++;
            if (!*p) break;
            end = p;
            while (*end && *end != ',' && *end != ' ' && *end != '\t') end++;
            len = (size_t)(end - p);
            if (len == 3 && memcmp(p, "all", 3) == 0)          g_trace_flags |= 0xFFU;
            else if (len == 7 && memcmp(p, "compile", 7) == 0) g_trace_flags |= JIT_TRACE_COMPILE;
            else if (len == 6 && memcmp(p, "reject", 6) == 0)  g_trace_flags |= JIT_TRACE_REJECT;
            else if (len == 5 && memcmp(p, "deopt", 5) == 0)   g_trace_flags |= JIT_TRACE_DEOPT;
            else if (len == 7 && memcmp(p, "bailout", 7) == 0) g_trace_flags |= JIT_TRACE_BAILOUT;
            else if (len == 2 && memcmp(p, "ir", 2) == 0)      g_trace_flags |= JIT_TRACE_IR;
            else if (len == 6 && memcmp(p, "ir_low", 6) == 0)  g_trace_flags |= JIT_TRACE_IR_LOW;
            else if (len == 3 && memcmp(p, "asm", 3) == 0)     g_trace_flags |= JIT_TRACE_ASM;
            else if (len == 4 && memcmp(p, "perf", 4) == 0)    g_trace_flags |= JIT_TRACE_PERF;
            p = end;
        }
    }

    g_abi_ok = jit_verify_perl_abi_fast(aTHX_ &abi_err);
    if (!g_abi_ok) {
        Perl_warn(aTHX_ "Perl::JIT disabled: ABI self-test failed (%s)",
                  abi_err ? abi_err : "unknown");
        g_enabled = FALSE;
        return;
    }

    if (disable_env && strcmp(disable_env, "1") == 0) {
        g_enabled = FALSE;
        return;
    }

    g_orig_rpeepp = PL_rpeepp;
    PL_rpeepp     = jit_rpeep_cb;

    g_orig_opfreehook = PL_opfreehook;
    PL_opfreehook     = jit_opfree_cb;

    g_hooks_installed = TRUE;
    g_enabled = TRUE;
    Perl_call_atexit(aTHX_ jit_atexit_cb, NULL);
}

void
jit_runtime_clone(void)
{
    jit_atomic_store_u32(&g_disabled_threads, 1);
}

void
jit_runtime_disable(pTHX)
{
    g_enabled = FALSE;
    jit_table_restore_all(aTHX);
}

bool
jit_runtime_enable(pTHX)
{
    if (!g_abi_ok || jit_atomic_load_u32(&g_disabled_threads)) {
        return FALSE;
    }
    if (!g_hooks_installed) {
        g_orig_rpeepp     = PL_rpeepp;
        PL_rpeepp         = jit_rpeep_cb;
        g_orig_opfreehook = PL_opfreehook;
        PL_opfreehook     = jit_opfree_cb;
        g_hooks_installed = TRUE;
        Perl_call_atexit(aTHX_ jit_atexit_cb, NULL);
    }
    g_enabled = TRUE;
    jit_table_rehook_all(aTHX);
    return TRUE;
}

bool
jit_runtime_abi_ok(void)
{
    return g_abi_ok;
}

bool
jit_runtime_is_enabled(void)
{
    return (g_abi_ok && g_enabled && !jit_atomic_load_u32(&g_disabled_threads));
}

void
jit_runtime_get_stats(JitStats *out)
{
    JIT_LOCK();
    out->abi_ok                = g_abi_ok;
    out->enabled               = jit_runtime_is_enabled();
    out->disabled_threads      = jit_atomic_load_u32(&g_disabled_threads);
    out->threshold             = g_threshold;
    out->max_code_bytes        = g_max_code_bytes;
    out->rpeep_calls           = g_rpeep_calls;
    out->opfree_calls          = g_opfree_calls;
    out->candidates_registered = g_candidates_registered;
    out->regions_compiled      = g_regions_compiled;
    out->regions_rejected      = g_regions_rejected;
    out->regions_disabled      = g_regions_disabled;
    out->entry_bailouts        = g_entry_bailouts;
    out->mid_deopts            = g_mid_deopts;
    out->cold_exits            = g_cold_exits;
    out->arena_bytes_mapped    = g_arena_bytes_mapped;
    out->code_bytes_used       = g_code_bytes_used;
    JIT_UNLOCK();
}

void
jit_runtime_record_reject(pTHX_ const JitRejectInfo *rej)
{
    U32 i;
    const char *stage;
    const char *reason;
    OPCODE bad_op;
    const char *file_str;
    if (!rej) {
        return;
    }
    stage    = rej->stage ? rej->stage : "unknown";
    reason   = rej->reason ? rej->reason : "unknown";
    bad_op   = rej->bad_op;
    file_str = (rej->file && *rej->file) ? rej->file : "";

    JIT_LOCK();
    for (i = 0; i < g_num_rejects; i++) {
        if (g_rejects[i].bad_op == bad_op
            && strcmp(g_rejects[i].stage, stage) == 0
            && strcmp(g_rejects[i].reason, reason) == 0
            && strcmp(g_rejects[i].sample_file, file_str) == 0) {
            g_rejects[i].count++;
            JIT_UNLOCK();
            return;
        }
    }
    if (g_num_rejects < JIT_MAX_REJECT_BUCKETS) {
        JitRejectBucket *b = &g_rejects[g_num_rejects++];
        memset(b, 0, sizeof(*b));
        b->stage       = stage;
        b->reason      = reason;
        b->bad_op      = bad_op;
        b->count       = 1;
        b->sample_line = rej->line;
        if (*file_str) {
            snprintf(b->sample_file, sizeof(b->sample_file), "%s", file_str);
        }
    }
    JIT_UNLOCK();
    if (UNLIKELY((g_trace_flags & JIT_TRACE_REJECT) && jit_runtime_trace_match(file_str))) {
        const char *opname = (bad_op != OP_NULL && bad_op < OP_max)
                             ? PL_op_name[bad_op] : "null";
        fprintf(stderr, "[jit:reject] stage=%s reason=%s op=%s at %s:%ld\n",
                stage, reason, opname, *file_str ? file_str : "?", (long)rej->line);
    }
}

U32
jit_runtime_trace_flags(void)
{
    return g_trace_flags;
}

bool
jit_runtime_trace_match(const char *label)
{
    if (!g_trace_filter[0]) {
        return TRUE;
    }
    if (!label || !*label) {
        return FALSE;
    }
    return strstr(label, g_trace_filter) != NULL ? TRUE : FALSE;
}

U32
jit_runtime_get_rejects(JitRejectBucket *out, U32 max_out)
{
    U32 n = 0;
    if (!out || max_out == 0) {
        return 0;
    }
    JIT_LOCK();
    n = (g_num_rejects < max_out) ? g_num_rejects : max_out;
    if (n > 0) {
        memcpy(out, g_rejects, (size_t)n * sizeof(JitRejectBucket));
    }
    JIT_UNLOCK();
    return n;
}

void
jit_runtime_on_rpeep(pTHX_ OP *o)
{
    jit_rpeep_cb(aTHX_ o);
}

void
jit_runtime_on_opfree(pTHX_ OP *o)
{
    jit_opfree_cb(aTHX_ o);
}

U32
jit_runtime_disabled_threads(void)
{
    return jit_atomic_load_u32(&g_disabled_threads);
}

U32 *
jit_runtime_disabled_threads_addr(void)
{
    return &g_disabled_threads;
}

JitStatefulFrame **
jit_runtime_stateful_frame_addr(void)
{
    return &g_stateful_frame;
}

U8 *
jit_runtime_loop_catch_throw_addr(void)
{
    return &g_loop_catch_throw;
}

I32 *
jit_runtime_pending_jmp_ret_addr(void)
{
    return &g_pending_jmp_ret;
}

UV
jit_runtime_max_code_bytes(void)
{
    return g_max_code_bytes;
}

void
jit_runtime_record_arena_alloc(size_t mapped_delta, size_t used_delta)
{
    g_arena_bytes_mapped += (UV)mapped_delta;
    g_code_bytes_used    += (UV)used_delta;
}

OP *
jit_profile_trampoline(pTHX)
{
    OP *op = PL_op;
    JitEntry *entry;
    JitPpFn orig;
    JitPpFn compiled = NULL;
    bool should_compile = FALSE;

    JIT_LOCK();
    entry = jit_table_find_locked(op);
    if (!entry) {
        JIT_UNLOCK();
        Perl_croak(aTHX_ "Perl::JIT internal error: missing entry for OP* %p", (const void *)op);
    }
    orig = entry->orig_ppaddr;
    if (jit_runtime_is_enabled() && entry->state == JIT_STATE_PROFILING) {
        entry->hits++;
        if (entry->hits >= g_threshold) {
            should_compile = TRUE;
        }
    }
    else if (entry->state == JIT_STATE_COMPILED && entry->region && entry->region->code_fn
             && jit_runtime_is_enabled()) {
        compiled = entry->region->code_fn;
    }
    JIT_UNLOCK();

    if (compiled) {
        return compiled(aTHX);
    }

    if (should_compile) {
        JitRegion *reg = jit_compile_entry(aTHX_ entry);
        JitRegion *drop_reg = NULL;
        bool pub_loop_sub = FALSE;
        JIT_LOCK();
        if (reg && reg->code_fn && !jit_atomic_load_u32(&g_disabled_threads)) {
            entry->region = reg;
            entry->state  = JIT_STATE_COMPILED;
            op->op_ppaddr = reg->code_fn;
            g_regions_compiled++;
            compiled = reg->code_fn;
            if (reg->loop_sub_eligible) {
                pub_loop_sub = TRUE;
            }
        }
        else {
            drop_reg      = reg;
            entry->state  = JIT_STATE_REJECTED;
            op->op_ppaddr = orig;
            g_regions_rejected++;
        }
        JIT_UNLOCK();
        if (drop_reg) {
            jit_region_free(aTHX_ drop_reg, TRUE);
        }
        if (pub_loop_sub) {
            jit_sub_slot_publish(aTHX_ op, reg, JIT_SLOT_LOOP_WRAPPER, NULL);
        }
        if (compiled) {
            return compiled(aTHX);
        }
    }

    return orig(aTHX);
}

static PAD *
jit_real_cx_comppad(pTHX)
{
    const PERL_SI *si;
    for (si = PL_curstackinfo; si; si = si->si_prev) {
        I32 ix;
        for (ix = si->si_cxix; ix >= 0; ix--) {
            const PERL_CONTEXT *cx = &si->si_cxstack[ix];
            if (CxTYPE(cx) == CXt_SUB && cx->blk_sub.cv) {
                CV *cv = cx->blk_sub.cv;
                PADLIST *pl = CvPADLIST(cv);
                I32 d = CvDEPTH(cv);
                if (pl && d >= 1 && d <= PadlistMAX(pl)) {
                    return PadlistARRAY(pl)[d];
                }
                return PL_comppad;
            }
            if (CxTYPE(cx) == CXt_FORMAT && cx->blk_format.cv) {
                CV *cv = cx->blk_format.cv;
                PADLIST *pl = CvPADLIST(cv);
                if (pl && PadlistMAX(pl) >= 1) {
                    return PadlistARRAY(pl)[1];
                }
                return PL_comppad;
            }
            if (CxTYPE(cx) == CXt_EVAL && !CxTRYBLOCK(cx)) {
                CV *cv = cx->blk_eval.cv;
                if (cv) {
                    PADLIST *pl = CvPADLIST(cv);
                    I32 d = CvDEPTH(cv);
                    if (pl && d >= 1 && d <= PadlistMAX(pl)) {
                        return PadlistARRAY(pl)[d];
                    }
                }
                return PL_comppad;
            }
        }
    }
    if (PL_main_cv && CvPADLIST(PL_main_cv)
        && PadlistMAX(CvPADLIST(PL_main_cv)) >= 1) {
        return PadlistARRAY(CvPADLIST(PL_main_cv))[1];
    }
    return PL_comppad;
}

bool
jit_cv_has_active_sub_cx(pTHX_ const CV *cv)
{
    I32 ix;
    PADLIST *pl;
    if (LIKELY(!cv || CvDEPTH(cv) <= 0)) {
        return FALSE;
    }
    pl = CvPADLIST(cv);
    for (ix = cxstack_ix; ix >= 0; ix--) {
        const PERL_CONTEXT *cx = &cxstack[ix];
        if (CxTYPE(cx) == CXt_SUB && cx->blk_sub.cv == cv && CxHASARGS(cx)) {
            I32 d = cx->blk_sub.olddepth + 1;
            if (pl && d >= 1 && d <= PadlistMAX(pl) && PadlistARRAY(pl)[d]) {
                AV *defav = MUTABLE_AV(PadARRAY(PadlistARRAY(pl)[d])[0]);
                if (defav && AvFILLp(defav) >= 0) {
                    return TRUE;
                }
            }
        }
    }
    return FALSE;
}

static void
jit_stateful_push_sub_cx(pTHX_ JitStatefulFrame *f, OP *cur_op)
{
    PERL_CONTEXT *cx;
    U16 i;
    U8 b;
    OP *saved_op = PL_op;
    PAD *real_comppad;

    if (!f || f->pushed_sub_cx) {
        return;
    }
    /* Capture the real top CXt_SUB/CXt_EVAL pad BEFORE pushing this CXt_SUB,
     * so dounwind() restores the pad expected by the next real CXt_SUB on
     * PL_cxstack (avoiding cx_popsub_args mismatch across zero-CXt_SUB frames). */
    real_comppad = jit_real_cx_comppad(aTHX);
    PL_op = cur_op ? cur_op : CvSTART(f->cv);
    cx = cx_pushblock(CXt_SUB,
                      (f->want == 0) ? G_VOID : (f->want == 2) ? G_ARRAY : G_SCALAR,
                      PL_stack_sp, PL_savestack_ix);
    cx_pushsub(cx, f->cv, NULL, TRUE);
    cx->blk_u16 = 0;
    if (CvDEPTH(f->cv) == f->saved_depth) {
        CvDEPTH(f->cv)++;
        if (CvDEPTH(f->cv) >= 2) {
            Perl_pad_push(aTHX_ CvPADLIST(f->cv), CvDEPTH(f->cv));
        }
        PAD_SET_CUR_NOSAVE(CvPADLIST(f->cv), CvDEPTH(f->cv));
    }
    /* Set up @_ in GvAV(PL_defgv) from remaining call_ret args (or empty). */
    {
        AV *av = MUTABLE_AV(PAD_SVl(0));
        const JitStatefulRet *cr = f->call_ret;
        U8 sh = f->prologue_shifted;
        if (AvREAL(av)) {
            av_clear(av);
        }
        else {
            AvFILLp(av) = -1;
        }
        if (cr && cr->argc > sh && cr->argc <= JIT_STATEFUL_MAX_ARGS) {
            U8 rem = (U8)(cr->argc - sh);
            U8 k;
            if (AvREAL(av)) {
                av_extend(av, (SSize_t)rem - 1);
                for (k = 0; k < rem; k++) {
                    U8 ai = (U8)(sh + k);
                    U8 at = cr->arg_types[ai];
                    SV *asv;
                    if (at == 4) {
                        SV *raw = cr->args[ai].sv ? cr->args[ai].sv : &PL_sv_undef;
                        asv = SvREFCNT_inc_simple_NN(raw);
                    }
                    else if (at == 1) {
                        asv = newSViv(cr->args[ai].iv);
                    }
                    else if (at == 2) {
                        asv = newSVnv(cr->args[ai].nv);
                    }
                    else if (at == 3) {
                        asv = SvREFCNT_inc_simple_NN(cr->args[ai].iv ? &PL_sv_yes : &PL_sv_no);
                    }
                    else {
                        asv = SvREFCNT_inc_simple_NN(&PL_sv_undef);
                    }
                    av_push(av, asv);
                }
            }
            else {
                av_extend(av, (SSize_t)rem - 1);
                for (k = 0; k < rem; k++) {
                    U8 ai = (U8)(sh + k);
                    U8 at = cr->arg_types[ai];
                    SV *asv;
                    if (at == 4) {
                        asv = cr->args[ai].sv ? cr->args[ai].sv : &PL_sv_undef;
                    }
                    else if (at == 1) {
                        asv = newSViv(cr->args[ai].iv);
                        SAVEFREESV(asv);
                    }
                    else if (at == 2) {
                        asv = newSVnv(cr->args[ai].nv);
                        SAVEFREESV(asv);
                    }
                    else if (at == 3) {
                        asv = cr->args[ai].iv ? &PL_sv_yes : &PL_sv_no;
                    }
                    else {
                        asv = &PL_sv_undef;
                    }
                    AvARRAY(av)[k] = asv;
                }
                AvFILLp(av) = (SSize_t)rem - 1;
            }
        }
        cx->blk_sub.savearray = GvAV(PL_defgv);
        GvAV(PL_defgv) = MUTABLE_AV(SvREFCNT_inc_simple(av));
    }
    /* Restore olddepth / prevcomppad so dounwind() sees the real enclosing CXt_SUB pad. */
    cx->blk_sub.olddepth    = f->saved_depth;
    cx->blk_sub.prevcomppad = real_comppad ? real_comppad : f->saved_comppad;
    for (i = 0; i < f->num_locals; i++) {
        PADOFFSET pix = f->local_padix[i];
        if (pix != 0 && PL_curpad[pix]) {
            if (SvTYPE(PL_curpad[pix]) != SVt_PVHV && SvTYPE(PL_curpad[pix]) != SVt_PVAV) {
                SvPADSTALE_off(PL_curpad[pix]);
            }
            save_clearsv(&PL_curpad[pix]);
        }
    }
    for (b = 0; b < f->prologue_block_depth; b++) {
        (void)cx_pushblock(CXt_BLOCK, G_VOID, PL_stack_sp, PL_savestack_ix);
    }
    f->pushed_sub_cx = 1;
    PL_op = saved_op;
}

#define JIT_CLEAR_LOCAL_BAD_FLAGS \
    (SVf_ROK | SVs_GMG | SVs_SMG | SVs_RMG | SVs_OBJECT \
     | SVf_READONLY | SVf_PROTECT | SVf_IsCOW | SVf_FAKE | SVf_OOK)

I32
jit_stateful_clear_locals(pTHX_ SV **pad, const PADOFFSET *locals, U16 num_locals)
{
    U16 i;
    bool any_slow = FALSE;
    if (!pad || !locals || num_locals == 0) {
        return 0;
    }
    for (i = 0; i < num_locals; i++) {
        PADOFFSET pix = locals[i];
        SV *sv = (pix != 0) ? pad[pix] : NULL;
        U32 fl;
        if (!sv) {
            continue;
        }
        fl = SvFLAGS(sv);
        if (LIKELY(SvREFCNT(sv) == 1 && (fl & JIT_CLEAR_LOCAL_BAD_FLAGS) == 0
                   && (fl & SVTYPEMASK) <= SVt_PVMG)) {
            if ((fl & (SVf_IOK | SVf_NOK | SVf_POK | SVp_IOK | SVp_NOK | SVp_POK)) == 0) {
                SvPADSTALE_on(sv);
            }
            else if ((fl & SVTYPEMASK) < SVt_PV || SvPVX(sv) == NULL || SvLEN(sv) <= 4096) {
                SvOK_off(sv);
                SvPADSTALE_on(sv);
            }
            else {
                any_slow = TRUE;
            }
        }
        else if (SvREFCNT(sv) == 1
                 && (fl & ((JIT_CLEAR_LOCAL_BAD_FLAGS & ~SVf_ROK) | SVprv_WEAKREF)) == 0
                 && (fl & SVf_ROK)
                 && (fl & SVTYPEMASK) <= SVt_PVMG) {
            SV *rv = SvRV(sv);
            if (rv && SvREFCNT(rv) > 1) {
                SvREFCNT(rv)--;
                SvRV_set(sv, NULL);
                SvOK_off(sv);
                SvPADSTALE_on(sv);
            }
            else {
                any_slow = TRUE;
            }
        }
        else {
            any_slow = TRUE;
        }
    }
    if (!any_slow) {
        return 0;
    }
    {
        dJMPENV;
        int jr = 0;
        SV ** volatile v_pad = pad;
        const PADOFFSET * volatile v_locals = locals;
        volatile U16 v_n = num_locals;
        JMPENV_PUSH(jr);
        if (jr == 0) {
            U16 k;
            CATCH_SET(TRUE);
            for (k = 0; k < v_n; k++) {
                PADOFFSET pix = v_locals[k];
                SV *sv = (pix != 0) ? v_pad[pix] : NULL;
                if (!sv) {
                    continue;
                }
                if (SvTYPE(sv) == SVt_PVHV) {
                    if (SvREFCNT(sv) > 1 || SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT)) {
                        SV *fresh = (SV *)newHV();
                        SvPADMY_on(fresh);
                        v_pad[pix] = fresh;
                        SvREFCNT_dec(sv);
                    }
                    else {
                        hv_clear((HV *)sv);
                    }
                    continue;
                }
                if (SvREFCNT(sv) > 1 || SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT)) {
                    SV *fresh = newSV(0);
                    SvPADMY_on(fresh);
                    SvPADSTALE_on(fresh);
                    v_pad[pix] = fresh;
                    SvREFCNT_dec(sv);
                }
                else {
                    if (SvOK(sv) || SvROK(sv)) {
                        sv_set_undef(sv);
                    }
                    SvPADSTALE_on(sv);
                }
            }
            JMPENV_POP;
            return 0;
        }
        else {
            JMPENV_POP;
            return (I32)jr;
        }
    }
}

OP *
jit_entry_bailout(pTHX_ JitRegion *reg)
{
    JitPpFn orig = reg->orig_ppaddr;
    if (g_stateful_frame && !g_stateful_frame->pushed_sub_cx) {
        jit_stateful_push_sub_cx(aTHX_ g_stateful_frame, reg->entry_op);
    }
    g_entry_bailouts++;
    if (UNLIKELY(g_trace_flags & JIT_TRACE_BAILOUT)) {
        const char *f = PL_curcop ? CopFILE(PL_curcop) : "?";
        if (jit_runtime_trace_match(f)) {
            const char *opname = (reg->entry_op && reg->entry_op->op_type < OP_max)
                                 ? PL_op_name[reg->entry_op->op_type] : "?";
            fprintf(stderr, "[jit:bailout] op=%s count=%u at %s:%ld\n",
                    opname, (unsigned)(reg->deopt_count + 1),
                    f ? f : "?", PL_curcop ? (long)CopLINE(PL_curcop) : 0L);
        }
    }
    if (!jit_atomic_load_u32(&g_disabled_threads)) {
        if (++reg->deopt_count >= JIT_MAX_ENTRY_DEOPTS) {
            jit_region_disable_adaptive(aTHX_ reg, "entry_bailout");
        }
    }
    if (UNLIKELY(g_loop_catch_throw != 0)) {
        dJMPENV;
        int jr = 0;
        JitPpFn volatile v_orig = orig;
        volatile U8 prev_catch = g_loop_catch_throw;
        OP * volatile res = NULL;
        g_loop_catch_throw = 0;
        JMPENV_PUSH(jr);
        if (jr == 0) {
            CATCH_SET(TRUE);
            res = v_orig(aTHX);
        }
        JMPENV_POP;
        g_loop_catch_throw = prev_catch;
        if (jr != 0) {
            g_pending_jmp_ret = (I32)jr;
            return JIT_LOOP_THROW_SENTINEL;
        }
        return res;
    }
    return orig(aTHX);
}

void
jit_enteriter_pop_2_clean_ivs(pTHX)
{
    (void)POPMARK;
    rpp_popfree_2_NN();
}

void
jit_enteriter_pop_1_av(pTHX)
{
    (void)POPMARK;
    (void)rpp_pop_1_norc();
}

void
jit_enteriter_pop_2_clean_ivs_def(pTHX)
{
    (void)POPMARK;
    rpp_popfree_1_NN();
    rpp_popfree_2_NN();
}

void
jit_enteriter_pop_1_av_def(pTHX)
{
    (void)POPMARK;
    rpp_popfree_1_NN();
    (void)rpp_pop_1_norc();
}

void
jit_av_refcnt_dec(pTHX_ AV *av)
{
    SvREFCNT_dec_NN((SV *)av);
}

void
jit_enteriter_pop_list(pTHX)
{
    I32 mark = POPMARK;
    rpp_popfree_to(PL_stack_base + mark);
}

void
jit_loop_exit_push_want(pTHX_ U8 want_mode, bool is_last)
{
    U8 g = want_mode;
    if (g == 0) {
        U8 gimme = GIMME_V;
        g = (gimme == G_SCALAR) ? OPf_WANT_SCALAR
          : (gimme == G_LIST)   ? OPf_WANT_LIST : OPf_WANT_VOID;
    }
    if (is_last) {
        if (g == OPf_WANT_SCALAR) {
            rpp_extend(1);
            rpp_push_1(&PL_sv_undef);
        }
    }
    else if (g == OPf_WANT_SCALAR || g == OPf_WANT_LIST) {
        rpp_extend(1);
        rpp_push_1(&PL_sv_no);
    }
}

OP *
jit_deopt_materialize(pTHX_ const DeoptSnapshot *snap, const JitValue *live_vals)
{
    U16 i;
    SSize_t n_stack = 0;
    PMOP *inner_curpm = NULL;

    if (g_stateful_frame && !g_stateful_frame->pushed_sub_cx) {
        jit_stateful_push_sub_cx(aTHX_ g_stateful_frame, snap->resume_op);
    }

    if (snap->has_saved_curpm) {
        inner_curpm = PL_curpm;
        PL_curpm = (PMOP *)live_vals[snap->saved_curpm_val_idx].sv;
    }

    /* 1. Rebuild elided loop context BEFORE modifying PL_curcop or pushing operands */
    if (snap->rebuild_loop_cx == JIT_REBUILD_LAZYIV
        || snap->rebuild_loop_cx == JIT_REBUILD_LAZYIV_BLOCK) {
        IV cur_i = live_vals[snap->loop_cur_val_idx].iv;
        IV end_i = live_vals[snap->loop_end_val_idx].iv;
        PERL_CONTEXT *cx;
        SV **itervar_p = snap->loop_iter_is_defgv
                         ? &GvSVn(PL_defgv)
                         : &PL_curpad[snap->loop_iter_padix];
        SV *itersave;

        PL_op = (OP *)snap->loop_op;
        cx = cx_pushblock(CXt_LOOP_LAZYIV | (snap->loop_iter_is_defgv
                                             ? (CXp_FOR_DEF | CXp_FOR_GV) : CXp_FOR_PAD),
                          GIMME_V,
                          PL_stack_sp,
                          PL_savestack_ix);
        itersave = *itervar_p;
        *itervar_p = newSViv(cur_i);
        if (snap->loop_iter_is_defgv) {
            SvREFCNT_inc_simple_void_NN((SV *)PL_defgv);
        }
        cx_pushloop_for(cx,
                        snap->loop_iter_is_defgv ? (void *)PL_defgv : (void *)itervar_p,
                        itersave);
        cx->blk_loop.state_u.lazyiv.cur = cur_i + 1;
        cx->blk_loop.state_u.lazyiv.end = end_i;
    }
    else if (snap->rebuild_loop_cx == JIT_REBUILD_PLAIN
             || snap->rebuild_loop_cx == JIT_REBUILD_PLAIN_BLOCK) {
        PERL_CONTEXT *cx;
        PL_op = (OP *)snap->loop_op;
        cx = cx_pushblock(CXt_LOOP_PLAIN,
                          GIMME_V,
                          PL_stack_sp,
                          PL_savestack_ix);
        cx_pushloop_plain(cx);
    }
    else if (snap->rebuild_loop_cx == JIT_REBUILD_ARY
             || snap->rebuild_loop_cx == JIT_REBUILD_ARY_BLOCK
             || snap->rebuild_loop_cx == JIT_REBUILD_ARY_ITER) {
        PERL_CONTEXT *cx;
        SV **itervar_p = snap->loop_iter_is_defgv
                         ? &GvSVn(PL_defgv)
                         : &PL_curpad[snap->loop_iter_padix];
        SV *itersave;
        AV *av = (AV *)live_vals[snap->loop_ary_val_idx].sv;
        IV cur_ix = live_vals[snap->loop_cur_val_idx].iv;

        PL_op = (OP *)snap->loop_op;
        cx = cx_pushblock(CXt_LOOP_ARY | (snap->loop_iter_is_defgv
                                          ? (CXp_FOR_DEF | CXp_FOR_GV) : CXp_FOR_PAD),
                          GIMME_V,
                          PL_stack_sp,
                          PL_savestack_ix);
        itersave = *itervar_p;
        if (snap->loop_iter_is_defgv) {
            SvREFCNT_inc_simple_void_NN((SV *)PL_defgv);
        }
        if (snap->rebuild_loop_cx == JIT_REBUILD_ARY_ITER) {
            *itervar_p = newSV(0);
            cx_pushloop_for(cx,
                            snap->loop_iter_is_defgv ? (void *)PL_defgv : (void *)itervar_p,
                            itersave);
            cx->blk_loop.state_u.ary.ary = av;
            cx->blk_loop.state_u.ary.ix  = snap->loop_is_reversed
                                           ? (cur_ix + 1) : (cur_ix - 1);
        }
        else {
            SV *elem = live_vals[snap->loop_elem_val_idx].sv;
            if (elem && SvPADTMP(elem)) {
                *itervar_p = newSVsv(elem);
            }
            else if (elem) {
                SvTEMP_off(elem);
                *itervar_p = SvREFCNT_inc_NN(elem);
            }
            else {
                *itervar_p = newSV(0);
            }
            cx_pushloop_for(cx,
                            snap->loop_iter_is_defgv ? (void *)PL_defgv : (void *)itervar_p,
                            itersave);
            cx->blk_loop.state_u.ary.ary = av;
            cx->blk_loop.state_u.ary.ix  = cur_ix;
        }
    }
    else if (snap->rebuild_loop_cx == JIT_REBUILD_LIST
             || snap->rebuild_loop_cx == JIT_REBUILD_LIST_BLOCK
             || snap->rebuild_loop_cx == JIT_REBUILD_LIST_ITER) {
        PERL_CONTEXT *cx;
        I32 mark = POPMARK;
        SV **itervar_p = snap->loop_iter_is_defgv
                         ? &GvSVn(PL_defgv)
                         : &PL_curpad[snap->loop_iter_padix];
        SV *itersave;
        IV cur_ix = live_vals[snap->loop_cur_val_idx].iv;

        if (snap->loop_iter_is_defgv) {
            rpp_popfree_1_NN();
        }
        rpp_extend(1);
        PL_op = (OP *)snap->loop_op;
        cx = cx_pushblock(CXt_LOOP_LIST | (snap->loop_iter_is_defgv
                                           ? (CXp_FOR_DEF | CXp_FOR_GV) : CXp_FOR_PAD),
                          GIMME_V,
                          PL_stack_sp,
                          PL_savestack_ix);
        itersave = *itervar_p;
        if (snap->loop_iter_is_defgv) {
            SvREFCNT_inc_simple_void_NN((SV *)PL_defgv);
        }
        if (snap->rebuild_loop_cx == JIT_REBUILD_LIST_ITER) {
            *itervar_p = newSV(0);
            cx_pushloop_for(cx,
                            snap->loop_iter_is_defgv ? (void *)PL_defgv : (void *)itervar_p,
                            itersave);
            cx->blk_loop.state_u.stack.basesp = mark;
            cx->blk_loop.state_u.stack.ix = snap->loop_is_reversed
                                            ? (mark + cur_ix + 2) : (mark + cur_ix);
        }
        else {
            SV *elem = live_vals[snap->loop_elem_val_idx].sv;
            if (elem && SvPADTMP(elem)) {
                *itervar_p = newSVsv(elem);
            }
            else if (elem) {
                SvTEMP_off(elem);
                *itervar_p = SvREFCNT_inc_NN(elem);
            }
            else {
                *itervar_p = newSV(0);
            }
            cx_pushloop_for(cx,
                            snap->loop_iter_is_defgv ? (void *)PL_defgv : (void *)itervar_p,
                            itersave);
            cx->blk_loop.state_u.stack.basesp = mark;
            cx->blk_loop.state_u.stack.ix     = mark + 1 + cur_ix;
        }
    }
    if (snap->has_saved_curpm) {
        PL_curpm = inner_curpm;
    }

    /* 2. Restore active loop-body COP */
    if (snap->resume_cop) {
        PL_curcop = snap->resume_cop;
    }

    /* 3. Materialize dirty pad lexicals & object fields BEFORE pushing inner
     *    CXt_BLOCK frames, so save_clearsv() for loop-body `my` locals belongs
     *    to the CXt_LOOP_* savestack scope rather than an inner if/elsif block
     *    whose OP_LEAVE would prematurely wipe them out mid-iteration. */
    for (i = 0; i < snap->num_slots; i++) {
        const DeoptSlot *s = &snap->slots[i];
        switch (s->kind) {
        case DEOPT_DEST_PAD_IV:
            if (s->is_loop_local) {
                SvPADSTALE_off(PL_curpad[s->padix]);
                save_clearsv(&PL_curpad[s->padix]);
            }
            jit_sv_setiv_safe(aTHX_ PL_curpad[s->padix], live_vals[s->val_idx].iv);
            break;
        case DEOPT_DEST_PAD_NV:
            if (s->is_loop_local) {
                SvPADSTALE_off(PL_curpad[s->padix]);
                save_clearsv(&PL_curpad[s->padix]);
            }
            jit_sv_setnv_safe(aTHX_ PL_curpad[s->padix], live_vals[s->val_idx].nv);
            break;
        case DEOPT_DEST_PAD_SV:
            if (s->is_loop_local) {
                SvPADSTALE_off(PL_curpad[s->padix]);
                save_clearsv(&PL_curpad[s->padix]);
            }
            if (PL_curpad[s->padix] != live_vals[s->val_idx].sv) {
                sv_setsv(PL_curpad[s->padix], live_vals[s->val_idx].sv);
            }
            break;
        case DEOPT_DEST_PAD_LOCAL_ALIVE:
            SvPADSTALE_off(PL_curpad[s->padix]);
            save_clearsv(&PL_curpad[s->padix]);
            break;
        case DEOPT_DEST_EXT_IV:
            jit_sv_setiv_safe(aTHX_ s->ext_sv, live_vals[s->val_idx].iv);
            break;
        case DEOPT_DEST_EXT_NV:
            jit_sv_setnv_safe(aTHX_ s->ext_sv, live_vals[s->val_idx].nv);
            break;
        case DEOPT_DEST_EXT_SV:
            sv_setsv(s->ext_sv, live_vals[s->val_idx].sv);
            break;
        case DEOPT_DEST_STACK_IV:
        case DEOPT_DEST_STACK_NV:
        case DEOPT_DEST_STACK_PAD_SV:
        case DEOPT_DEST_STACK_SV:
            n_stack++;
            break;
        }
    }

    if (snap->block_depth > 0) {
        U8 bd;
        for (bd = 0; bd < snap->block_depth; bd++) {
            PERL_CONTEXT *bcx = cx_pushblock(CXt_BLOCK, G_VOID, PL_stack_sp, PL_savestack_ix);
            if (snap->has_saved_curpm) {
                bcx->blk_oldpm = (PMOP *)live_vals[snap->saved_curpm_val_idx + 1 + bd].sv;
            }
        }
    }

    /* 4. Reconstruct mid-expression stack operands */
    if (n_stack > 0) {
        U16 st_idx = 0;
        rpp_extend(n_stack);
        for (i = 0; i < snap->num_slots; i++) {
            const DeoptSlot *s = &snap->slots[i];
            switch (s->kind) {
            case DEOPT_DEST_STACK_IV:
                if (snap->push_mark_at_base && st_idx == snap->mark_base_slot) {
                    PUSHMARK(PL_stack_sp);
                }
                rpp_push_1_norc(newSViv(live_vals[s->val_idx].iv));
                st_idx++;
                break;
            case DEOPT_DEST_STACK_NV:
                if (snap->push_mark_at_base && st_idx == snap->mark_base_slot) {
                    PUSHMARK(PL_stack_sp);
                }
                rpp_push_1_norc(newSVnv(live_vals[s->val_idx].nv));
                st_idx++;
                break;
            case DEOPT_DEST_STACK_PAD_SV:
                if (snap->push_mark_at_base && st_idx == snap->mark_base_slot) {
                    PUSHMARK(PL_stack_sp);
                }
                rpp_push_1(PL_curpad[s->padix]);
                st_idx++;
                break;
            case DEOPT_DEST_STACK_SV:
                if (snap->push_mark_at_base && st_idx == snap->mark_base_slot) {
                    PUSHMARK(PL_stack_sp);
                }
                rpp_push_1(live_vals[s->val_idx].sv);
                st_idx++;
                break;
            case DEOPT_DEST_PAD_IV:
            case DEOPT_DEST_PAD_NV:
            case DEOPT_DEST_PAD_SV:
            case DEOPT_DEST_PAD_LOCAL_ALIVE:
            case DEOPT_DEST_EXT_IV:
            case DEOPT_DEST_EXT_NV:
            case DEOPT_DEST_EXT_SV:
                break;
            }
        }
    }

    if (snap->deopt_reason == JIT_DEOPT_COLD_BRANCH) {
        g_cold_exits++;
        if (snap->region && !jit_atomic_load_u32(&g_disabled_threads)) {
            snap->region->cold_exit_count++;
            if (snap->region->cold_exit_count >= JIT_MAX_LOOP_COLD_EXITS
                && (snap->region->normal_exits == 0
                    || snap->region->cold_exit_count * 2
                       >= (snap->region->normal_exits + snap->region->cold_exit_count))) {
                jit_region_disable_adaptive(aTHX_ snap->region, "loop_cold_storm");
            }
        }
    }
    else {
        g_mid_deopts++;
        if (snap->region && snap->deopt_reason == JIT_DEOPT_TYPE_GUARD
            && !jit_atomic_load_u32(&g_disabled_threads)) {
            if (++snap->region->mid_deopt_count >= JIT_MAX_MID_DEOPTS) {
                jit_region_disable_adaptive(aTHX_ snap->region, "loop_mid_deopt");
            }
        }
    }
    if (UNLIKELY(g_trace_flags & JIT_TRACE_DEOPT)) {
        const char *f = snap->resume_cop ? CopFILE(snap->resume_cop)
                      : (PL_curcop ? CopFILE(PL_curcop) : "?");
        if (jit_runtime_trace_match(f)) {
            const char *opname = (snap->resume_op && snap->resume_op->op_type < OP_max)
                                 ? PL_op_name[snap->resume_op->op_type] : "?";
            fprintf(stderr, "[jit:deopt] reason=%u op=%s at %s:%ld\n",
                    (unsigned)snap->deopt_reason, opname, f ? f : "?",
                    snap->resume_cop ? (long)CopLINE(snap->resume_cop)
                                     : (PL_curcop ? (long)CopLINE(PL_curcop) : 0L));
        }
    }

    /* 5. Dispatch pending safe signals (may longjmp via die!) */
    if (snap->check_signals) {
        JitStatefulFrame * volatile saved_sf = g_stateful_frame;
        volatile U8 prev_catch = g_loop_catch_throw;
        g_stateful_frame   = NULL;
        g_loop_catch_throw = 0;
        if (UNLIKELY(prev_catch != 0)) {
            dJMPENV;
            int jr = 0;
            JMPENV_PUSH(jr);
            if (jr == 0) {
                CATCH_SET(TRUE);
                PERL_ASYNC_CHECK();
            }
            JMPENV_POP;
            g_stateful_frame   = saved_sf;
            g_loop_catch_throw = prev_catch;
            if (jr != 0) {
                g_pending_jmp_ret = (I32)jr;
                return JIT_LOOP_THROW_SENTINEL;
            }
        }
        else {
            PERL_ASYNC_CHECK();
            g_stateful_frame   = saved_sf;
            g_loop_catch_throw = prev_catch;
        }
    }

    /* 6. Return resume_op to Perl_runops_standard */
    return snap->resume_op;
}

void
jit_helper_croak(pTHX_ const char *msg)
{
    Perl_croak(aTHX_ "%s", msg ? msg : "Perl::JIT croak");
}

bool
jit_check_direct_cv(pTHX_ JitCallGuard *cg)
{
    if (!cg || !cg->cv) {
        return FALSE;
    }
    if (cg->gv) {
        if (!isGV_with_GP(cg->gv) || !GvGP(cg->gv)) {
            return FALSE;
        }
        if (GvCVu(cg->gv) != cg->cv || CvROOT(cg->cv) != cg->cv_root) {
            return FALSE;
        }
    }
    else if (CvROOT(cg->cv) != cg->cv_root) {
        return FALSE;
    }
    cg->sub_gen = PL_sub_generation;
    return TRUE;
}

bool
jit_check_method_gen(pTHX_ JitCallGuard *cg)
{
    HV *cur;
    struct mro_meta *meta;
    if (!cg || !cg->stash || cg->pkg_len == 0) {
        return FALSE;
    }
    cur = gv_stashpvn(cg->pkg_name, cg->pkg_len, cg->pkg_utf8 ? SVf_UTF8 : 0);
    if (cur != cg->stash) {
        return FALSE;
    }
    meta = HvMROMETA(cur);
    if (!meta) {
        return FALSE;
    }
    if (meta->pkg_gen != cg->pkg_gen || meta->cache_gen != cg->cache_gen) {
        return FALSE;
    }
    if (cg->cv && CvROOT(cg->cv) != cg->cv_root) {
        return FALSE;
    }
    cg->sub_gen = PL_sub_generation;
    return TRUE;
}

SSize_t
jit_get_tmps_ix(pTHX)
{
    return PL_tmps_ix;
}

void
jit_unwind_tmps_above(pTHX_ SSize_t saved_ix, bool allow_destroy)
{
    if (PL_tmps_ix <= saved_ix) {
        return;
    }
    if (!allow_destroy) {
        SSize_t k;
        for (k = saved_ix + 1; k <= PL_tmps_ix; k++) {
            SV *sv = PL_tmps_stack[k];
            if (sv && SvREFCNT(sv) == 1) {
                if (SvOBJECT(sv) || SvTYPE(sv) > SVt_PVMG) {
                    return;
                }
                if (SvROK(sv)) {
                    SV *rv = SvRV(sv);
                    if (rv && SvREFCNT(rv) == 1
                        && (SvOBJECT(rv) || SvTYPE(rv) > SVt_PVMG)) {
                        return;
                    }
                }
            }
        }
    }
    {
        SSize_t old_floor = PL_tmps_floor;
        if (saved_ix > old_floor) {
            PL_tmps_floor = saved_ix;
        }
        free_tmps();
        PL_tmps_floor = old_floor;
    }
}

bool
jit_sub_entry_check(pTHX_ const JitRegion *reg, JitValue *out_args,
                    IV *out_depth_rem, IV *out_argc)
{
    PERL_CONTEXT *cx;
    AV *av;
    U8 i;
    I32 depth;
    SSize_t actual_argc;

    if (!reg || !out_args || !out_depth_rem || !out_argc || cxstack_ix < 0) {
        return FALSE;
    }
    cx = CX_CUR();
    if (CxTYPE(cx) != CXt_SUB || CxMULTICALL(cx) || !CxHASARGS(cx)) {
        return FALSE;
    }
    if (reg->sub_flags & JIT_SUB_CLONED_OK) {
        CV *cur_cv = cx->blk_sub.cv;
        if (!cur_cv || SvTYPE((SV *)cur_cv) != SVt_PVCV
            || CvISXSUB(cur_cv) || CvCLONE(cur_cv)
            || CvLVALUE(cur_cv) || CvCONST(cur_cv)
            || CvROOT(cur_cv) != reg->sub_cv_root) {
            return FALSE;
        }
        depth = CvDEPTH(cur_cv);
    }
    else {
        if (cx->blk_sub.cv != reg->sub_cv) {
            return FALSE;
        }
        if (reg->sub_self_gv) {
            if (!isGV_with_GP(reg->sub_self_gv) || !GvGP(reg->sub_self_gv)
                || GvCVu(reg->sub_self_gv) != reg->sub_cv) {
                return FALSE;
            }
        }
        depth = CvDEPTH(reg->sub_cv);
    }
    if (depth < 1 || depth >= 95) {
        return FALSE;
    }
    *out_depth_rem = (IV)(95 - depth);

    av = GvAV(PL_defgv);
    if (!av
        || (SvFLAGS(av) & (SVTYPEMASK | SVs_GMG | SVs_SMG | SVs_RMG | SVf_AMAGIC)) != SVt_PVAV) {
        return FALSE;
    }
    actual_argc = AvFILLp(av) + 1;
    if (actual_argc < 0) actual_argc = 0;
    if (reg->sub_flags & JIT_SUB_VARIADIC) {
        if (actual_argc < (SSize_t)reg->sub_min_argc) {
            return FALSE;
        }
    }
    else {
        if (actual_argc != (SSize_t)reg->sub_argc) {
            return FALSE;
        }
    }
    if (actual_argc > 0 && !AvARRAY(av)) {
        return FALSE;
    }
    *out_argc = (IV)actual_argc;
    for (i = 0; i < reg->sub_argc; i++) {
        SV *arg = ((SSize_t)i < actual_argc) ? AvARRAY(av)[i] : &PL_sv_undef;
        U8 pt = reg->sub_param_types[i];
        if (!arg) {
            arg = &PL_sv_undef;
        }
        if (SvGMAGICAL(arg)) {
            return FALSE;
        }
        if (pt == 1) { /* JT_I64 */
            if ((SSize_t)i >= actual_argc
                || (SvFLAGS(arg) & (JIT_SV_READ_IV_MASK | SVf_NOK | SVf_POK)) != JIT_SV_READ_IV_EXPECT) {
                return FALSE;
            }
            out_args[i].iv = SvIVX(arg);
        }
        else if (pt == 2) { /* JT_F64 */
            if ((SSize_t)i >= actual_argc) {
                return FALSE;
            }
            if ((SvFLAGS(arg) & (JIT_SV_READ_NV_MASK | SVf_POK)) == JIT_SV_READ_NV_EXPECT) {
                out_args[i].nv = SvNVX(arg);
            }
            else if ((SvFLAGS(arg) & (JIT_SV_READ_IV_MASK | SVf_POK)) == JIT_SV_READ_IV_EXPECT) {
                IV iv = SvIVX(arg);
                if (iv > 9007199254740992LL || iv < -9007199254740992LL) {
                    return FALSE;
                }
                out_args[i].nv = (NV)iv;
            }
            else {
                return FALSE;
            }
        }
        else { /* JT_SV */
            out_args[i].sv = arg;
        }
    }
    return TRUE;
}

OP *
jit_sub_return_iv(pTHX_ IV val)
{
    I32 cxix = cxstack_ix;
    PERL_CONTEXT *cx = &cxstack[cxix];
    U8 gimme = cx->blk_gimme;
    OP *retop = cx->blk_sub.retop;

    rpp_popfree_to(PL_stack_base + cx->blk_oldsp);
    if (PL_savestack_ix > cx->blk_oldsaveix) {
        LEAVE_SCOPE(cx->blk_oldsaveix);
        cx = &cxstack[cxix];
    }
    cx_popsub(cx);
    cx = &cxstack[cxix];
    cx_popblock(cx);
    cxstack_ix--;
    if (gimme != G_VOID) {
        rpp_extend(1);
        rpp_push_1(sv_2mortal(newSViv(val)));
    }
    return retop;
}

OP *
jit_sub_return_nv(pTHX_ NV val)
{
    I32 cxix = cxstack_ix;
    PERL_CONTEXT *cx = &cxstack[cxix];
    U8 gimme = cx->blk_gimme;
    OP *retop = cx->blk_sub.retop;

    rpp_popfree_to(PL_stack_base + cx->blk_oldsp);
    if (PL_savestack_ix > cx->blk_oldsaveix) {
        LEAVE_SCOPE(cx->blk_oldsaveix);
        cx = &cxstack[cxix];
    }
    cx_popsub(cx);
    cx = &cxstack[cxix];
    cx_popblock(cx);
    cxstack_ix--;
    if (gimme != G_VOID) {
        rpp_extend(1);
        rpp_push_1(sv_2mortal(newSVnv(val)));
    }
    return retop;
}

OP *
jit_sub_return_sv(pTHX_ SV *val)
{
    I32 cxix = cxstack_ix;
    PERL_CONTEXT *cx = &cxstack[cxix];
    U8 gimme = cx->blk_gimme;
    OP *retop = cx->blk_sub.retop;
    SV *copy = NULL;

    if (gimme != G_VOID) {
        copy = sv_mortalcopy(val ? val : &PL_sv_undef);
    }
    rpp_popfree_to(PL_stack_base + cx->blk_oldsp);
    if (PL_savestack_ix > cx->blk_oldsaveix) {
        LEAVE_SCOPE(cx->blk_oldsaveix);
        cx = &cxstack[cxix];
    }
    cx_popsub(cx);
    cx = &cxstack[cxix];
    cx_popblock(cx);
    cxstack_ix--;
    if (gimme != G_VOID) {
        rpp_extend(1);
        rpp_push_1(copy);
    }
    return retop;
}

OP *
jit_sub_return_bool(pTHX_ IV val)
{
    I32 cxix = cxstack_ix;
    PERL_CONTEXT *cx = &cxstack[cxix];
    U8 gimme = cx->blk_gimme;
    OP *retop = cx->blk_sub.retop;

    rpp_popfree_to(PL_stack_base + cx->blk_oldsp);
    if (PL_savestack_ix > cx->blk_oldsaveix) {
        LEAVE_SCOPE(cx->blk_oldsaveix);
        cx = &cxstack[cxix];
    }
    cx_popsub(cx);
    cx = &cxstack[cxix];
    cx_popblock(cx);
    cxstack_ix--;
    if (gimme != G_VOID) {
        rpp_extend(1);
        rpp_push_1(val ? &PL_sv_yes : &PL_sv_no);
    }
    return retop;
}

bool
jit_loop_can_return_sub(pTHX)
{
    I32 i;
    if (g_stateful_frame != NULL) {
        return TRUE;
    }
    i = cxstack_ix;
    while (i >= 0 && CxTYPE(&cxstack[i]) == CXt_BLOCK) {
        i--;
    }
    if (i < 0) {
        return FALSE;
    }
    {
        const PERL_CONTEXT *cx = &cxstack[i];
        if (CxTYPE(cx) != CXt_SUB || CxMULTICALL(cx)
            || !cx->blk_sub.cv || CvLVALUE(cx->blk_sub.cv)) {
            return FALSE;
        }
        return TRUE;
    }
}

SV *
jit_sv_mortalcopy_safe(pTHX_ SV *sv)
{
    return sv_mortalcopy(sv ? sv : &PL_sv_undef);
}

SV *
jit_sv_mortalcopy_nomagic(pTHX_ SV *sv)
{
    if (sv && SvGMAGICAL(sv)) {
        return NULL;
    }
    return sv_mortalcopy(sv ? sv : &PL_sv_undef);
}

static void
jit_unwind_enclosing_blocks(pTHX)
{
    while (cxstack_ix >= 0 && CxTYPE(&cxstack[cxstack_ix]) == CXt_BLOCK) {
        I32 bix = cxstack_ix;
        PERL_CONTEXT *bcx = &cxstack[bix];
        rpp_popfree_to(PL_stack_base + bcx->blk_oldsp);
        if (PL_savestack_ix > bcx->blk_oldsaveix) {
            LEAVE_SCOPE(bcx->blk_oldsaveix);
            bcx = &cxstack[bix];
        }
        cx_popblock(bcx);
        cxstack_ix--;
    }
}

OP *
jit_loop_return_sub_iv(pTHX_ IV val)
{
    if (g_stateful_frame != NULL) {
        g_stateful_frame->ret_sv  = sv_2mortal(newSViv(val));
        g_stateful_frame->has_ret = 1;
        return JIT_STATEFUL_RET_SENTINEL;
    }
    jit_unwind_enclosing_blocks(aTHX);
    return jit_sub_return_iv(aTHX_ val);
}

OP *
jit_loop_return_sub_nv(pTHX_ NV val)
{
    if (g_stateful_frame != NULL) {
        g_stateful_frame->ret_sv  = sv_2mortal(newSVnv(val));
        g_stateful_frame->has_ret = 1;
        return JIT_STATEFUL_RET_SENTINEL;
    }
    jit_unwind_enclosing_blocks(aTHX);
    return jit_sub_return_nv(aTHX_ val);
}

OP *
jit_loop_return_sub_sv(pTHX_ SV *val)
{
    I32 sub_ix;
    U8 gimme;
    SV *copy = NULL;
    I32 cxix;
    PERL_CONTEXT *cx;
    OP *retop;

    if (g_stateful_frame != NULL) {
        g_stateful_frame->ret_sv = (val && SvTEMP(val) && SvREFCNT(val) == 1 && !SvMAGICAL(val))
                                   ? val : sv_mortalcopy(val ? val : &PL_sv_undef);
        g_stateful_frame->has_ret = 1;
        return JIT_STATEFUL_RET_SENTINEL;
    }
    sub_ix = cxstack_ix;

    while (sub_ix >= 0 && CxTYPE(&cxstack[sub_ix]) == CXt_BLOCK) {
        sub_ix--;
    }
    gimme = (sub_ix >= 0) ? cxstack[sub_ix].blk_gimme : G_VOID;
    if (gimme != G_VOID) {
        copy = (val && SvTEMP(val) && SvREFCNT(val) == 1 && !SvMAGICAL(val))
               ? val : sv_mortalcopy(val ? val : &PL_sv_undef);
    }
    jit_unwind_enclosing_blocks(aTHX);
    cxix = cxstack_ix;
    cx = &cxstack[cxix];
    retop = cx->blk_sub.retop;
    rpp_popfree_to(PL_stack_base + cx->blk_oldsp);
    if (PL_savestack_ix > cx->blk_oldsaveix) {
        LEAVE_SCOPE(cx->blk_oldsaveix);
        cx = &cxstack[cxix];
    }
    cx_popsub(cx);
    cx = &cxstack[cxix];
    cx_popblock(cx);
    cxstack_ix--;
    if (gimme != G_VOID) {
        rpp_extend(1);
        rpp_push_1(copy);
    }
    return retop;
}

void
jit_pin_loop_elem(pTHX_ SV *sv)
{
    if (sv) {
        EXTEND_MORTAL(1);
        PL_tmps_stack[++PL_tmps_ix] = SvREFCNT_inc_simple_NN(sv);
    }
}

OP *
jit_deopt_materialize_iter_sv(pTHX_ const DeoptSnapshot *snap,
                              const JitValue *live_vals, SV *mut_iter_sv)
{
    OP *ret = jit_deopt_materialize(aTHX_ snap, live_vals);
    if (mut_iter_sv
        && (snap->rebuild_loop_cx == JIT_REBUILD_LAZYIV
            || snap->rebuild_loop_cx == JIT_REBUILD_LAZYIV_BLOCK)) {
        SV **itervar_p = snap->loop_iter_is_defgv
                         ? &GvSVn(PL_defgv)
                         : &PL_curpad[snap->loop_iter_padix];
        SV *old_iv = *itervar_p;
        *itervar_p = SvREFCNT_inc_simple_NN(mut_iter_sv);
        if (old_iv) {
            SvREFCNT_dec(old_iv);
        }
    }
    return ret;
}

static void
jit_push_stack_items_to_av_unsafe(pTHX_ AV *av, I32 cnt)
{
    if (!av) {
        if (cnt > 0) {
            rpp_popfree_to(PL_stack_sp - cnt);
        }
        return;
    }
    if ((SvFLAGS(av) & JIT_AV_WRITE_MASK) == JIT_AV_WRITE_EXPECT) {
        if (cnt > 0) {
            SSize_t base_off = (PL_stack_sp - PL_stack_base) - (SSize_t)cnt + 1;
            I32 k;
            for (k = 0; k < cnt; k++) {
                SV *item = PL_stack_base[base_off + k];
                av_push(av, newSVsv(item ? item : &PL_sv_undef));
            }
            rpp_popfree_to(PL_stack_base + base_off - 1);
        }
    }
    else {
        MAGIC *mg = SvTIED_mg((SV *)av, PERL_MAGIC_tied);
        if (mg) {
            SV *obj = SvTIED_obj((SV *)av, mg);
            I32 k;
            SV **saved_items = NULL;
            if (cnt > 0) {
                SSize_t base_off = (PL_stack_sp - PL_stack_base) - (SSize_t)cnt + 1;
                Newx(saved_items, cnt, SV *);
                SAVEFREEPV(saved_items);
                for (k = 0; k < cnt; k++) {
                    SV *item = PL_stack_base[base_off + k];
                    saved_items[k] = sv_mortalcopy(item ? item : &PL_sv_undef);
                }
                rpp_popfree_to(PL_stack_base + base_off - 1);
            }
            PUSHMARK(PL_stack_sp);
            rpp_extend((SSize_t)cnt + 1);
            rpp_push_1(obj);
            for (k = 0; k < cnt; k++) {
                rpp_push_1(saved_items[k]);
            }
            call_method("PUSH", G_DISCARD);
        }
        else {
            if (cnt > 0) {
                if (SvREADONLY(av)) {
                    rpp_popfree_to(PL_stack_sp - cnt);
                    Perl_croak_no_modify();
                }
                {
                    SSize_t base_off = (PL_stack_sp - PL_stack_base) - (SSize_t)cnt + 1;
                    I32 k;
                    for (k = 0; k < cnt; k++) {
                        SV *item = PL_stack_base[base_off + k];
                        av_push(av, newSVsv(item ? item : &PL_sv_undef));
                    }
                    rpp_popfree_to(PL_stack_base + base_off - 1);
                }
                if (SvSMAGICAL(av)) {
                    mg_set((SV *)av);
                }
            }
        }
    }
}

static I32
jit_push_0_to_tied_av(pTHX_ AV *av)
{
    if (!av || !SvRMAGICAL((SV *)av) || !SvTIED_mg((SV *)av, PERL_MAGIC_tied)) {
        return 0;
    }
    {
        dJMPENV;
        int jr = 0;
        AV * volatile vav = av;
        PAD * volatile caller_comppad = PL_comppad;
        SV ** volatile caller_curpad  = PL_curpad;
        PAD *real_comppad = jit_real_cx_comppad(aTHX);
        if (real_comppad && real_comppad != caller_comppad) {
            PL_comppad = real_comppad;
            PL_curpad  = PadARRAY(real_comppad);
        }
        ENTER;
        SAVETMPS;
        {
            SV *pav = (SV *)vav;
            SvREFCNT_inc_simple_void_NN(pav);
            SAVEFREESV(pav);
        }
        JMPENV_PUSH(jr);
        if (jr == 0) {
            CATCH_SET(TRUE);
            jit_push_stack_items_to_av_unsafe(aTHX_ vav, 0);
            FREETMPS;
            LEAVE;
        }
        JMPENV_POP;
        if (jr == 0) {
            PL_comppad = caller_comppad;
            PL_curpad  = caller_curpad;
        }
        return (I32)jr;
    }
}

static I32
jit_push_1sv_to_av_slow(pTHX_ AV *av, SV *val)
{
    dJMPENV;
    int jr = 0;
    AV * volatile vav = av;
    SV * volatile vv  = val ? val : &PL_sv_undef;
    PAD * volatile caller_comppad = PL_comppad;
    SV ** volatile caller_curpad  = PL_curpad;
    PAD *real_comppad = jit_real_cx_comppad(aTHX);
    if (real_comppad && real_comppad != caller_comppad) {
        PL_comppad = real_comppad;
        PL_curpad  = PadARRAY(real_comppad);
    }
    ENTER;
    SAVETMPS;
    {
        SV *pav = (SV *)vav;
        SvREFCNT_inc_simple_void_NN(pav);
        SAVEFREESV(pav);
    }
    JMPENV_PUSH(jr);
    if (jr == 0) {
        CATCH_SET(TRUE);
        rpp_extend(1);
        rpp_push_1(vv);
        jit_push_stack_items_to_av_unsafe(aTHX_ vav, 1);
        FREETMPS;
        LEAVE;
    }
    JMPENV_POP;
    if (jr == 0) {
        PL_comppad = caller_comppad;
        PL_curpad  = caller_curpad;
    }
    return (I32)jr;
}

static I32
jit_push_1sv_to_av(pTHX_ AV *av, SV *val)
{
    SV *v = val ? val : &PL_sv_undef;
    if (jit_av_push_sv(aTHX_ av, v, NULL)) {
        return 0;
    }
    return jit_push_1sv_to_av_slow(aTHX_ av, v);
}

static I32
jit_stateful_collect_return(pTHX_ SSize_t base_sp, JitStatefulRet *ret)
{
    SSize_t n = (PL_stack_sp - PL_stack_base) - base_sp;
    U8 want = ret ? ret->want : 1;

    if (want == 0 || n <= 0) {
        if (n > 0) {
            rpp_popfree_to(PL_stack_base + base_sp);
        }
        if (ret) {
            ret->sv = &PL_sv_undef;
        }
        return 2;
    }
    if (n == 1 || want == 1) {
        dJMPENV;
        int jr = 0;
        SV * volatile mc = NULL;
        SV * volatile r = *PL_stack_sp;
        SSize_t volatile v_base = base_sp;
        PAD * volatile caller_comppad = PL_comppad;
        SV ** volatile caller_curpad  = PL_curpad;
        PAD *real_comppad = jit_real_cx_comppad(aTHX);
        if (real_comppad && real_comppad != caller_comppad) {
            PL_comppad = real_comppad;
            PL_curpad  = PadARRAY(real_comppad);
        }
        JMPENV_PUSH(jr);
        if (jr == 0) {
            CATCH_SET(TRUE);
#ifdef PERL_RC_STACK
            mc = sv_mortalcopy(r ? r : &PL_sv_undef);
#else
            mc = (r && SvTEMP(r) && SvREFCNT(r) == 1 && !SvMAGICAL(r))
                 ? r : sv_mortalcopy(r ? r : &PL_sv_undef);
#endif
            rpp_popfree_to(PL_stack_base + v_base);
            JMPENV_POP;
        }
        else {
            JMPENV_POP;
            return (I32)(-jr);
        }
        PL_comppad = caller_comppad;
        PL_curpad  = caller_curpad;
        if (ret) {
            ret->sv = mc;
        }
        return 1;
    }
    /* want == 2 && n > 1 */
    {
        dJMPENV;
        int jr = 0;
        AV * volatile push_av = ret->push_av;
        volatile I32 cnt = (I32)n;
        PAD * volatile caller_comppad = PL_comppad;
        SV ** volatile caller_curpad  = PL_curpad;
        PAD *real_comppad = jit_real_cx_comppad(aTHX);
        if (real_comppad && real_comppad != caller_comppad) {
            PL_comppad = real_comppad;
            PL_curpad  = PadARRAY(real_comppad);
        }
        ENTER;
        SAVETMPS;
        if (push_av) {
            SV *pav = (SV *)push_av;
            SvREFCNT_inc_simple_void_NN(pav);
            SAVEFREESV(pav);
        }
        JMPENV_PUSH(jr);
        if (jr == 0) {
            CATCH_SET(TRUE);
            jit_push_stack_items_to_av_unsafe(aTHX_ push_av, cnt);
            FREETMPS;
            LEAVE;
        }
        JMPENV_POP;
        if (jr != 0) {
            return (I32)(-jr);
        }
        PL_comppad = caller_comppad;
        PL_curpad  = caller_curpad;
        ret->sv = &PL_sv_undef;
        return 3;
    }
}

I32
jit_stateful_sub_deopt(pTHX_ CV *cv, OP *deopt_op, COP *deopt_cop,
                       PAD *saved_comppad, SV **saved_curpad,
                       I32 saved_depth, U8 bdepth, U8 prologue_shifted,
                       const PADOFFSET *locals, U16 num_locals,
                       const JitValue *stk_vals, const U8 *stk_types, U8 n_stk,
                       const U8 *mark_offs, U8 n_marks,
                       JitStatefulRet *ret)
{
    dJMPENV;
    int jr = 0;
    OP * volatile saved_op = PL_op;
    COP * volatile saved_cop = PL_curcop;
    SSize_t volatile base_sp = PL_stack_sp - PL_stack_base;
    JitStatefulFrame f;
    JitTopOuterCx * volatile reuse_outer = NULL;
    U8 si;
    U8 mi = 0;

    memset(&f, 0, sizeof(f));
    if (ret) {
        ret->did_deopt = 1;
    }
    if (n_stk > 0) {
        g_mid_deopts++;
    }
    else {
        g_cold_exits++;
    }
    if (UNLIKELY(g_trace_flags & JIT_TRACE_DEOPT)) {
        const char *file = deopt_cop ? CopFILE(deopt_cop)
                         : (PL_curcop ? CopFILE(PL_curcop) : "?");
        if (jit_runtime_trace_match(file)) {
            const char *opname = (deopt_op && deopt_op->op_type < OP_max)
                                 ? PL_op_name[deopt_op->op_type] : "?";
            fprintf(stderr, "[jit:deopt] stateful n_stk=%u op=%s at %s:%ld\n",
                    (unsigned)n_stk, opname, file ? file : "?",
                    deopt_cop ? (long)CopLINE(deopt_cop)
                              : (PL_curcop ? (long)CopLINE(PL_curcop) : 0L));
        }
    }
    f.cv                   = cv;
    f.saved_comppad        = saved_comppad;
    f.saved_curpad         = saved_curpad;
    f.saved_depth          = saved_depth;
    f.prologue_block_depth = bdepth;
    f.prologue_shifted     = prologue_shifted;
    f.want                 = ret ? ret->want : 1;
    f.num_locals           = num_locals;
    f.local_padix          = locals;
    f.call_ret             = ret;

    if (g_top_outer_cx && g_top_outer_cx->sret == ret
        && g_top_outer_cx->cv == cv && !g_top_outer_cx->popped
        && cxstack_ix == g_top_outer_cx->cxix
        && CxTYPE(&cxstack[cxstack_ix]) == CXt_SUB
        && cxstack[cxstack_ix].blk_sub.cv == cv) {
        /* Direct-to-Perl deopt: reuse the already-live CXt_SUB pushed by
         * Perl's pp_entersub (preserving original retop!), materialize locals,
         * @_ shift, block frames, operand stack, and marks, then return
         * JIT_SSUB_DEOPT_RESUME_OP so jit_stateful_top_dispatch hands deopt_op
         * straight back to Perl's own CALLRUNOPS loop (no nested runloop!). */
        U16 li;
        U8 bi;
        reuse_outer = g_top_outer_cx;
        if (prologue_shifted > 0) {
            AV *av = GvAV(PL_defgv);
            if (av) {
                U8 sh;
                for (sh = 0; sh < prologue_shifted; sh++) {
                    SV *s = av_shift(av);
                    if (AvREAL(av) && s && s != &PL_sv_undef) {
                        SvREFCNT_dec(s);
                    }
                }
            }
        }
        for (li = 0; li < num_locals; li++) {
            PADOFFSET pix = locals[li];
            if (pix != 0 && PL_curpad[pix]) {
                if (SvTYPE(PL_curpad[pix]) != SVt_PVHV && SvTYPE(PL_curpad[pix]) != SVt_PVAV) {
                    SvPADSTALE_off(PL_curpad[pix]);
                }
                save_clearsv(&PL_curpad[pix]);
            }
        }
        for (bi = 0; bi < bdepth; bi++) {
            (void)cx_pushblock(CXt_BLOCK, G_VOID, PL_stack_sp, PL_savestack_ix);
        }
        if (n_stk > 0 && stk_vals && stk_types) {
            rpp_extend((SSize_t)n_stk);
            for (si = 0; si < n_stk; si++) {
                U8 st;
                while (mi < n_marks && mark_offs && mark_offs[mi] == si) {
                    PUSHMARK(PL_stack_sp);
                    mi++;
                }
                st = stk_types[si];
                if (st == 1) { /* JT_I64 */
                    rpp_push_1(sv_2mortal(newSViv(stk_vals[si].iv)));
                }
                else if (st == 2) { /* JT_F64 */
                    rpp_push_1(sv_2mortal(newSVnv(stk_vals[si].nv)));
                }
                else if (st == 3) { /* JT_BOOL */
                    rpp_push_1(stk_vals[si].iv ? &PL_sv_yes : &PL_sv_no);
                }
                else {
                    rpp_push_1(stk_vals[si].sv ? stk_vals[si].sv : &PL_sv_undef);
                }
            }
        }
        while (mi < n_marks && mark_offs && mark_offs[mi] == n_stk) {
            PUSHMARK(PL_stack_sp);
            mi++;
        }
        if (deopt_cop) {
            PL_curcop = deopt_cop;
        }
        reuse_outer->deopt_op = deopt_op;
        reuse_outer->popped   = TRUE;
        return JIT_SSUB_DEOPT_RESUME_OP;
    }
    jit_stateful_push_sub_cx(aTHX_ &f, deopt_op);
    if (n_stk > 0 && stk_vals && stk_types) {
        rpp_extend((SSize_t)n_stk);
        for (si = 0; si < n_stk; si++) {
            U8 st;
            while (mi < n_marks && mark_offs && mark_offs[mi] == si) {
                PUSHMARK(PL_stack_sp);
                mi++;
            }
            st = stk_types[si];
            if (st == 1) { /* JT_I64 */
                rpp_push_1(sv_2mortal(newSViv(stk_vals[si].iv)));
            }
            else if (st == 2) { /* JT_F64 */
                rpp_push_1(sv_2mortal(newSVnv(stk_vals[si].nv)));
            }
            else if (st == 3) { /* JT_BOOL */
                rpp_push_1(stk_vals[si].iv ? &PL_sv_yes : &PL_sv_no);
            }
            else {
                rpp_push_1(stk_vals[si].sv ? stk_vals[si].sv : &PL_sv_undef);
            }
        }
    }
    while (mi < n_marks && mark_offs && mark_offs[mi] == n_stk) {
        PUSHMARK(PL_stack_sp);
        mi++;
    }
    if (deopt_cop) {
        PL_curcop = deopt_cop;
    }
    {
        volatile U8 prev_catch = g_loop_catch_throw;
        volatile bool prev_bypass = g_top_ssub_bypass;
        g_loop_catch_throw = 0;
        JMPENV_PUSH(jr);
        if (jr == 0) {
            CATCH_SET(TRUE);
            PL_op = deopt_op;
            if (LIKELY(PL_op != NULL)) {
                g_top_ssub_bypass = TRUE;
                PL_op = PL_op->op_ppaddr(aTHX);
                g_top_ssub_bypass = prev_bypass;
            }
            if (PL_op) {
                CALLRUNOPS(aTHX);
            }
            JMPENV_POP;
            g_loop_catch_throw = prev_catch;
        }
        else {
            g_top_ssub_bypass = prev_bypass;
            JMPENV_POP;
            g_loop_catch_throw = prev_catch;
            if (reuse_outer) {
                reuse_outer->popped = TRUE;
            }
            PL_op = saved_op;
            return (I32)(-jr);
        }
    }

    if (reuse_outer) {
        /* pp_leavesub already popped the reused CXt_SUB and restored prevcomppad */
        reuse_outer->popped = TRUE;
    }
    else {
        /* leavesub restored prevcomppad (the real enclosing CXt_SUB pad); restore
         * our zero-CXt_SUB caller's pad on normal return. */
        PL_comppad = saved_comppad;
        PL_curpad  = saved_curpad;
    }
    PL_op     = saved_op;
    PL_curcop = saved_cop;
    return jit_stateful_collect_return(aTHX_ base_sp, ret);
}

PERL_STATIC_INLINE void
jit_region_release_fast(pTHX_ JitRegion *reg, bool release_svs)
{
    if (LIKELY(reg && reg->refcnt > 1)) {
        reg->refcnt--;
        return;
    }
    jit_region_release(aTHX_ reg, release_svs);
}

static I32
jit_stateful_run_loop_resume(pTHX_ JitStatefulFrame *frame, OP *next_op,
                             OP *saved_op, COP *saved_cop, SSize_t base_sp,
                             JitStatefulRet *ret)
{
    dJMPENV;
    int jr = 0;
    OP * volatile v_saved_op = saved_op;
    COP * volatile v_saved_cop = saved_cop;
    SSize_t volatile v_base_sp = base_sp;
    JitStatefulRet * volatile v_ret = ret;
    volatile U8 v_prev_catch = g_loop_catch_throw;

    if (!frame->pushed_sub_cx) {
        jit_stateful_push_sub_cx(aTHX_ frame, next_op);
    }
    g_loop_catch_throw = 0;
    JMPENV_PUSH(jr);
    if (jr == 0) {
        CATCH_SET(TRUE);
        PL_op = next_op;
        CALLRUNOPS(aTHX);
        JMPENV_POP;
        g_loop_catch_throw = v_prev_catch;
    }
    else {
        JMPENV_POP;
        g_loop_catch_throw = v_prev_catch;
        PL_op = v_saved_op;
        return (I32)(-jr);
    }
    PL_comppad = frame->saved_comppad;
    PL_curpad  = frame->saved_curpad;
    PL_op      = v_saved_op;
    PL_curcop  = v_saved_cop;
    return jit_stateful_collect_return(aTHX_ v_base_sp, v_ret);
}

I32
jit_stateful_sub_deopt_args(pTHX_ const JitStatefulDeoptArgs *a)
{
    if (a->has_locals) {
        return jit_stateful_sub_deopt(aTHX_ a->cv, a->deopt_op, a->deopt_cop,
                                      a->saved_comppad, a->saved_curpad,
                                      a->saved_depth, a->bdepth, a->prologue_shifted,
                                      a->locals, a->num_locals,
                                      a->stk_vals, a->stk_types, a->n_stk,
                                      a->mark_offs, a->n_marks, a->ret);
    }
    return jit_stateful_sub_deopt(aTHX_ a->cv, a->deopt_op, a->deopt_cop,
                                  PL_comppad, PL_curpad, CvDEPTH(a->cv),
                                  a->bdepth, a->prologue_shifted,
                                  NULL, 0,
                                  a->stk_vals, a->stk_types, a->n_stk,
                                  a->mark_offs, a->n_marks, a->ret);
}

I32
jit_stateful_run_loop(pTHX_ JitStatefulLoopSite *site,
                      PAD *saved_comppad, SV **saved_curpad,
                      I32 saved_depth, JitStatefulRet *ret)
{
    JitRegion *lreg         = site->cached_reg;
    CV *cv                  = (ret && ret->callee_cv) ? ret->callee_cv : site->cv;
    OP *enterloop_op        = site->enterloop_op;
    COP *cur_cop            = site->cur_cop;
    U8 bdepth               = site->bdepth;
    const PADOFFSET *locals = site->locals;
    U16 num_locals          = site->num_locals;
    OP *saved_op            = PL_op;
    COP *saved_cop          = PL_curcop;
    SSize_t base_sp         = PL_stack_sp - PL_stack_base;
    OP *next_op             = NULL;
    JitStatefulFrame frame;
    JitStatefulFrame *prev_sf;
    I32 throw_jr            = 0;

    if (LIKELY(lreg != NULL)) {
        if (UNLIKELY(!lreg->sub_alive || !lreg->code_fn
                     || lreg->deopt_count >= JIT_MAX_ENTRY_DEOPTS)) {
            JitRegion *dead_reg = lreg;
            site->cached_reg = NULL;
            lreg = NULL;
            jit_region_release_fast(aTHX_ dead_reg, TRUE);
        }
        else if (UNLIKELY(!jit_runtime_is_enabled())) {
            lreg = NULL;
        }
    }
    else {
        lreg = jit_runtime_lookup_op_region(aTHX_ enterloop_op);
        if (lreg) {
            lreg->refcnt++;
            site->cached_reg = lreg;
        }
    }

    if (UNLIKELY(!lreg || !lreg->no_direct_croak)) {
        return jit_stateful_sub_deopt(aTHX_ cv, enterloop_op,
                                      cur_cop ? cur_cop : PL_curcop,
                                      saved_comppad, saved_curpad, saved_depth,
                                      bdepth, site->prologue_shifted,
                                      locals, num_locals,
                                      NULL, NULL, 0, NULL, 0, ret);
    }

    prev_sf                    = g_stateful_frame;
    frame.prev                 = prev_sf;
    frame.cv                   = cv;
    frame.saved_comppad        = saved_comppad;
    frame.saved_curpad         = saved_curpad;
    frame.saved_depth          = saved_depth;
    frame.prologue_block_depth = bdepth;
    frame.prologue_shifted     = site->prologue_shifted;
    frame.pushed_sub_cx        = 0;
    frame.want                 = ret ? ret->want : 1;
    frame.has_ret              = 0;
    frame.ret_sv               = NULL;
    frame.num_locals           = num_locals;
    frame.local_padix          = locals;
    frame.call_ret             = ret;
    g_stateful_frame           = &frame;

    if (cur_cop) {
        PL_curcop = cur_cop;
    }
    PL_op = enterloop_op;
    lreg->refcnt++;

    {
        U8 prev_catch = g_loop_catch_throw;
        g_loop_catch_throw = 1;
        next_op = lreg->code_fn(aTHX);
        g_loop_catch_throw = prev_catch;
        if (UNLIKELY(next_op == JIT_LOOP_THROW_SENTINEL)) {
            throw_jr          = g_pending_jmp_ret;
            g_pending_jmp_ret = 0;
        }
    }

    g_stateful_frame = prev_sf;
    if (UNLIKELY(throw_jr != 0)) {
        if (!frame.pushed_sub_cx) {
            PADLIST *pl = CvPADLIST(cv);
            I32 my_d = saved_depth + 1;
            PAD *my_pad = (pl && my_d >= 1 && my_d <= PadlistMAX(pl))
                          ? PadlistARRAY(pl)[my_d] : NULL;
            SV **callee_pad = my_pad ? PadARRAY(my_pad) : NULL;
            if (CvDEPTH(cv) > saved_depth) {
                CvDEPTH(cv) = saved_depth;
            }
            /* Restore PL_comppad/PL_curpad ONLY if dounwind() did not already
             * unwind past our caller to an outer eval frame's pad. */
            if (my_pad && PL_comppad == my_pad) {
                PL_comppad = saved_comppad;
                PL_curpad  = saved_curpad;
            }
            if (callee_pad) {
                (void)jit_stateful_clear_locals(aTHX_ callee_pad, locals, num_locals);
            }
        }
        PL_op = saved_op;
        jit_region_release_fast(aTHX_ lreg, TRUE);
        return -throw_jr;
    }

    jit_region_release_fast(aTHX_ lreg, TRUE);

    if (LIKELY(next_op == JIT_STATEFUL_RET_SENTINEL)) {
        SV **callee_pad = PL_curpad;
        I32 cjr;
        if (ret) {
            ret->sv = frame.ret_sv ? frame.ret_sv : &PL_sv_undef;
        }
        CvDEPTH(cv) = saved_depth;
        PL_comppad  = saved_comppad;
        PL_curpad   = saved_curpad;
        PL_op       = saved_op;
        PL_curcop   = saved_cop;
        cjr = jit_stateful_clear_locals(aTHX_ callee_pad, locals, num_locals);
        if (UNLIKELY(cjr != 0)) {
            return (I32)(-cjr);
        }
        return 1;
    }

    return jit_stateful_run_loop_resume(aTHX_ &frame, next_op,
                                        saved_op, saved_cop, base_sp, ret);
}

PERL_STATIC_INLINE bool
jit_slot_can_dispatch(pTHX)
{
    if (UNLIKELY(PL_perldb || jit_atomic_load_u32(&g_disabled_threads))) {
        return FALSE;
    }
#ifndef NO_TAINT_SUPPORT
    if (UNLIKELY(PL_tainting)) {
        return FALSE;
    }
#endif
    return TRUE;
}

static void
jit_slot_try_compile(pTHX_ JitSubSlot *slot, CV *active_cv)
{
    if (!slot || !slot->in_table || slot->kind != JIT_SLOT_NONE
        || slot->compile_tried || !active_cv || !jit_runtime_is_enabled()) {
        return;
    }
    if (++slot->call_count >= g_threshold) {
        JitRegion *sreg;
        slot->compile_tried = 1;
        /* If a stateless jit_sub.c region is already compiled, bridge it into
         * JitSubSlot via a lightweight native adapter calling sub_inner_fn
         * directly (preserving full native self-recursion with zero call_sv). */
        {
            JitRegion *sub_reg = jit_runtime_lookup_sub_region(aTHX_ active_cv);
            if (sub_reg != NULL) {
                JitStatefulSubFn adapter = jit_sub_compile_slot_adapter(aTHX_ sub_reg);
                if (adapter) {
                    JIT_LOCK();
                    if (slot->in_table && !jit_atomic_load_u32(&g_disabled_threads)) {
                        jit_region_retain(sub_reg);
                        slot->kind        = JIT_SLOT_STATELESS_SUB;
                        slot->region      = sub_reg;
                        slot->owns_region = 1;
                        slot->stateful_fn = adapter;
                        slot->sub_gen     = PL_sub_generation;
                    }
                    JIT_UNLOCK();
                }
                return;
            }
        }
        sreg = jit_compile_stateful_sub(aTHX_ slot, active_cv);
        if (sreg && sreg->sub_inner_fn) {
            JitRegion *drop_sreg = NULL;
            JIT_LOCK();
            if (slot->in_table && !jit_atomic_load_u32(&g_disabled_threads)) {
                slot->kind        = JIT_SLOT_STATEFUL_SUB;
                slot->region      = sreg;
                slot->owns_region = 1;
                slot->stateful_fn = (JitStatefulSubFn)sreg->sub_inner_fn;
                slot->sub_gen     = PL_sub_generation;
                g_regions_compiled++;
            }
            else {
                drop_sreg = sreg;
            }
            JIT_UNLOCK();
            if (drop_sreg) {
                jit_region_free(aTHX_ drop_sreg, TRUE);
            }
        }
        else {
            JIT_LOCK();
            g_regions_rejected++;
            JIT_UNLOCK();
        }
    }
}

static JitSubSlot *
jit_slot_resolve_method_pic(pTHX_ JitPerlCallRuntime *site, SV *inv, CV **out_cv)
{
    SV *rv;
    HV *stash;
    struct mro_meta *meta;
    U32 pgen, cgen;
    U8 k;
    JitMethodPicEntry *slot_entry = NULL;

    if (!site || !site->is_method || !site->dispatch_sv || !SvPOK(site->dispatch_sv)
        || !inv || !SvROK(inv) || SvGMAGICAL(inv)) {
        return NULL;
    }
    rv = SvRV(inv);
    if (!rv || !SvOBJECT(rv)) {
        return NULL;
    }
    stash = SvSTASH(rv);
    if (!stash || !HvARRAY(stash)) {
        return NULL;
    }
    meta = HvMROMETA(stash);
    if (!meta) {
        return NULL;
    }
    pgen = meta->pkg_gen;
    cgen = meta->cache_gen;

    /* 1. Probe existing 2-entry PIC */
    for (k = 0; k < JIT_METHOD_PIC_SIZE; k++) {
        JitMethodPicEntry *pe = &site->pic[k];
        if (pe->stash == stash) {
            if (LIKELY(pe->mro_meta == meta
                       && pe->pkg_gen == pgen && pe->cache_gen == cgen
                       && pe->sub_slot && pe->sub_slot->in_table
                       && pe->callee_cv && CvROOT(pe->callee_cv) == pe->cv_root)) {
                if (out_cv) *out_cv = pe->callee_cv;
                return pe->sub_slot;
            }
            slot_entry = pe;
            break;
        }
    }

    /* 2. If not present, claim an empty PIC entry (if any) */
    if (!slot_entry) {
        for (k = 0; k < JIT_METHOD_PIC_SIZE; k++) {
            if (site->pic[k].stash == NULL) {
                slot_entry = &site->pic[k];
                break;
            }
        }
    }
    if (!slot_entry) {
        /* 3rd distinct class (megamorphic): leave 2 hot entries intact */
        return NULL;
    }

    /* 3. Resolve method via Perl MRO (without AUTOLOAD) and populate PIC entry */
    {
        GV *mgv = gv_fetchmethod_sv_flags(stash, site->dispatch_sv, 0);
        meta = HvMROMETA(stash);
        if (mgv && isGV_with_GP(mgv) && meta) {
            CV *mcv = GvCV(mgv);
            OP *fop = mcv ? jit_cv_first_op(mcv) : NULL;
            if (fop && !CvISXSUB(mcv)) {
                JitSubSlot *nslot = jit_sub_slot_get_or_create(aTHX_ fop, mcv);
                if (nslot) {
                    if (slot_entry->sub_slot) {
                        jit_sub_slot_release(slot_entry->sub_slot);
                    }
                    if (!slot_entry->stash) {
                        SvREFCNT_inc_simple_void_NN((SV *)stash);
                        slot_entry->stash = stash;
                    }
                    slot_entry->mro_meta  = meta;
                    slot_entry->sub_slot  = nslot;
                    slot_entry->callee_cv = mcv;
                    slot_entry->cv_root   = CvROOT(mcv);
                    slot_entry->pkg_gen   = meta->pkg_gen;
                    slot_entry->cache_gen = meta->cache_gen;
                    if (out_cv) *out_cv = mcv;
                    return nslot;
                }
            }
        }
        /* Method deleted/changed to XSUB/AUTOLOAD: drop stale slot */
        if (slot_entry->sub_slot) {
            jit_sub_slot_release(slot_entry->sub_slot);
            slot_entry->sub_slot = NULL;
        }
        slot_entry->callee_cv = NULL;
        slot_entry->cv_root   = NULL;
        if (slot_entry->stash == stash && meta) {
            slot_entry->mro_meta  = meta;
            slot_entry->pkg_gen   = meta->pkg_gen;
            slot_entry->cache_gen = meta->cache_gen;
        }
    }
    return NULL;
}

PERL_STATIC_INLINE bool
jit_slot_resolve_direct(pTHX_ const JitPerlCallRuntime *site,
                        const JitSubSlot *slot, CV **out_cv)
{
    SV *dsv = site->dispatch_sv;
    CV *cur_cv = NULL;
    PERL_UNUSED_CONTEXT;
    if (!slot || site->is_method) {
        return FALSE;
    }
    if (LIKELY(dsv && isGV_with_GP(dsv) && GvGP((GV *)dsv))) {
        cur_cv = GvCVu((GV *)dsv);
    }
    else if (dsv && SvROK(dsv) && SvTYPE(SvRV(dsv)) == SVt_PVCV) {
        cur_cv = (CV *)SvRV(dsv);
    }
    if (!cur_cv || SvTYPE((SV *)cur_cv) != SVt_PVCV || CvISXSUB(cur_cv)
        || CvROOT(cur_cv) != slot->cv_root) {
        return FALSE;
    }
    if (slot->is_cloned) {
        if (!CvCLONED(cur_cv)) {
            return FALSE;
        }
    }
    else if (cur_cv != slot->callee_cv) {
        return FALSE;
    }
    if (out_cv) *out_cv = cur_cv;
    return TRUE;
}

static I32
jit_slot_call_loop_wrapper_slow(pTHX_ JitSubSlot *slot, JitRegion *lreg, CV *cv,
                                OP *start_op,
                                PAD *saved_comppad, SV **saved_curpad,
                                OP *saved_op, COP *saved_cop, SSize_t saved_sp,
                                JitStatefulFrame *saved_sf)
{
    dJMPENV;
    int jr = 0;
    JitSubSlot * volatile v_slot = slot;
    JitRegion * volatile v_reg   = lreg;
    CV * volatile v_cv           = cv;
    PAD * volatile v_comppad     = saved_comppad;
    SV ** volatile v_curpad      = saved_curpad;
    OP * volatile v_saved_op     = saved_op;
    COP * volatile v_saved_cop   = saved_cop;
    SSize_t volatile v_saved_sp  = saved_sp;
    JitStatefulFrame * volatile v_saved_sf = saved_sf;
    volatile U8 v_prev_catch     = g_loop_catch_throw;

    /* Ensure cv has a real CXt_SUB on PL_cxstack (with prevcomppad set to the
     * real enclosing CXt_SUB pad) before running Perl ops that may throw. */
    if (!slot->lw_frame.pushed_sub_cx) {
        jit_stateful_push_sub_cx(aTHX_ &slot->lw_frame, start_op);
    }

    g_loop_catch_throw = 0;
    JMPENV_PUSH(jr);
    if (jr == 0) {
        CATCH_SET(TRUE);
        PL_op = start_op;
        CALLRUNOPS(aTHX);
        JMPENV_POP;
        g_loop_catch_throw = v_prev_catch;
    }
    else {
        JMPENV_POP;
        g_loop_catch_throw = v_prev_catch;
        v_slot->in_call    = 0;
        PL_op              = v_saved_op;
        g_stateful_frame   = v_saved_sf;
        jit_region_release_fast(aTHX_ v_reg, TRUE);
        SvREFCNT_dec_NN((SV *)v_cv);
        return (I32)jr;
    }

    v_slot->in_call  = 0;
    if (PL_stack_sp > PL_stack_base + v_saved_sp) {
        rpp_popfree_to(PL_stack_base + v_saved_sp);
    }
    PL_comppad       = v_comppad;
    PL_curpad        = v_curpad;
    PL_op            = v_saved_op;
    PL_curcop        = v_saved_cop;
    g_stateful_frame = v_saved_sf;
    jit_region_release_fast(aTHX_ v_reg, TRUE);
    SvREFCNT_dec_NN((SV *)v_cv);
    return 0;
}

void
jit_sv_refcnt_dec_slow(pTHX_ SV *sv)
{
    if (sv) {
        if (UNLIKELY(g_loop_catch_throw)) {
            /* Defer last-ref destruction to the enclosing FREETMPS so DESTROY
             * cannot longjmp past a zero-JMPENV no_direct_croak wrapper. */
            sv_2mortal(sv);
            return;
        }
        SvREFCNT_dec_NN(sv);
    }
}

I32
jit_slot_loop_wrapper_finish_cold(pTHX_ const JitLoopWrapperFinishArgs *a)
{
    JitSubSlot       *slot          = a->slot;
    JitRegion        *lreg          = a->lreg;
    CV               *cv            = a->cv;
    OP               *next_op       = a->next_op;
    PAD              *saved_comppad = a->saved_comppad;
    SV              **saved_curpad  = a->saved_curpad;
    OP               *saved_op      = a->saved_op;
    COP              *saved_cop     = a->saved_cop;
    SSize_t           saved_sp      = a->saved_sp;
    JitStatefulFrame *saved_sf      = a->saved_sf;
    if (next_op == JIT_LOOP_THROW_SENTINEL) {
        I32 jr            = g_pending_jmp_ret;
        PADLIST *pl       = CvPADLIST(cv);
        PAD *my_pad       = (pl && PadlistMAX(pl) >= 1) ? PadlistARRAY(pl)[1] : NULL;
        g_pending_jmp_ret = 0;
        if (!slot->lw_frame.pushed_sub_cx) {
            CvDEPTH(cv)   = 0;
            if (my_pad && PL_comppad == my_pad) {
                PL_comppad = saved_comppad;
                PL_curpad  = saved_curpad;
            }
        }
        slot->in_call     = 0;
        PL_op             = saved_op;
        g_stateful_frame  = saved_sf;
        jit_region_release_fast(aTHX_ lreg, TRUE);
        jit_sv_refcnt_dec_slow(aTHX_ (SV *)cv);
        return jr;
    }
    if (next_op == lreg->exit_op && !slot->lw_frame.pushed_sub_cx) {
        CvDEPTH(cv)      = 0;
        slot->in_call    = 0;
        if (PL_stack_sp > PL_stack_base + saved_sp) {
            rpp_popfree_to(PL_stack_base + saved_sp);
        }
        PL_comppad       = saved_comppad;
        PL_curpad        = saved_curpad;
        PL_op            = saved_op;
        PL_curcop        = saved_cop;
        g_stateful_frame = saved_sf;
        jit_region_release_fast(aTHX_ lreg, TRUE);
        jit_sv_refcnt_dec_slow(aTHX_ (SV *)cv);
        return 0;
    }
    return jit_slot_call_loop_wrapper_slow(aTHX_ slot, lreg, cv,
                                           next_op,
                                           saved_comppad, saved_curpad,
                                           saved_op, saved_cop, saved_sp,
                                           saved_sf);
}

static I32
jit_slot_call_loop_wrapper(pTHX_ JitSubSlot *slot, JitRegion *lreg, CV *cv)
{
    PAD *saved_comppad = PL_comppad;
    SV **saved_curpad  = PL_curpad;
    OP  *saved_op      = PL_op;
    COP *saved_cop     = PL_curcop;
    SSize_t saved_sp   = PL_stack_sp - PL_stack_base;
    JitStatefulFrame *saved_sf = g_stateful_frame;
    OP *stop_op        = lreg->exit_op;

    SvREFCNT_inc_simple_void_NN((SV *)cv);
    lreg->refcnt++;
    memset(&slot->lw_frame, 0, sizeof(slot->lw_frame));
    slot->lw_frame.prev          = saved_sf;
    slot->lw_frame.cv            = cv;
    slot->lw_frame.saved_comppad = saved_comppad;
    slot->lw_frame.saved_curpad  = saved_curpad;
    g_stateful_frame = &slot->lw_frame;
    slot->in_call    = 1;
    CvDEPTH(cv)      = 1;
    PL_comppad       = PadlistARRAY(CvPADLIST(cv))[1];
    PL_curpad        = PadARRAY(PL_comppad);
    PL_op            = lreg->entry_op;

    if (LIKELY(lreg->no_direct_croak)) {
        U8 prev_catch = g_loop_catch_throw;
        OP *next_op;
        g_loop_catch_throw = 1;
        next_op = lreg->code_fn(aTHX);
        g_loop_catch_throw = prev_catch;

        if (LIKELY(next_op == stop_op && !slot->lw_frame.pushed_sub_cx)) {
            CvDEPTH(cv)      = 0;
            slot->in_call    = 0;
            if (UNLIKELY(PL_stack_sp > PL_stack_base + saved_sp)) {
                rpp_popfree_to(PL_stack_base + saved_sp);
            }
            PL_comppad       = saved_comppad;
            PL_curpad        = saved_curpad;
            PL_op            = saved_op;
            PL_curcop        = saved_cop;
            g_stateful_frame = saved_sf;
            jit_region_release_fast(aTHX_ lreg, TRUE);
            SvREFCNT_dec_NN((SV *)cv);
            return 0;
        }
        if (next_op == JIT_LOOP_THROW_SENTINEL) {
            I32 jr            = g_pending_jmp_ret;
            PADLIST *pl       = CvPADLIST(cv);
            PAD *my_pad       = (pl && PadlistMAX(pl) >= 1) ? PadlistARRAY(pl)[1] : NULL;
            g_pending_jmp_ret = 0;
            if (!slot->lw_frame.pushed_sub_cx) {
                CvDEPTH(cv)   = 0;
                if (my_pad && PL_comppad == my_pad) {
                    PL_comppad = saved_comppad;
                    PL_curpad  = saved_curpad;
                }
            }
            slot->in_call     = 0;
            PL_op             = saved_op;
            g_stateful_frame  = saved_sf;
            jit_region_release_fast(aTHX_ lreg, TRUE);
            SvREFCNT_dec_NN((SV *)cv);
            return jr;
        }
        return jit_slot_call_loop_wrapper_slow(aTHX_ slot, lreg, cv,
                                               next_op,
                                               saved_comppad, saved_curpad,
                                               saved_op, saved_cop, saved_sp,
                                               saved_sf);
    }

    return jit_slot_call_loop_wrapper_slow(aTHX_ slot, lreg, cv,
                                           lreg->entry_op,
                                           saved_comppad, saved_curpad,
                                           saved_op, saved_cop, saved_sp,
                                           saved_sf);
}

I32
jit_call_slot_0arg(pTHX_ JitPerlCallRuntime *site, SV **out_sv)
{
    if (jit_slot_can_dispatch(aTHX) && site->sub_slot) {
        JitSubSlot *slot = site->sub_slot;
        CV *active_cv = NULL;
        if (slot->in_table && !slot->in_call && slot->region
            && slot->region->sub_alive
            && slot->region->deopt_count < JIT_MAX_ENTRY_DEOPTS
            && jit_slot_resolve_direct(aTHX_ site, slot, &active_cv)) {
            if (slot->kind == JIT_SLOT_STATELESS_SUB && slot->stateful_fn) {
                JitStatefulRet sret;
                I32 rc;
                sret.sv        = NULL;
                sret.push_av   = NULL;
                sret.callee_cv = active_cv;
                sret.want      = site->want_val;
                sret.argc      = 0;
                sret.did_deopt = 0;
                rc = slot->stateful_fn(aTHX_ &sret);
                if (rc > 0) {
                    if (site->want_val == 1 && out_sv) {
                        *out_sv = (rc == 1 && sret.sv) ? sret.sv : &PL_sv_undef;
                    }
                    return 0;
                }
            }
            else if (slot->kind == JIT_SLOT_STATEFUL_SUB && slot->stateful_fn
                && active_cv
                && !jit_cv_has_active_sub_cx(aTHX_ active_cv)) {
                JitStatefulFrame *saved_sf = g_stateful_frame;
                COP *saved_cop = PL_curcop;
                JitRegion *active_reg = slot->region;
                JitStatefulRet sret;
                I32 rc;
                sret.sv        = NULL;
                sret.push_av   = NULL;
                sret.callee_cv = active_cv;
                sret.want      = site->want_val;
                sret.argc      = 0;
                sret.did_deopt = 0;
                SvREFCNT_inc_simple_void_NN((SV *)active_cv);
                active_reg->refcnt++;
                g_stateful_frame = NULL;
                if (site->call_cop) {
                    PL_curcop = site->call_cop;
                }
                rc = slot->stateful_fn(aTHX_ &sret);
                PL_curcop        = saved_cop;
                g_stateful_frame = saved_sf;
                jit_ssub_record_outcome(aTHX_ active_reg,
                                        (sret.did_deopt || rc == 0) ? TRUE : FALSE);
                jit_region_release_fast(aTHX_ active_reg, TRUE);
                SvREFCNT_dec_NN((SV *)active_cv);
                if (rc > 0) {
                    if (site->want_val == 1 && out_sv) {
                        *out_sv = (rc == 1 && sret.sv) ? sret.sv : &PL_sv_undef;
                    }
                    return 0;
                }
                if (rc < 0) {
                    return (I32)(-rc);
                }
            }
            else if (slot->kind == JIT_SLOT_LOOP_WRAPPER && !slot->is_cloned
                     && site->want_val == 0) {
                CV *cv = active_cv;
                JitRegion *lreg = slot->region;
                if (cv && CvDEPTH(cv) == 0 && CvPADLIST(cv)
                    && PadlistMAX(CvPADLIST(cv)) >= 1
                    && lreg->code_fn && lreg->exit_op) {
                    return jit_slot_call_loop_wrapper(aTHX_ slot, lreg, cv);
                }
            }
        }
    }
    return jit_perl_call(aTHX_ site, NULL, out_sv, NULL);
}

static I32
jit_call_slot_narg_tail_fallback(pTHX_ const JitPerlCallRuntime *site,
                                 JitStatefulRet *ret)
{
    dJMPENV;
    int jr = 0;
    SV * volatile ret_copy = NULL;
    volatile bool ret_pinned = FALSE;
    volatile I32 tail_rc = 2;
    volatile U8 want = ret ? ret->want : 1;
    AV * volatile push_av = (ret && ret->want == 2) ? ret->push_av : NULL;
    COP * volatile saved_cop = PL_curcop;
    JitStatefulFrame * volatile saved_sf = g_stateful_frame;
    volatile U8 prev_catch = g_loop_catch_throw;
    U8 i;
    U8 argc = (ret && ret->argc <= JIT_STATEFUL_MAX_ARGS) ? ret->argc : 0;

    g_stateful_frame   = NULL;
    g_loop_catch_throw = 0;
    if (site->call_cop) {
        PL_curcop = site->call_cop;
    }
    ENTER;
    SAVETMPS;
    if (push_av) {
        SV *pav = (SV *)push_av;
        SvREFCNT_inc_simple_void_NN(pav);
        SAVEFREESV(pav);
    }
    PUSHMARK(PL_stack_sp);
    if (argc > 0) {
        rpp_extend((SSize_t)argc);
        for (i = 0; i < argc; i++) {
            U8 at = ret->arg_types[i];
            if (at == 4) {
                rpp_push_1(ret->args[i].sv ? ret->args[i].sv : &PL_sv_undef);
            }
            else if (at == 1) {
                rpp_push_1(sv_2mortal(newSViv(ret->args[i].iv)));
            }
            else if (at == 2) {
                rpp_push_1(sv_2mortal(newSVnv(ret->args[i].nv)));
            }
            else if (at == 3) {
                rpp_push_1(ret->args[i].iv ? &PL_sv_yes : &PL_sv_no);
            }
            else {
                rpp_push_1(&PL_sv_undef);
            }
        }
    }
    {
        PAD * volatile caller_comppad = PL_comppad;
        SV ** volatile caller_curpad  = PL_curpad;
        PAD *real_comppad = jit_real_cx_comppad(aTHX);
        if (real_comppad && real_comppad != caller_comppad) {
            PL_comppad = real_comppad;
            PL_curpad  = PadARRAY(real_comppad);
        }
        JMPENV_PUSH(jr);
        if (jr == 0) {
            U8 w = want;
            I32 flags = ((w == 2) ? G_ARRAY : ((w == 1) ? G_SCALAR : (G_VOID | G_DISCARD)))
                        | (site->is_method ? G_METHOD : 0);
            I32 cnt;
            CATCH_SET(TRUE);
            cnt = call_sv(site->dispatch_sv, flags);
            if (w == 0) {
                tail_rc = 2;
            }
            else if (w == 1) {
                if (cnt > 0) {
                    SV *r = *PL_stack_sp;
                    SV *rc = newSVsv(r ? r : &PL_sv_undef);
                    SAVEFREESV(rc);
                    ret_copy = rc;
                    rpp_popfree_to(PL_stack_sp - cnt);
                }
                else {
                    SV *rc = newSV(0);
                    SAVEFREESV(rc);
                    ret_copy = rc;
                }
                SvREFCNT_inc_simple_void_NN(ret_copy);
                ret_pinned = TRUE;
                tail_rc = 1;
            }
            else {
                if (cnt <= 0) {
                    tail_rc = 2;
                }
                else if (cnt == 1) {
                    SV *r = *PL_stack_sp;
                    SV *rc = newSVsv(r ? r : &PL_sv_undef);
                    SAVEFREESV(rc);
                    ret_copy = rc;
                    rpp_popfree_to(PL_stack_sp - cnt);
                    SvREFCNT_inc_simple_void_NN(ret_copy);
                    ret_pinned = TRUE;
                    tail_rc = 1;
                }
                else {
                    jit_push_stack_items_to_av_unsafe(aTHX_ push_av, cnt);
                    tail_rc = 3;
                }
            }
            FREETMPS;
            LEAVE;
        }
        JMPENV_POP;
        if (jr == 0) {
            PL_comppad = caller_comppad;
            PL_curpad  = caller_curpad;
        }
    }
    if (jr != 0) {
        if (ret_pinned && ret_copy) {
            SvREFCNT_dec(ret_copy);
        }
        g_stateful_frame   = saved_sf;
        g_loop_catch_throw = prev_catch;
        return (I32)(-jr);
    }
    PL_curcop          = saved_cop;
    g_stateful_frame   = saved_sf;
    g_loop_catch_throw = prev_catch;
    if (ret) {
        ret->sv = (tail_rc == 1 && ret_copy) ? sv_2mortal(ret_copy) : &PL_sv_undef;
    }
    else if (ret_copy) {
        SvREFCNT_dec(ret_copy);
    }
    return tail_rc;
}

I32
jit_call_slot_0arg_tail(pTHX_ JitPerlCallRuntime *site, JitStatefulRet *ret)
{
    if (ret) {
        ret->argc = 0;
    }
    return jit_call_slot_narg_tail(aTHX_ site, ret);
}

I32
jit_call_slot_narg_tail(pTHX_ JitPerlCallRuntime *site, JitStatefulRet *ret)
{
    if (jit_slot_can_dispatch(aTHX) && ret && ret->argc <= JIT_STATEFUL_MAX_ARGS) {
        JitSubSlot *slot = NULL;
        CV *active_cv = NULL;
        if (site->is_method) {
            if (ret->argc >= 1 && ret->arg_types[0] == 4) {
                slot = jit_slot_resolve_method_pic(aTHX_ site, ret->args[0].sv, &active_cv);
            }
        }
        else if (site->sub_slot && jit_slot_resolve_direct(aTHX_ site, site->sub_slot, &active_cv)) {
            slot = site->sub_slot;
        }
        if (slot && active_cv) {
            jit_slot_try_compile(aTHX_ slot, active_cv);
            if (slot->in_table && !slot->in_call && slot->region
                && slot->region->sub_alive
                && slot->region->deopt_count < JIT_MAX_ENTRY_DEOPTS
                && slot->kind == JIT_SLOT_STATELESS_SUB && slot->stateful_fn) {
                I32 rc = slot->stateful_fn(aTHX_ ret);
                if (rc != 0) {
                    return rc;
                }
            }
            else if (slot->in_table && !slot->in_call && slot->region
                && slot->region->sub_alive
                && slot->region->deopt_count < JIT_MAX_ENTRY_DEOPTS
                && slot->kind == JIT_SLOT_STATEFUL_SUB && slot->stateful_fn
                && !jit_cv_has_active_sub_cx(aTHX_ active_cv)) {
                JitStatefulFrame *saved_sf = g_stateful_frame;
                COP *saved_cop = PL_curcop;
                JitRegion *active_reg = slot->region;
                I32 rc;
                ret->callee_cv = active_cv;
                ret->did_deopt = 0;
                SvREFCNT_inc_simple_void_NN((SV *)active_cv);
                active_reg->refcnt++;
                g_stateful_frame = NULL;
                if (site->call_cop) {
                    PL_curcop = site->call_cop;
                }
                rc = slot->stateful_fn(aTHX_ ret);
                PL_curcop        = saved_cop;
                g_stateful_frame = saved_sf;
                jit_ssub_record_outcome(aTHX_ active_reg,
                                        (ret->did_deopt || rc == 0) ? TRUE : FALSE);
                jit_region_release_fast(aTHX_ active_reg, TRUE);
                SvREFCNT_dec_NN((SV *)active_cv);
                if (rc != 0) {
                    return rc;
                }
            }
        }
    }

    return jit_call_slot_narg_tail_fallback(aTHX_ site, ret);
}

I32
jit_call_slot_narg(pTHX_ JitPerlCallRuntime *site,
                   const JitStatefulRet *call_args, SV **out_sv)
{
    JitStatefulRet sret;
    I32 rc;
    if (call_args) {
        sret = *call_args;
    }
    else {
        memset(&sret, 0, sizeof(sret));
    }
    sret.sv      = NULL;
    sret.push_av = NULL;
    sret.want    = site->want_val;
    rc = jit_call_slot_narg_tail(aTHX_ site, &sret);
    if (rc > 0) {
        if (site->want_val == 1 && out_sv) {
            *out_sv = (rc == 1 && sret.sv) ? sret.sv : &PL_sv_undef;
        }
        return 0;
    }
    if (rc < 0) {
        return (I32)(-rc);
    }
    return 0;
}

I32
jit_perl_call(pTHX_ JitPerlCallRuntime *site,
              const JitValue *args, SV **out_sv, SV **out_mut_iter)
{
    dJMPENV;
    int jmp_ret = 0;
    SV * volatile ret_copy = NULL;
    volatile bool ret_pinned = FALSE;
    SV * volatile iter_mut_sv = NULL;
    COP * volatile saved_cop = PL_curcop;
    JitStatefulFrame * volatile saved_sf = g_stateful_frame;
    SV *iter_svs[JIT_PERL_CALL_MAX_ARGS];
    U8 i;

    g_stateful_frame = NULL;

    /* Fast path: 0..4 arg direct or 2-entry PIC method dispatch via JitSubSlot */
    if (jit_slot_can_dispatch(aTHX) && site->argc <= JIT_STATEFUL_MAX_ARGS) {
        JitSubSlot *slot = NULL;
        CV *active_cv = NULL;
        SV *inv_sv = NULL;
        if (site->is_method) {
            if (site->argc >= 1) {
                if (site->arg_padix[0] != 0) {
                    inv_sv = PL_curpad[site->arg_padix[0]];
                }
                else if (args && site->arg_types[0] == 4) {
                    inv_sv = args[0].sv;
                }
                slot = jit_slot_resolve_method_pic(aTHX_ site, inv_sv, &active_cv);
            }
        }
        else if (site->sub_slot && jit_slot_resolve_direct(aTHX_ site, site->sub_slot, &active_cv)) {
            slot = site->sub_slot;
        }

        if (slot && active_cv) {
            jit_slot_try_compile(aTHX_ slot, active_cv);
            if (slot->in_table && !slot->in_call && slot->region
                && slot->region->sub_alive
                && slot->region->deopt_count < JIT_MAX_ENTRY_DEOPTS) {
                if (slot->kind == JIT_SLOT_LOOP_WRAPPER && !slot->is_cloned
                    && site->argc == 0 && !site->is_method && site->want_val == 0) {
                    CV *cv = active_cv;
                    JitRegion *lreg = slot->region;
                    if (cv && CvDEPTH(cv) == 0 && CvPADLIST(cv)
                        && PadlistMAX(CvPADLIST(cv)) >= 1
                        && lreg->code_fn && lreg->exit_op) {
                        I32 ljr = jit_slot_call_loop_wrapper(aTHX_ slot, lreg, cv);
                        g_stateful_frame = saved_sf;
                        if (ljr == 0) {
                            PL_curcop = saved_cop;
                        }
                        return ljr;
                    }
                }
                else if (slot->kind == JIT_SLOT_STATELESS_SUB && slot->stateful_fn
                         && site->want_val != 2
                         && (site->iter_arg_mask == 0
                             || !(slot->region->sub_flags & JIT_SUB_HAS_MEM_WRITE))) {
                    JitStatefulRet sret;
                    I32 rc;
                    sret.sv        = NULL;
                    sret.push_av   = NULL;
                    sret.callee_cv = active_cv;
                    sret.want      = site->want_val;
                    sret.argc      = site->argc;
                    sret.did_deopt = 0;
                    for (i = 0; i < site->argc; i++) {
                        if (site->arg_padix[i] != 0) {
                            SV *psv = PL_curpad[site->arg_padix[i]];
                            sret.arg_types[i] = 4; /* JT_SV */
                            sret.args[i].sv   = psv ? psv : &PL_sv_undef;
                        }
                        else {
                            sret.arg_types[i] = site->arg_types[i];
                            sret.args[i]      = args[i];
                        }
                    }
                    rc = slot->stateful_fn(aTHX_ &sret);
                    if (rc > 0) {
                        g_stateful_frame = saved_sf;
                        if (site->want_val == 1 && out_sv) {
                            *out_sv = (rc == 1 && sret.sv) ? sret.sv : &PL_sv_undef;
                        }
                        return 0;
                    }
                }
                else if (slot->kind == JIT_SLOT_STATEFUL_SUB && slot->stateful_fn
                         && (site->iter_arg_mask == 0 || slot->region->ssub_no_arg_alias)
                         && !jit_cv_has_active_sub_cx(aTHX_ active_cv)) {
                    JitRegion *active_reg = slot->region;
                    JitStatefulRet sret;
                    I32 rc;
                    sret.sv        = NULL;
                    sret.push_av   = (site->want_val == 2) ? (AV *)out_sv : NULL;
                    sret.callee_cv = active_cv;
                    sret.want      = site->want_val;
                    sret.argc      = site->argc;
                    sret.did_deopt = 0;
                    for (i = 0; i < site->argc; i++) {
                        if (site->arg_padix[i] != 0) {
                            SV *psv = PL_curpad[site->arg_padix[i]];
                            sret.arg_types[i] = 4; /* JT_SV */
                            sret.args[i].sv   = psv ? psv : &PL_sv_undef;
                        }
                        else {
                            sret.arg_types[i] = site->arg_types[i];
                            sret.args[i]      = args[i];
                        }
                    }
                    SvREFCNT_inc_simple_void_NN((SV *)active_cv);
                    active_reg->refcnt++;
                    if (site->call_cop) {
                        PL_curcop = site->call_cop;
                    }
                    rc = slot->stateful_fn(aTHX_ &sret);
                    PL_curcop = saved_cop;
                    jit_ssub_record_outcome(aTHX_ active_reg,
                                            (sret.did_deopt || rc == 0) ? TRUE : FALSE);
                    jit_region_release_fast(aTHX_ active_reg, TRUE);
                    SvREFCNT_dec_NN((SV *)active_cv);
                    if (rc > 0) {
                        if (site->want_val == 1 && out_sv) {
                            *out_sv = (rc == 1 && sret.sv) ? sret.sv : &PL_sv_undef;
                        }
                        else if (site->want_val == 2 && out_sv) {
                            I32 pjr = 0;
                            if (rc == 1) {
                                pjr = jit_push_1sv_to_av(aTHX_ (AV *)out_sv, sret.sv);
                            }
                            else if (rc == 2) {
                                pjr = jit_push_0_to_tied_av(aTHX_ (AV *)out_sv);
                            }
                            if (pjr != 0) {
                                g_stateful_frame = saved_sf;
                                return pjr;
                            }
                        }
                        g_stateful_frame = saved_sf;
                        return 0;
                    }
                    if (rc < 0) {
                        g_stateful_frame = saved_sf;
                        return (I32)(-rc);
                    }
                }
            }
        }
    }

    if (site->call_cop) {
        PL_curcop = site->call_cop;
    }
    {
        volatile U8 prev_catch = g_loop_catch_throw;
        g_loop_catch_throw = 0;
        ENTER;
        SAVETMPS;
        if (site->want_val == 2 && out_sv) {
            SvREFCNT_inc_simple_void_NN((SV *)out_sv);
            SAVEFREESV((SV *)out_sv);
        }

        PUSHMARK(PL_stack_sp);
        rpp_extend((SSize_t)site->argc);
        for (i = 0; i < site->argc; i++) {
            iter_svs[i] = NULL;
            if (site->arg_padix[i] != 0) {
                SV *psv = PL_curpad[site->arg_padix[i]];
                rpp_push_1(psv ? psv : &PL_sv_undef);
            }
            else {
                U8 at = site->arg_types[i];
                if (at == 4) { /* JT_SV */
                    rpp_push_1(args[i].sv ? args[i].sv : &PL_sv_undef);
                }
                else if (at == 1) { /* JT_I64 */
                    SV *msv = sv_2mortal(newSViv(args[i].iv));
                    if (site->iter_arg_mask & (U16)(1U << i)) {
                        SvTEMP_off(msv);
                        iter_svs[i] = msv;
                    }
                    rpp_push_1(msv);
                }
                else if (at == 2) { /* JT_F64 */
                    rpp_push_1(sv_2mortal(newSVnv(args[i].nv)));
                }
                else if (at == 3) { /* JT_BOOL */
                    rpp_push_1(args[i].iv ? &PL_sv_yes : &PL_sv_no);
                }
                else {
                    rpp_push_1(&PL_sv_undef);
                }
            }
        }

        {
            PAD * volatile caller_comppad = PL_comppad;
            SV ** volatile caller_curpad  = PL_curpad;
            PAD *real_comppad = jit_real_cx_comppad(aTHX);
            if (real_comppad && real_comppad != caller_comppad) {
                PL_comppad = real_comppad;
                PL_curpad  = PadARRAY(real_comppad);
            }
            JMPENV_PUSH(jmp_ret);
            if (jmp_ret == 0) {
                I32 flags = ((site->want_val == 2) ? G_ARRAY
                             : ((site->want_val == 1) ? G_SCALAR : (G_VOID | G_DISCARD)))
                            | (site->is_method ? G_METHOD : 0);
                I32 cnt;
                CATCH_SET(TRUE);
                cnt = call_sv(site->dispatch_sv, flags);
                if (site->want_val == 1) {
                    if (cnt > 0) {
                        SV *r = *PL_stack_sp;
                        SV *rc = newSVsv(r ? r : &PL_sv_undef);
                        SAVEFREESV(rc);
                        ret_copy = rc;
                        rpp_popfree_to(PL_stack_sp - cnt);
                    }
                    else {
                        SV *rc = newSV(0);
                        SAVEFREESV(rc);
                        ret_copy = rc;
                    }
                }
                else if (site->want_val == 2) {
                    jit_push_stack_items_to_av_unsafe(aTHX_ (AV *)out_sv, cnt);
                }
                if (site->iter_arg_mask != 0) {
                    for (i = 0; i < site->argc; i++) {
                        SV *isv = iter_svs[i];
                        if (isv) {
                            if (SvREFCNT(isv) > 1
                                || (SvFLAGS(isv) & JIT_SV_WRITE_FLAGS_MASK) != JIT_SV_WRITE_IV_FLAGS
                                || SvIVX(isv) != args[i].iv) {
                                iter_mut_sv = SvREFCNT_inc_simple_NN(isv);
                                break;
                            }
                        }
                    }
                }
                if (site->want_val == 1 && ret_copy) {
                    SvREFCNT_inc_simple_void_NN(ret_copy);
                    ret_pinned = TRUE;
                }
                FREETMPS;
                LEAVE;
            }
            JMPENV_POP;
            if (jmp_ret == 0) {
                PL_comppad = caller_comppad;
                PL_curpad  = caller_curpad;
            }
        }
        g_loop_catch_throw = prev_catch;
    }

    if (jmp_ret != 0) {
        if (ret_pinned && ret_copy) {
            SvREFCNT_dec(ret_copy);
        }
        if (iter_mut_sv) {
            SvREFCNT_dec(iter_mut_sv);
        }
        g_stateful_frame = saved_sf;
        /* Perl's die_unwind/dounwind already unwound savestack (including our
         * ENTER/SAVETMPS and SAVEFREESV(ret_copy)), tmps, stack, markstack,
         * curcop, and curpm to the enclosing JMPENV. */
        return (I32)jmp_ret;
    }

    PL_curcop = saved_cop;
    g_stateful_frame = saved_sf;

    if (site->want_val == 1 && out_sv) {
        *out_sv = sv_2mortal(ret_copy);
    }
    if (iter_mut_sv) {
        jit_pin_loop_elem(aTHX_ iter_mut_sv);
        SvREFCNT_dec(iter_mut_sv);
        if (out_mut_iter) {
            *out_mut_iter = iter_mut_sv;
        }
        return -1;
    }
    return 0;
}

void
jit_rethrow_jmpenv(pTHX_ I32 jmp_ret)
{
    JMPENV_JUMP((int)jmp_ret);
}
