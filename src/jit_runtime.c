#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_runtime.h"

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

static JitEntry **g_buckets       = NULL;
static size_t     g_num_buckets   = 0;
static size_t     g_num_entries   = 0;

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
                SvREFCNT_dec((SV *)reg->call_guards[i].cv);
            }
        }
    }
    if (release_svs && !PL_dirty && reg->cclass_specs) {
        U16 i;
        for (i = 0; i < reg->num_cclass_specs; i++) {
            if (reg->cclass_specs[i].expected_rx) {
                ReREFCNT_dec(reg->cclass_specs[i].expected_rx);
            }
            if (reg->cclass_specs[i].priv_rx) {
                ReREFCNT_dec(reg->cclass_specs[i].priv_rx);
            }
        }
    }
    if (release_svs && !PL_dirty && reg->pinned_svs) {
        U16 i;
        for (i = 0; i < reg->num_pinned_svs; i++) {
            if (reg->pinned_svs[i]) {
                SvREFCNT_dec(reg->pinned_svs[i]);
            }
        }
    }
    free(reg->snapshots);
    free(reg->slots_buf);
    free(reg->call_guards);
    free(reg->cclass_specs);
    free(reg->trans_specs);
    free(reg->subst_specs);
    free(reg->perl_call_sites);
    free(reg->pinned_svs);
    free(reg);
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
        || CvCLONE(cv) || CvLVALUE(cv) || CvCONST(cv) || !CvSTART(cv)) {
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
        && e->region->sub_inner_fn != NULL
        && e->region->sub_alive
        && e->region->deopt_count < JIT_MAX_ENTRY_DEOPTS) {
        if (e->region->sub_gen == PL_sub_generation) {
            res = e->region;
        }
        else if (!e->region->sub_self_gv
                 || (isGV(e->region->sub_self_gv) && GvGP(e->region->sub_self_gv)
                     && GvCV(e->region->sub_self_gv) == cv)) {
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
    JIT_UNLOCK();

    if (victim) {
        if (!jit_atomic_load_u32(&g_disabled_threads)) {
            jit_region_free(aTHX_ victim->region, TRUE);
            free(victim);
        }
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
    JIT_UNLOCK();
}

#define JIT_OPSET_INLINE_CAP 256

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
            if (cur->op_type == OP_ENTERITER || cur->op_type == OP_ENTERLOOP) {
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
                         && cur->op_next && cur->op_next->op_type == OP_LEAVESUB) {
                    jit_table_register_candidate(aTHX_ cur);
                }
                else if (cur->op_type == OP_AELEMFAST
                         && PL_curpad && cGVOPx_gv(cur) == PL_defgv
                         && cur->op_next
                         && (cur->op_next->op_type == OP_LEAVESUB
                             || cur->op_next->op_type == OP_TRANSR
                             || cur->op_next->op_type == OP_UC
                             || cur->op_next->op_type == OP_LC
                             || cur->op_next->op_type == OP_CONST)) {
                    jit_table_register_candidate(aTHX_ cur);
                }
                else if (cur->op_type == OP_GV
                         && cur->op_next && cur->op_next->op_type == OP_RV2AV
                         && PL_curpad && cGVOPx_gv(cur) == PL_defgv) {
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
        && (o->op_type == OP_ENTERITER || o->op_type == OP_ENTERLOOP
            || o->op_type == OP_MULTIPARAM || o->op_type == OP_PADRANGE
            || o->op_type == OP_SHIFT || o->op_type == OP_MULTIDEREF
            || o->op_type == OP_GV || o->op_type == OP_AELEMFAST
            || o->op_type == OP_NULL)) {
        jit_table_evict_op(aTHX_ o);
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
    fprintf(fp, "    \"mid_deopts\": %lu\n", (unsigned long)g_mid_deopts);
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
        jit_codegen_atexit();
        JIT_LOCK();
        g_num_rejects = 0;
        if (g_buckets) {
            for (i = 0; i < g_num_buckets; i++) {
                JitEntry *e = g_buckets[i];
                while (e) {
                    JitEntry *next = e->next;
                    jit_region_free(aTHX_ e->region, FALSE);
                    free(e);
                    e = next;
                }
            }
            free(g_buckets);
            g_buckets = NULL;
            g_num_buckets = 0;
            g_num_entries = 0;
        }
        JIT_UNLOCK();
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
        JIT_LOCK();
        if (reg && reg->code_fn && !jit_atomic_load_u32(&g_disabled_threads)) {
            entry->region = reg;
            entry->state  = JIT_STATE_COMPILED;
            op->op_ppaddr = reg->code_fn;
            g_regions_compiled++;
            compiled = reg->code_fn;
        }
        else {
            if (reg) {
                jit_region_free(aTHX_ reg, TRUE);
            }
            entry->state  = JIT_STATE_REJECTED;
            op->op_ppaddr = orig;
            g_regions_rejected++;
        }
        JIT_UNLOCK();
        if (compiled) {
            return compiled(aTHX);
        }
    }

    return orig(aTHX);
}

OP *
jit_entry_bailout(pTHX_ JitRegion *reg)
{
    JitPpFn orig = reg->orig_ppaddr;
    g_entry_bailouts++;
    if (!jit_atomic_load_u32(&g_disabled_threads)) {
        if (++reg->deopt_count >= JIT_MAX_ENTRY_DEOPTS) {
            reg->sub_alive = 0;
            reg->entry_op->op_ppaddr = orig;
            g_regions_disabled++;
        }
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

bool
jit_hv_fetch_rval_fallback(pTHX_ HV *hv, SV *keysv, U32 hash, SV **out_sv)
{
    HE *he;
    if (!hv || !keysv || !out_sv || SvGMAGICAL(keysv) || !SvOK(keysv) || SvROK(keysv)) {
        return FALSE;
    }
    he = hv_fetch_ent(hv, keysv, 0, hash);
    *out_sv = (he && HeVAL(he)) ? HeVAL(he) : &PL_sv_undef;
    return TRUE;
}

bool
jit_sv_store_iv_safe(pTHX_ SV *sv, IV val)
{
    if (!sv || sv == &PL_sv_undef || SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT)
        || SvMAGICAL(sv) || SvROK(sv) || SvTYPE(sv) > SVt_PVMG) {
        return FALSE;
    }
    sv_setiv(sv, val);
    return TRUE;
}

bool
jit_sv_store_nv_safe(pTHX_ SV *sv, NV val)
{
    if (!sv || sv == &PL_sv_undef || SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT)
        || SvMAGICAL(sv) || SvROK(sv) || SvTYPE(sv) > SVt_PVMG) {
        return FALSE;
    }
    sv_setnv(sv, val);
    return TRUE;
}

bool
jit_av_store_iv(pTHX_ AV *av, IV idx, IV val, AV *iter_av)
{
    if (!av || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT
        || idx < 0 || idx > (IV)0x0FFFFFFF) {
        return FALSE;
    }
    if (av == iter_av && idx > AvFILLp(av)) {
        return FALSE;
    }
    if (idx <= AvFILLp(av) && AvARRAY(av) && AvARRAY(av)[idx]
        && AvARRAY(av)[idx] != &PL_sv_undef) {
        return jit_sv_store_iv_safe(aTHX_ AvARRAY(av)[idx], val);
    }
    {
        SV *nsv = newSViv(val);
        if (!av_store(av, idx, nsv)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_av_store_nv(pTHX_ AV *av, IV idx, NV val, AV *iter_av)
{
    if (!av || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT
        || idx < 0 || idx > (IV)0x0FFFFFFF) {
        return FALSE;
    }
    if (av == iter_av && idx > AvFILLp(av)) {
        return FALSE;
    }
    if (idx <= AvFILLp(av) && AvARRAY(av) && AvARRAY(av)[idx]
        && AvARRAY(av)[idx] != &PL_sv_undef) {
        return jit_sv_store_nv_safe(aTHX_ AvARRAY(av)[idx], val);
    }
    {
        SV *nsv = newSVnv(val);
        if (!av_store(av, idx, nsv)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_av_store_sv(pTHX_ AV *av, IV idx, SV *val, AV *iter_av)
{
    if (!av || !val || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT
        || idx < 0 || idx > (IV)0x0FFFFFFF || SvGMAGICAL(val)) {
        return FALSE;
    }
    if (av == iter_av && idx > AvFILLp(av)) {
        return FALSE;
    }
    if (idx <= AvFILLp(av) && AvARRAY(av) && AvARRAY(av)[idx]
        && AvARRAY(av)[idx] != &PL_sv_undef) {
        return jit_sv_store_sv_safe(aTHX_ AvARRAY(av)[idx], val);
    }
    {
        SV *nsv = newSVsv(val);
        if (!av_store(av, idx, nsv)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_hv_store_iv(pTHX_ HV *hv, SV *keysv, U32 hash, IV val)
{
    HE *he;
    if (!hv || !keysv || (SvFLAGS(hv) & JIT_HV_PLAIN_MASK) != JIT_HV_PLAIN_EXPECT
        || !SvOK(keysv) || SvROK(keysv) || SvGMAGICAL(keysv)) {
        return FALSE;
    }
    he = hv_fetch_ent(hv, keysv, 0, hash);
    if (he && HeVAL(he) && HeVAL(he) != &PL_sv_undef) {
        return jit_sv_store_iv_safe(aTHX_ HeVAL(he), val);
    }
    {
        SV *nsv = newSViv(val);
        if (!hv_store_ent(hv, keysv, nsv, hash)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_hv_store_nv(pTHX_ HV *hv, SV *keysv, U32 hash, NV val)
{
    HE *he;
    if (!hv || !keysv || (SvFLAGS(hv) & JIT_HV_PLAIN_MASK) != JIT_HV_PLAIN_EXPECT
        || !SvOK(keysv) || SvROK(keysv) || SvGMAGICAL(keysv)) {
        return FALSE;
    }
    he = hv_fetch_ent(hv, keysv, 0, hash);
    if (he && HeVAL(he) && HeVAL(he) != &PL_sv_undef) {
        return jit_sv_store_nv_safe(aTHX_ HeVAL(he), val);
    }
    {
        SV *nsv = newSVnv(val);
        if (!hv_store_ent(hv, keysv, nsv, hash)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_hv_store_sv(pTHX_ HV *hv, SV *keysv, U32 hash, SV *val)
{
    HE *he;
    if (!hv || !keysv || !val || (SvFLAGS(hv) & JIT_HV_PLAIN_MASK) != JIT_HV_PLAIN_EXPECT
        || !SvOK(keysv) || SvROK(keysv) || SvGMAGICAL(keysv) || SvGMAGICAL(val)) {
        return FALSE;
    }
    he = hv_fetch_ent(hv, keysv, 0, hash);
    if (he && HeVAL(he) && HeVAL(he) != &PL_sv_undef) {
        if (SvREFCNT(HeVAL(he)) > 1) {
            return FALSE;
        }
        return jit_sv_store_sv_safe(aTHX_ HeVAL(he), val);
    }
    {
        SV *nsv = newSVsv(val);
        if (!hv_store_ent(hv, keysv, nsv, hash)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_hv_delete_safe(pTHX_ HV *hv, SV *keysv, U32 hash, bool want_val, SV **out_sv)
{
    HE *he;
    SV *ret;
    if (!hv || !keysv || (SvFLAGS(hv) & JIT_HV_PLAIN_MASK) != JIT_HV_PLAIN_EXPECT
        || !SvOK(keysv) || SvROK(keysv) || SvGMAGICAL(keysv)
        || (want_val && !out_sv)) {
        return FALSE;
    }
    he = hv_fetch_ent(hv, keysv, 0, hash);
    if (!he) {
        if (want_val) {
            *out_sv = &PL_sv_undef;
        }
        return TRUE;
    }
    {
        SV *v = HeVAL(he);
        if (v && v != &PL_sv_undef) {
            if (SvROK(v) || SvOBJECT(v) || SvMAGICAL(v) || SvREADONLY(v)
                || (SvFLAGS(v) & SVf_PROTECT) || SvTYPE(v) > SVt_PVMG) {
                return FALSE;
            }
        }
    }
    ret = hv_delete_ent(hv, keysv, want_val ? 0 : G_DISCARD, hash);
    if (want_val) {
        *out_sv = ret ? ret : &PL_sv_undef;
    }
    return TRUE;
}

bool
jit_check_list_no_alias(pTHX_ SV **list_base, IV list_cnt, SV *sv)
{
    IV i;
    PERL_UNUSED_CONTEXT;
    if (!sv || list_cnt < 0 || list_cnt > 256) {
        return FALSE;
    }
    for (i = 0; i < list_cnt; i++) {
        if (list_base[i] == sv) {
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_preheader_key_info(pTHX_ SV *keysv, JitDynKey *out)
{
    STRLEN len = 0;
    const char *pv;
    U32 hash;
    HEK *found_hek = NULL;

    if (!keysv || !out || !SvPOK(keysv) || SvGMAGICAL(keysv)
        || SvROK(keysv) || SvUTF8(keysv)) {
        return FALSE;
    }

    if (SvIsCOW_shared_hash(keysv)) {
        HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(keysv));
        out->shared_hek = hek;
        out->hash       = hek->hek_hash;
        out->pad_unused = 0;
        return TRUE;
    }

    pv = SvPV_nomg(keysv, len);
    PERL_HASH(hash, pv, len);

    if (PL_strtab && HvARRAY(PL_strtab)) {
        HE *he = HvARRAY(PL_strtab)[hash & HvMAX(PL_strtab)];
        for (; he != NULL; he = HeNEXT(he)) {
            HEK *hek = HeKEY_hek(he);
            if (hek && hek->hek_hash == hash && hek->hek_len == (I32)len
                && !HEK_UTF8(hek) && memcmp(HEK_KEY(hek), pv, len) == 0) {
                found_hek = hek;
                break;
            }
        }
    }

    out->shared_hek = found_hek;
    out->hash       = hash;
    out->pad_unused = 0;
    return TRUE;
}

void
jit_sv_setiv_safe(pTHX_ SV *sv, IV val)
{
    if (jit_sv_flags_writable_iv(SvFLAGS(sv))) {
        SvIV_set(sv, val);
    }
    else {
        sv_setiv(sv, val);
    }
}

void
jit_sv_setnv_safe(pTHX_ SV *sv, NV val)
{
    if (jit_sv_flags_writable_nv(SvFLAGS(sv))) {
        SvNV_set(sv, val);
    }
    else {
        sv_setnv(sv, val);
    }
}

OP *
jit_deopt_materialize(pTHX_ const DeoptSnapshot *snap, const JitValue *live_vals)
{
    U16 i;
    SSize_t n_stack = 0;
    PMOP *inner_curpm = NULL;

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
    if (snap->block_depth > 0) {
        U8 bd;
        for (bd = 0; bd < snap->block_depth; bd++) {
            PERL_CONTEXT *bcx = cx_pushblock(CXt_BLOCK, G_VOID, PL_stack_sp, PL_savestack_ix);
            if (snap->has_saved_curpm) {
                bcx->blk_oldpm = (PMOP *)live_vals[snap->saved_curpm_val_idx + 1 + bd].sv;
            }
        }
    }

    /* 2. Restore active loop-body COP */
    if (snap->resume_cop) {
        PL_curcop = snap->resume_cop;
    }

    /* 3. Materialize dirty pad lexicals & object fields */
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
    }
    else {
        g_mid_deopts++;
        if (snap->region && snap->deopt_reason == JIT_DEOPT_TYPE_GUARD
            && !jit_atomic_load_u32(&g_disabled_threads)) {
            if (++snap->region->mid_deopt_count >= JIT_MAX_MID_DEOPTS) {
                if (snap->region->entry_op->op_ppaddr != snap->region->orig_ppaddr) {
                    snap->region->entry_op->op_ppaddr = snap->region->orig_ppaddr;
                    g_regions_disabled++;
                }
            }
        }
    }

    /* 5. Dispatch pending safe signals (may longjmp via die!) */
    if (snap->check_signals) {
        PERL_ASYNC_CHECK();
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
        if (!isGV(cg->gv) || !GvGP(cg->gv)) {
            return FALSE;
        }
        if (GvGP(cg->gv)->gp_cv != cg->cv || CvROOT(cg->cv) != cg->cv_root) {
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

bool
jit_sv_length(pTHX_ SV *sv, IV *out_len)
{
    STRLEN len = 0;
    if (!sv || SvGMAGICAL(sv) || !SvOK(sv) || SvROK(sv)) {
        return FALSE;
    }
    if (SvPOK(sv)) {
        *out_len = SvUTF8(sv) ? (IV)sv_len_utf8_nomg(sv) : (IV)SvCUR(sv);
        return TRUE;
    }
    if (SvIOK(sv) || SvNOK(sv)) {
        (void)SvPV_nomg_const(sv, len);
        *out_len = (IV)len;
        return TRUE;
    }
    return FALSE;
}

bool
jit_sv_cmp_str(pTHX_ SV *a, SV *b, IV *out_cmp)
{
    if (!a || !b || SvGMAGICAL(a) || SvGMAGICAL(b) || SvROK(a) || SvROK(b)
        || !SvOK(a) || !SvOK(b)) {
        return FALSE;
    }
    if ((SvFLAGS(a) & (SVf_POK | SVf_UTF8)) == SVf_POK
        && (SvFLAGS(b) & (SVf_POK | SVf_UTF8)) == SVf_POK) {
        STRLEN la = SvCUR(a);
        STRLEN lb = SvCUR(b);
        STRLEN lmin = (la < lb) ? la : lb;
        int c = lmin ? memcmp(SvPVX_const(a), SvPVX_const(b), lmin) : 0;
        if (c == 0) {
            *out_cmp = (la < lb) ? -1 : ((la > lb) ? 1 : 0);
        }
        else {
            *out_cmp = (c < 0) ? -1 : 1;
        }
        return TRUE;
    }
    if (SvPOK(a) && SvUTF8(a) && !is_utf8_string((const U8 *)SvPVX_const(a), SvCUR(a))) {
        return FALSE;
    }
    if (SvPOK(b) && SvUTF8(b) && !is_utf8_string((const U8 *)SvPVX_const(b), SvCUR(b))) {
        return FALSE;
    }
    *out_cmp = (IV)sv_cmp_flags(a, b, 0);
    return TRUE;
}

bool
jit_sv_ord(pTHX_ SV *sv, IV *out_ord)
{
    STRLEN len = 0;
    const char *pv;
    if (!sv || SvGMAGICAL(sv) || !SvOK(sv) || SvROK(sv)) {
        return FALSE;
    }
    pv = SvPV_nomg_const(sv, len);
    if (len == 0) {
        *out_ord = 0;
        return TRUE;
    }
    if (SvUTF8(sv)) {
        if (!isUTF8_CHAR((const U8 *)pv, (const U8 *)pv + len)) {
            return FALSE;
        }
        *out_ord = (IV)utf8_to_uvchr_buf((const U8 *)pv, (const U8 *)pv + len, NULL);
    }
    else {
        *out_ord = (IV)(U8)pv[0];
    }
    return TRUE;
}

bool
jit_sv_index(pTHX_ SV *big, SV *little, IV offset, bool has_offset, IV *out_pos)
{
    const char *big_pv, *lit_pv, *found;
    STRLEN blen, llen;
    IV start;
    if (!big || !little || SvGMAGICAL(big) || SvGMAGICAL(little)
        || SvROK(big) || SvROK(little)
        || !SvPOK(big) || !SvPOK(little) || SvUTF8(big) || SvUTF8(little)) {
        return FALSE;
    }
    big_pv = SvPVX_const(big);
    blen   = SvCUR(big);
    lit_pv = SvPVX_const(little);
    llen   = SvCUR(little);

    start = has_offset ? offset : 0;
    if (start < 0) {
        start = 0;
    }
    if (llen == 0) {
        *out_pos = (start > (IV)blen) ? (IV)blen : start;
        return TRUE;
    }
    if (start > (IV)blen || (STRLEN)(blen - (STRLEN)start) < llen) {
        *out_pos = -1;
        return TRUE;
    }
    if (llen == 1) {
        found = (const char *)memchr(big_pv + start, (unsigned char)lit_pv[0],
                                     blen - (STRLEN)start);
    }
    else {
        found = ninstr(big_pv + start, big_pv + blen, lit_pv, lit_pv + llen);
    }
    *out_pos = found ? (IV)(found - big_pv) : -1;
    return TRUE;
}

bool
jit_sv_store_sv_safe(pTHX_ SV *dst, SV *src)
{
    if (!dst || !src || dst == &PL_sv_undef || SvREADONLY(dst)
        || (SvFLAGS(dst) & SVf_PROTECT) || SvMAGICAL(dst)
        || SvROK(dst) || SvTYPE(dst) > SVt_PVMG || SvGMAGICAL(src)) {
        return FALSE;
    }
    if (SvPADMY(dst) && !SvPADTMP(dst)) {
        SvPADSTALE_off(dst);
    }
    if (dst != src) {
        if ((SvFLAGS(dst) & (SVf_POK | SVf_UTF8 | SVf_IsCOW)) == SVf_POK
            && (SvFLAGS(src) & (SVf_POK | SVf_UTF8)) == SVf_POK
            && SvCUR(src) < SvLEN(dst)) {
            STRLEN slen = SvCUR(src);
            char *dpv = SvPVX(dst);
            if (slen == 1) {
                dpv[0] = SvPVX_const(src)[0];
                dpv[1] = '\0';
            }
            else if (slen > 0) {
                memcpy(dpv, SvPVX_const(src), slen);
                dpv[slen] = '\0';
            }
            else {
                dpv[0] = '\0';
            }
            SvCUR_set(dst, slen);
            SvPOK_only(dst);
            return TRUE;
        }
        sv_setsv_nomg(dst, src);
    }
    return TRUE;
}

bool
jit_sv_set_undef_safe(pTHX_ SV *dst)
{
    if (!dst || dst == &PL_sv_undef || SvREADONLY(dst)
        || (SvFLAGS(dst) & SVf_PROTECT) || SvMAGICAL(dst)
        || SvROK(dst) || SvTYPE(dst) > SVt_PVMG) {
        return FALSE;
    }
    if (SvPADMY(dst) && !SvPADTMP(dst)) {
        SvPADSTALE_off(dst);
    }
    sv_set_undef(dst);
    return TRUE;
}

void
jit_sv_clear_padlocal(pTHX_ SV *sv)
{
    if (!sv || SvREFCNT(sv) > 1) {
        return;
    }
    if (SvOK(sv) || SvROK(sv)) {
        sv_set_undef(sv);
    }
    SvPADSTALE_on(sv);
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
            if (sv && SvROK(sv) && SvREFCNT(sv) == 1) {
                SV *rv = SvRV(sv);
                if (rv && (SvOBJECT(rv) || SvTYPE(rv) > SVt_PVMG)) {
                    return;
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

static void
jit_cclass_set_bit(U64 *lo, U64 *hi, U8 c)
{
    if (c < 64) {
        *lo |= ((U64)1 << c);
    }
    else if (c < 128) {
        *hi |= ((U64)1 << (c - 64));
    }
}

static void
jit_cclass_set_range(U64 *lo, U64 *hi, U8 a, U8 b)
{
    U32 c;
    for (c = a; c <= b && c < 128; c++) {
        jit_cclass_set_bit(lo, hi, (U8)c);
    }
}

static int
jit_hex_val(U8 c)
{
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return (int)(c - 'a' + 10);
    if (c >= 'A' && c <= 'F') return (int)(c - 'A' + 10);
    return -1;
}

static bool
jit_cclass_parse_atom(const char **pp, const char *end, U8 *out_ch)
{
    const char *p = *pp;
    U8 c;
    if (p >= end) {
        return FALSE;
    }
    c = (U8)*p++;
    if (c == '\\') {
        U8 esc;
        if (p >= end) {
            return FALSE;
        }
        esc = (U8)*p++;
        switch (esc) {
        case 't': *out_ch = '\t'; *pp = p; return TRUE;
        case 'n': *out_ch = '\n'; *pp = p; return TRUE;
        case 'r': *out_ch = '\r'; *pp = p; return TRUE;
        case 'f': *out_ch = '\f'; *pp = p; return TRUE;
        case 'a': *out_ch = '\a'; *pp = p; return TRUE;
        case 'e': *out_ch = 0x1B; *pp = p; return TRUE;
        case '0':
            if (p < end && *p >= '0' && *p <= '7') {
                return FALSE;
            }
            *out_ch = 0;
            *pp = p;
            return TRUE;
        case 'x': {
            int h1, h2, val;
            if (p + 2 > end) {
                return FALSE;
            }
            h1 = jit_hex_val((U8)p[0]);
            h2 = jit_hex_val((U8)p[1]);
            if (h1 < 0 || h2 < 0) {
                return FALSE;
            }
            val = (h1 << 4) | h2;
            if (val > 0x7F) {
                return FALSE;
            }
            *out_ch = (U8)val;
            *pp = p + 2;
            return TRUE;
        }
        case '\\': case '-': case ']': case '[': case '^': case '/':
        case '.': case '+': case '*': case '?': case '(': case ')':
        case '{': case '}': case '|': case '$': case '"': case '\'':
            *out_ch = esc;
            *pp = p;
            return TRUE;
        default:
            /* Inside [...], backslash + any non-alphanumeric ASCII byte is literal */
            if (esc < 0x80
                && !(esc >= '0' && esc <= '9')
                && !(esc >= 'A' && esc <= 'Z')
                && !(esc >= 'a' && esc <= 'z')) {
                *out_ch = esc;
                *pp = p;
                return TRUE;
            }
            return FALSE;
        }
    }
    if (c >= 0x80 || c == '[' || c == ']') {
        return FALSE;
    }
    *out_ch = c;
    *pp = p;
    return TRUE;
}

static bool
jit_parse_cclass_expr(const char *p, const char *end,
                      U64 *out_lo, U64 *out_hi, U8 *out_flags)
{
    U64 lo = 0, hi = 0;
    U8 flags = 0;
    bool negated = FALSE;

    if (!p || p >= end) {
        return FALSE;
    }

    /* Single-shorthand character class: \d, \s, \w, \D, \S, \W */
    if (end - p == 2 && p[0] == '\\') {
        switch (p[1]) {
        case 'd':
            jit_cclass_set_range(&lo, &hi, '0', '9');
            break;
        case 's':
            jit_cclass_set_bit(&lo, &hi, ' ');
            jit_cclass_set_bit(&lo, &hi, '\t');
            jit_cclass_set_bit(&lo, &hi, '\n');
            jit_cclass_set_bit(&lo, &hi, '\r');
            jit_cclass_set_bit(&lo, &hi, '\f');
            jit_cclass_set_bit(&lo, &hi, '\v');
            flags |= JIT_CCLASS_DEOPT_HIGH;
            break;
        case 'w':
            jit_cclass_set_range(&lo, &hi, '0', '9');
            jit_cclass_set_range(&lo, &hi, 'A', 'Z');
            jit_cclass_set_range(&lo, &hi, 'a', 'z');
            jit_cclass_set_bit(&lo, &hi, '_');
            flags |= JIT_CCLASS_DEOPT_HIGH;
            break;
        case 'D':
            jit_cclass_set_range(&lo, &hi, '0', '9');
            lo = ~lo;
            hi = ~hi;
            flags |= JIT_CCLASS_NON_ASCII;
            break;
        case 'S':
            jit_cclass_set_bit(&lo, &hi, ' ');
            jit_cclass_set_bit(&lo, &hi, '\t');
            jit_cclass_set_bit(&lo, &hi, '\n');
            jit_cclass_set_bit(&lo, &hi, '\r');
            jit_cclass_set_bit(&lo, &hi, '\f');
            jit_cclass_set_bit(&lo, &hi, '\v');
            lo = ~lo;
            hi = ~hi;
            flags |= JIT_CCLASS_DEOPT_HIGH;
            break;
        case 'W':
            jit_cclass_set_range(&lo, &hi, '0', '9');
            jit_cclass_set_range(&lo, &hi, 'A', 'Z');
            jit_cclass_set_range(&lo, &hi, 'a', 'z');
            jit_cclass_set_bit(&lo, &hi, '_');
            lo = ~lo;
            hi = ~hi;
            flags |= JIT_CCLASS_DEOPT_HIGH;
            break;
        default:
            return FALSE;
        }
        *out_lo = lo;
        *out_hi = hi;
        *out_flags = flags;
        return TRUE;
    }

    /* Bracketed character class: [...] */
    if (end - p < 3 || p[0] != '[' || end[-1] != ']') {
        return FALSE;
    }
    p++;
    end--;
    if (p < end && *p == '^') {
        negated = TRUE;
        p++;
        if (p >= end) {
            return FALSE;
        }
    }

    while (p < end) {
        /* POSIX class [:...:] */
        if (end - p >= 4 && p[0] == '[' && p[1] == ':') {
            const char *q = p + 2;
            STRLEN plen;
            while (q + 1 < end && !(q[0] == ':' && q[1] == ']')) {
                q++;
            }
            if (q + 1 >= end || q[0] != ':' || q[1] != ']') {
                return FALSE;
            }
            plen = (STRLEN)(q - (p + 2));
            if (plen == 6 && memcmp(p + 2, "^ascii", 6) == 0) {
                if (negated) {
                    return FALSE;
                }
                flags |= JIT_CCLASS_NON_ASCII;
            }
            else if (plen == 5 && memcmp(p + 2, "ascii", 5) == 0) {
                lo = ~(U64)0;
                hi = ~(U64)0;
            }
            else if (plen == 5 && memcmp(p + 2, "digit", 5) == 0) {
                jit_cclass_set_range(&lo, &hi, '0', '9');
            }
            else if (plen == 6 && memcmp(p + 2, "xdigit", 6) == 0) {
                jit_cclass_set_range(&lo, &hi, '0', '9');
                jit_cclass_set_range(&lo, &hi, 'A', 'F');
                jit_cclass_set_range(&lo, &hi, 'a', 'f');
            }
            else if (plen == 5 && memcmp(p + 2, "cntrl", 5) == 0) {
                jit_cclass_set_range(&lo, &hi, 0x00, 0x1F);
                jit_cclass_set_bit(&lo, &hi, 0x7F);
                flags |= JIT_CCLASS_DEOPT_HIGH;
            }
            else if (plen == 5 && memcmp(p + 2, "space", 5) == 0) {
                jit_cclass_set_bit(&lo, &hi, ' ');
                jit_cclass_set_bit(&lo, &hi, '\t');
                jit_cclass_set_bit(&lo, &hi, '\n');
                jit_cclass_set_bit(&lo, &hi, '\r');
                jit_cclass_set_bit(&lo, &hi, '\f');
                jit_cclass_set_bit(&lo, &hi, '\v');
                flags |= JIT_CCLASS_DEOPT_HIGH;
            }
            else {
                return FALSE;
            }
            p = q + 2;
            continue;
        }
        /* Escaped class shorthand inside [...] */
        if (end - p >= 2 && p[0] == '\\'
            && (p[1] == 'd' || p[1] == 's' || p[1] == 'w')) {
            if (p[1] == 'd') {
                jit_cclass_set_range(&lo, &hi, '0', '9');
            }
            else if (p[1] == 's') {
                jit_cclass_set_bit(&lo, &hi, ' ');
                jit_cclass_set_bit(&lo, &hi, '\t');
                jit_cclass_set_bit(&lo, &hi, '\n');
                jit_cclass_set_bit(&lo, &hi, '\r');
                jit_cclass_set_bit(&lo, &hi, '\f');
                jit_cclass_set_bit(&lo, &hi, '\v');
                flags |= JIT_CCLASS_DEOPT_HIGH;
            }
            else {
                jit_cclass_set_range(&lo, &hi, '0', '9');
                jit_cclass_set_range(&lo, &hi, 'A', 'Z');
                jit_cclass_set_range(&lo, &hi, 'a', 'z');
                jit_cclass_set_bit(&lo, &hi, '_');
                flags |= JIT_CCLASS_DEOPT_HIGH;
            }
            p += 2;
            continue;
        }
        /* Single character or range a-b */
        {
            U8 c1 = 0;
            if (!jit_cclass_parse_atom(&p, end, &c1)) {
                return FALSE;
            }
            if (p + 1 < end && *p == '-') {
                U8 c2 = 0;
                p++;
                if (!jit_cclass_parse_atom(&p, end, &c2) || c2 < c1) {
                    return FALSE;
                }
                jit_cclass_set_range(&lo, &hi, c1, c2);
            }
            else {
                jit_cclass_set_bit(&lo, &hi, c1);
            }
        }
    }

    if (negated) {
        lo = ~lo;
        hi = ~hi;
        flags |= JIT_CCLASS_DEOPT_HIGH;
    }

    *out_lo = lo;
    *out_hi = hi;
    *out_flags = flags;
    return TRUE;
}

bool
jit_analyze_cclass_rx(pTHX_ REGEXP *rx, U64 *out_lo, U64 *out_hi, U8 *out_flags)
{
    const char *p, *end;
    STRLEN len;
    U32 ext;
    U64 lo = 0, hi = 0;
    U8 flags = 0;
    bool anchored_start = FALSE;
    bool anchored_end = FALSE;

    if (!rx || !out_lo || !out_hi || !out_flags) {
        return FALSE;
    }
    if (RX_NPARENS(rx) != 0 || SvUTF8((SV *)rx)) {
        return FALSE;
    }
    ext = RX_EXTFLAGS(rx);
    if ((ext & (RXf_PMf_FOLD | RXf_PMf_EXTENDED | RXf_PMf_EXTENDED_MORE
                | RXf_PMf_KEEPCOPY | RXf_EVAL_SEEN | RXf_TAINTED))
        || get_regex_charset(ext) == REGEX_LOCALE_CHARSET) {
        return FALSE;
    }
    p = RX_PRECOMP_const(rx);
    len = RX_PRELEN(rx);
    if (!p || len == 0) {
        return FALSE;
    }
    end = p + len;

    /* Unwrap qr// (?^flags:...) wrapper if present */
    if (len >= 5 && p[0] == '(' && p[1] == '?' && p[2] == '^' && end[-1] == ')') {
        const char *q = p + 3;
        while (q < end - 1 && *q != ':') {
            if (*q != 'u' && *q != 'a' && *q != 'd') {
                return FALSE;
            }
            q++;
        }
        if (q >= end - 1 || *q != ':') {
            return FALSE;
        }
        p = q + 1;
        end = end - 1;
        if (p >= end) {
            return FALSE;
        }
    }

    /* Optional exact start/end anchors (\A...\z) */
    if (end - p >= 2 && p[0] == '\\' && p[1] == 'A') {
        anchored_start = TRUE;
        p += 2;
    }
    if (end - p >= 2 && end[-2] == '\\' && end[-1] == 'z') {
        anchored_end = TRUE;
        end -= 2;
    }
    if (anchored_start != anchored_end || p >= end) {
        return FALSE;
    }
    if (!jit_parse_cclass_expr(p, end, &lo, &hi, &flags)) {
        return FALSE;
    }
    if (anchored_start) {
        flags |= JIT_CCLASS_ANCHORED_1;
    }
    *out_lo = lo;
    *out_hi = hi;
    *out_flags = flags;
    return TRUE;
}

bool
jit_sv_match_cclass_record(pTHX_ JitCclassSpec *spec, SV *sv, IV match_pos)
{
    PMOP *pm;
    REGEXP *rx;
    SV *copy;
    if (!spec || !spec->pm_op || !sv || !SvPOK(sv) || SvUTF8(sv)) {
        return FALSE;
    }
    pm = spec->pm_op;
    if (spec->flags & JIT_CCLASS_IS_DYN_QR) {
        REGEXP *cur_re;
        if (!spec->expected_rx) {
            return FALSE;
        }
        /* Keep a private REGEXP copy for pm so we never mutate shared $re (P1-1). */
        if (!spec->priv_rx || SvREFCNT(spec->priv_rx) > 2) {
            REGEXP *fresh = Perl_reg_temp_copy(aTHX_ NULL, spec->expected_rx);
            if (!fresh) {
                return FALSE;
            }
            if (spec->priv_rx) {
                ReREFCNT_dec(spec->priv_rx);
            }
            spec->priv_rx = fresh;
        }
        cur_re = PM_GETRE(pm);
        if (cur_re != spec->priv_rx) {
            PM_SETRE(pm, ReREFCNT_inc(spec->priv_rx));
            if (cur_re) {
                ReREFCNT_dec(cur_re);
            }
        }
        rx = spec->priv_rx;
    }
    else {
        rx = PM_GETRE(pm);
        if (!rx) {
            return FALSE;
        }
        if (SvREFCNT(rx) > 1) {
            REGEXP *fresh = Perl_reg_temp_copy(aTHX_ NULL, rx);
            if (!fresh) {
                return FALSE;
            }
            PM_SETRE(pm, fresh);
            ReREFCNT_dec(rx);
            rx = fresh;
        }
    }
    if (RX_MATCH_COPIED(rx)) {
        Safefree(RX_SUBBEG(rx));
        RX_MATCH_COPIED_off(rx);
    }
    copy = RX_SAVED_COPY(rx);
    if (copy && SvREFCNT(copy) == 1 && !SvREADONLY(copy) && !SvMAGICAL(copy)) {
        sv_setpvn(copy, SvPVX_const(sv), SvCUR(sv));
        SvUTF8_off(copy);
    }
    else {
        if (copy) {
            SvREFCNT_dec(copy);
        }
        copy = newSVpvn(SvPVX_const(sv), SvCUR(sv));
        RX_SAVED_COPY(rx) = copy;
    }
    RX_EXTFLAGS(rx)      &= ~RXf_MATCH_UTF8;
    RX_SUBBEG(rx)         = SvPVX(copy);
    RX_SUBLEN(rx)         = (SSize_t)SvCUR(copy);
    RX_SUBOFFSET(rx)      = 0;
    RX_SUBCOFFSET(rx)     = 0;
    if (RX_OFFSp(rx)) {
        RX_OFFS_START(rx, 0) = (SSize_t)match_pos;
        RX_OFFS_END(rx, 0)   = (SSize_t)(match_pos + 1);
    }
    RX_LASTPAREN(rx)      = 0;
    RX_LASTCLOSEPAREN(rx) = 0;
    PL_curpm              = pm;
    return TRUE;
}

bool
jit_sv_match_cclass_scan(pTHX_ SV *sv, JitCclassSpec *spec, IV *out_match)
{
    const U8 *pv;
    STRLEN len, i;
    bool non_ascii, deopt_high;
    if (!sv || !spec || !out_match
        || (SvFLAGS(sv) & JIT_SV_READ_PV_MASK) != JIT_SV_READ_PV_EXPECT) {
        return FALSE;
    }
    pv         = (const U8 *)SvPVX_const(sv);
    len        = SvCUR(sv);
    non_ascii  = (spec->flags & JIT_CCLASS_NON_ASCII) ? TRUE : FALSE;
    deopt_high = (spec->flags & JIT_CCLASS_DEOPT_HIGH) ? TRUE : FALSE;
    if ((spec->flags & JIT_CCLASS_ANCHORED_1) && len != 1) {
        *out_match = 0;
        return TRUE;
    }
    for (i = 0; i < len; i++) {
        U8 c = pv[i];
        bool hit;
        if (c >= 128) {
            if (deopt_high) {
                return FALSE;
            }
            hit = non_ascii;
        }
        else if (c < 64) {
            hit = ((spec->lo_mask >> c) & (U64)1) != 0;
        }
        else {
            hit = ((spec->hi_mask >> (c - 64)) & (U64)1) != 0;
        }
        if (hit) {
            if (!jit_sv_match_cclass_record(aTHX_ spec, sv, (IV)i)) {
                return FALSE;
            }
            *out_match = 1;
            return TRUE;
        }
    }
    *out_match = 0;
    return TRUE;
}

bool
jit_sv_append_sv(pTHX_ SV *dst, SV *src)
{
    if (!dst || !src || dst == &PL_sv_undef || SvREADONLY(dst)
        || (SvFLAGS(dst) & SVf_PROTECT) || SvMAGICAL(dst)
        || SvTYPE(dst) > SVt_PVMG || SvGMAGICAL(src)
        || !SvOK(dst) || !SvOK(src)
        || SvROK(dst) || SvROK(src)) {
        return FALSE;
    }
    if (dst != src
        && (SvFLAGS(dst) & (SVf_POK | SVf_UTF8 | SVf_IsCOW)) == SVf_POK
        && (SvFLAGS(src) & (SVf_POK | SVf_UTF8)) == SVf_POK) {
        STRLEN dcur = SvCUR(dst);
        STRLEN scur = SvCUR(src);
        if (dcur + scur < SvLEN(dst)) {
            char *dpv = SvPVX(dst);
            memcpy(dpv + dcur, SvPVX_const(src), scur);
            dcur += scur;
            SvCUR_set(dst, dcur);
            dpv[dcur] = '\0';
            SvPOK_only(dst);
            return TRUE;
        }
    }
    sv_catsv_nomg(dst, src);
    return TRUE;
}

bool
jit_sv_multiconcat_n(pTHX_ SV *dst, const OP *op, const JitValue *args,
                     U32 type_mask, U8 nargs)
{
    UNOP_AUX_item *aux;
    const char *plain_pv;
    SSize_t *lengths;
    STRLEN pos = 0;
    bool is_append;
    U8 i;

    if (!dst || !op || !args || dst == &PL_sv_undef || SvREADONLY(dst)
        || (SvFLAGS(dst) & SVf_PROTECT) || SvMAGICAL(dst)
        || SvTYPE(dst) > SVt_PVMG || SvROK(dst) || nargs > 6) {
        return FALSE;
    }
    is_append = (op->op_private & OPpMULTICONCAT_APPEND) ? TRUE : FALSE;
    if (is_append && (!SvOK(dst) || SvUTF8(dst))) {
        return FALSE;
    }
    aux = cUNOP_AUXx((OP *)op)->op_aux;
    if (!aux) {
        return FALSE;
    }
    for (i = 0; i < nargs; i++) {
        U32 kind = (type_mask >> (i * 2)) & 3U;
        if (kind == 0) {
            SV *a = args[i].sv;
            if (!a || a == dst || SvGMAGICAL(a) || SvROK(a) || !SvOK(a) || SvUTF8(a)) {
                return FALSE;
            }
        }
        else if (kind != 1) {
            return FALSE;
        }
    }
    plain_pv = aux[PERL_MULTICONCAT_IX_PLAIN_PV].pv;
    lengths  = &aux[PERL_MULTICONCAT_IX_LENGTHS].ssize;

    for (i = 0; i <= nargs; i++) {
        if (lengths[i] > 0 && !plain_pv) {
            return FALSE;
        }
    }

    if (!is_append) {
        if (SvPADMY(dst) && !SvPADTMP(dst)) {
            SvPADSTALE_off(dst);
        }
        sv_setpvn(dst, "", 0);
        SvUTF8_off(dst);
    }
    for (i = 0; i <= nargs; i++) {
        SSize_t seglen = lengths[i];
        if (seglen > 0) {
            sv_catpvn_nomg(dst, plain_pv + pos, (STRLEN)seglen);
            pos += (STRLEN)seglen;
        }
        if (i < nargs) {
            U32 kind = (type_mask >> (i * 2)) & 3U;
            if (kind == 0) {
                STRLEN alen = 0;
                const char *apv = SvPV_nomg_const(args[i].sv, alen);
                sv_catpvn_nomg(dst, apv, alen);
            }
            else {
                char numbuf[32];
                int nlen = my_snprintf(numbuf, sizeof(numbuf), "%" IVdf, args[i].iv);
                if (nlen > 0 && (size_t)nlen < sizeof(numbuf)) {
                    sv_catpvn_nomg(dst, numbuf, (STRLEN)nlen);
                }
            }
        }
    }
    return TRUE;
}

bool
jit_sv_ref_str(pTHX_ SV *sv, SV *targ, SV **out_sv)
{
    if (!sv || !targ || !out_sv || SvGMAGICAL(sv)) {
        return FALSE;
    }
    if (!SvROK(sv)) {
        *out_sv = &PL_sv_no;
        return TRUE;
    }
    if (SvREADONLY(targ) || (SvFLAGS(targ) & SVf_PROTECT)
        || SvMAGICAL(targ) || SvROK(targ) || SvTYPE(targ) > SVt_PVMG) {
        return FALSE;
    }
    {
        SV *rv = SvRV(sv);
        if (SvOBJECT(rv)) {
            HV *stash = SvSTASH(rv);
            HEK *namehek = stash ? HvNAME_HEK(stash) : NULL;
            if (!namehek || HEK_UTF8(namehek)) {
                return FALSE;
            }
            sv_setpvn(targ, HEK_KEY(namehek), HEK_LEN(namehek));
            *out_sv = targ;
            return TRUE;
        }
        sv_setpv(targ, sv_reftype(rv, FALSE));
        *out_sv = targ;
        return TRUE;
    }
}

bool
jit_sv_case_fold(pTHX_ SV *src, bool is_uc, SV *targ, SV **out_sv)
{
    const char *pv;
    STRLEN len, i;
    char *dst;

    if (!src || !targ || !out_sv || src == targ
        || SvGMAGICAL(src) || SvROK(src) || !SvPOK(src) || SvUTF8(src)) {
        return FALSE;
    }
    if (SvREADONLY(targ) || (SvFLAGS(targ) & SVf_PROTECT)
        || SvMAGICAL(targ) || SvROK(targ) || SvTYPE(targ) > SVt_PVMG) {
        return FALSE;
    }
    pv  = SvPVX_const(src);
    len = SvCUR(src);
    for (i = 0; i < len; i++) {
        if ((unsigned char)pv[i] >= 0x80) {
            return FALSE;
        }
    }
    if (SvPADMY(targ) && !SvPADTMP(targ)) {
        SvPADSTALE_off(targ);
    }
    sv_setpvn(targ, "", 0);
    SvUTF8_off(targ);
    dst = SvGROW(targ, len + 1);
    if (is_uc) {
        for (i = 0; i < len; i++) {
            unsigned char c = (unsigned char)pv[i];
            dst[i] = (char)((c >= 'a' && c <= 'z') ? (c - ('a' - 'A')) : c);
        }
    }
    else {
        for (i = 0; i < len; i++) {
            unsigned char c = (unsigned char)pv[i];
            dst[i] = (char)((c >= 'A' && c <= 'Z') ? (c + ('a' - 'A')) : c);
        }
    }
    dst[len] = '\0';
    SvCUR_set(targ, len);
    SvPOK_only(targ);
    *out_sv = targ;
    return TRUE;
}

bool
jit_sv_substr(pTHX_ SV *src, IV off, IV len, bool has_len, SV *targ, SV **out_sv)
{
    const char *pv;
    IV slen, start, take;

    if (!src || !targ || !out_sv || src == targ
        || SvGMAGICAL(src) || SvROK(src) || !SvPOK(src) || SvUTF8(src)) {
        return FALSE;
    }
    if (SvREADONLY(targ) || (SvFLAGS(targ) & SVf_PROTECT)
        || SvMAGICAL(targ) || SvROK(targ) || SvTYPE(targ) > SVt_PVMG) {
        return FALSE;
    }
    pv   = SvPVX_const(src);
    slen = (IV)SvCUR(src);
    if (off < -slen || off > slen) {
        return FALSE;
    }
    start = (off < 0) ? (slen + off) : off;
    if (!has_len) {
        take = slen - start;
    }
    else if (len >= 0) {
        take = (len > slen - start) ? (slen - start) : len;
    }
    else {
        IV end = slen + len;
        take = (end <= start) ? 0 : (end - start);
    }
    if ((SvFLAGS(targ) & (SVf_POK | SVf_UTF8 | SVf_IsCOW)) == SVf_POK
        && (STRLEN)take < SvLEN(targ)) {
        char *dpv = SvPVX(targ);
        if (take == 1) {
            dpv[0] = pv[start];
            dpv[1] = '\0';
        }
        else if (take > 0) {
            memcpy(dpv, pv + start, (STRLEN)take);
            dpv[take] = '\0';
        }
        else {
            dpv[0] = '\0';
        }
        SvCUR_set(targ, (STRLEN)take);
        SvPOK_only(targ);
        *out_sv = targ;
        return TRUE;
    }
    if (SvPADMY(targ) && !SvPADTMP(targ)) {
        SvPADSTALE_off(targ);
    }
    sv_setpvn(targ, pv + start, (STRLEN)take);
    SvUTF8_off(targ);
    *out_sv = targ;
    return TRUE;
}

bool
jit_av_pop_shift(pTHX_ AV *av, AV *iter_av, bool is_shift, bool want_val, SV **out_sv)
{
    SV *ret;
    if (!av || av == iter_av
        || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT
        || (want_val && !out_sv)) {
        return FALSE;
    }
    if (AvFILLp(av) < 0) {
        if (want_val) {
            *out_sv = &PL_sv_undef;
        }
        return TRUE;
    }
    if (AvARRAY(av)) {
        SV *v = AvARRAY(av)[is_shift ? 0 : AvFILLp(av)];
        if (v && v != &PL_sv_undef) {
            if (SvOBJECT(v) || SvMAGICAL(v) || SvREADONLY(v)
                || (SvFLAGS(v) & SVf_PROTECT) || SvTYPE(v) > SVt_PVMG) {
                return FALSE;
            }
            if (SvROK(v) && (!want_val || SvOBJECT(SvRV(v)))) {
                return FALSE;
            }
        }
    }
    ret = is_shift ? av_shift(av) : av_pop(av);
    if (!ret || ret == &PL_sv_undef) {
        if (want_val) {
            *out_sv = &PL_sv_undef;
        }
    }
    else if (!want_val) {
        SvREFCNT_dec_NN(ret);
    }
    else {
        *out_sv = sv_2mortal(ret);
    }
    return TRUE;
}

bool
jit_hv_exists_fallback(pTHX_ HV *hv, SV *keysv, U32 hash, IV *out_exists)
{
    if (!hv || !keysv || !out_exists || SvGMAGICAL(keysv) || !SvOK(keysv) || SvROK(keysv)) {
        return FALSE;
    }
    *out_exists = hv_exists_ent(hv, keysv, hash) ? 1 : 0;
    return TRUE;
}

bool
jit_av_push_iv(pTHX_ AV *av, IV val, AV *iter_av)
{
    if (!av || av == iter_av
        || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT) {
        return FALSE;
    }
    av_push(av, newSViv(val));
    return TRUE;
}

bool
jit_av_push_nv(pTHX_ AV *av, NV val, AV *iter_av)
{
    if (!av || av == iter_av
        || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT) {
        return FALSE;
    }
    av_push(av, newSVnv(val));
    return TRUE;
}

bool
jit_av_push_sv(pTHX_ AV *av, SV *val, AV *iter_av)
{
    if (!av || !val || av == iter_av || SvGMAGICAL(val)
        || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT) {
        return FALSE;
    }
    av_push(av, newSVsv(val));
    return TRUE;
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
    if (CxTYPE(cx) != CXt_SUB || CxMULTICALL(cx) || !CxHASARGS(cx)
        || cx->blk_sub.cv != reg->sub_cv) {
        return FALSE;
    }
    if (reg->sub_self_gv) {
        if (PL_sub_generation != reg->sub_gen
            || GvCV(reg->sub_self_gv) != reg->sub_cv) {
            return FALSE;
        }
    }
    depth = CvDEPTH(reg->sub_cv);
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

bool
jit_loop_can_return_sub(pTHX)
{
    I32 i = cxstack_ix;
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
    jit_unwind_enclosing_blocks(aTHX);
    return jit_sub_return_iv(aTHX_ val);
}

OP *
jit_loop_return_sub_nv(pTHX_ NV val)
{
    jit_unwind_enclosing_blocks(aTHX);
    return jit_sub_return_nv(aTHX_ val);
}

OP *
jit_loop_return_sub_sv(pTHX_ SV *val)
{
    I32 sub_ix = cxstack_ix;
    U8 gimme;
    SV *copy = NULL;
    I32 cxix;
    PERL_CONTEXT *cx;
    OP *retop;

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

bool
jit_analyze_trans_op(pTHX_ const OP *op, JitTransSpec *spec)
{
    U8 priv;
    const OPtrans_map *tbl;
    U32 c;
    PERL_UNUSED_CONTEXT;

    if (!op || !spec || (op->op_type != OP_TRANS && op->op_type != OP_TRANSR)) {
        return FALSE;
    }
    priv = op->op_private;
    if ((priv & OPpTRANS_USE_SVOP)
        || (priv & OPpTRANS_MASK) == OPpTRANS_CAN_FORCE_UTF8
        || (priv & OPpTRANS_MASK) == OPpTRANS_GROWS) {
        return FALSE;
    }
    tbl = (const OPtrans_map *)cPVOPx(op)->op_pv;
    if (!tbl) {
        return FALSE;
    }

    memset(spec, 0, sizeof(*spec));
    for (c = 0; c < 256; c++) {
        short ch = (c < tbl->size) ? tbl->map[c] : tbl->map[tbl->size];
        if (ch < -3 || ch > 255) {
            return FALSE;
        }
        spec->map[c]      = ch;
        spec->fast_lut[c] = (ch >= 0) ? (U8)ch : (U8)c;
    }

    if (op->op_type == OP_TRANSR) {
        spec->flags |= JIT_TRANS_IS_R;
    }
    if (priv & OPpTRANS_IDENTICAL) {
        spec->flags |= JIT_TRANS_IDENTICAL;
    }
    if (priv & OPpTRANS_DELETE) {
        spec->flags |= JIT_TRANS_DELETE;
    }
    if (priv & OPpTRANS_SQUASH) {
        spec->flags |= JIT_TRANS_SQUASH;
    }
    if (!(priv & (OPpTRANS_DELETE | OPpTRANS_SQUASH))) {
        spec->flags |= JIT_TRANS_SIMPLE_LUT;
    }
    if (op->op_type == OP_TRANS && (op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
        spec->flags |= JIT_TRANS_WANT_COUNT;
    }
    return TRUE;
}

bool
jit_sv_trans_ascii(pTHX_ SV *sv, JitTransSpec *spec, IV *out_count)
{
    U8 flags;
    const U8 *src;
    STRLEN len;

    if (!sv || !spec
        || (SvFLAGS(sv) & JIT_SV_READ_PV_MASK) != JIT_SV_READ_PV_EXPECT) {
        return FALSE;
    }
    flags = spec->flags;
    len   = SvCUR(sv);

    /* Case 1: Non-destructive copy into spec->out_sv (OP_TRANSR or sub-JIT lexical OP_TRANS) */
    if (flags & JIT_TRANS_IS_R) {
        SV *dst = spec->out_sv;
        U8 *dp;
        STRLEN i;
        if (!dst) {
            return FALSE;
        }
        src = (const U8 *)SvPVX_const(sv);
        SvPOK_only(dst);
        SvUTF8_off(dst);
        dp = (U8 *)SvGROW(dst, len + 1);
        if (flags & JIT_TRANS_SIMPLE_LUT) {
            if (!out_count) {
                const U8 *lut = spec->fast_lut;
                for (i = 0; i < len; i++) {
                    dp[i] = lut[src[i]];
                }
            }
            else {
                const short *map = spec->map;
                STRLEN matches = 0;
                for (i = 0; i < len; i++) {
                    U8 c = src[i];
                    short ch = map[c];
                    if (ch >= 0) {
                        dp[i] = (U8)ch;
                        matches++;
                    }
                    else {
                        dp[i] = c;
                        if (ch == -3) {
                            matches++;
                        }
                    }
                }
                *out_count = (IV)matches;
            }
            dp[len] = '\0';
            SvCUR_set(dst, len);
        }
        else {
            const short *map = spec->map;
            bool squash = (flags & JIT_TRANS_SQUASH) ? TRUE : FALSE;
            STRLEN w = 0, matches = 0;
            int last_ch = -1;
            for (i = 0; i < len; i++) {
                U8 c = src[i];
                short ch = map[c];
                if (ch == -1) {
                    dp[w++] = c;
                    last_ch = -1;
                }
                else if (ch == -2) {
                    matches++;
                }
                else {
                    U8 outc = (ch == -3) ? c : (U8)ch;
                    matches++;
                    if (!squash || (int)outc != last_ch) {
                        dp[w++] = outc;
                        last_ch = (int)outc;
                    }
                }
            }
            dp[w] = '\0';
            SvCUR_set(dst, w);
            if (out_count) {
                *out_count = (IV)matches;
            }
        }
        return TRUE;
    }

    /* Case 2: Count-only OP_TRANS (OPpTRANS_IDENTICAL with no /d or /s) */
    if ((flags & JIT_TRANS_IDENTICAL) && (flags & JIT_TRANS_SIMPLE_LUT)) {
        if (out_count) {
            const short *map = spec->map;
            STRLEN i, matches = 0;
            src = (const U8 *)SvPVX_const(sv);
            for (i = 0; i < len; i++) {
                if (map[src[i]] != -1) {
                    matches++;
                }
            }
            *out_count = (IV)matches;
        }
        return TRUE;
    }

    /* Case 3: In-place mutating OP_TRANS */
    if (sv == &PL_sv_undef || SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT)
        || SvMAGICAL(sv) || SvTYPE(sv) > SVt_PVMG) {
        return FALSE;
    }
    if (SvIsCOW(sv)) {
        sv_force_normal_flags(sv, 0);
    }
    if (SvOOK(sv)) {
        sv_backoff(sv);
    }
    SvPOK_only(sv);
    SvUTF8_off(sv);

    {
        U8 *p = (U8 *)SvPVX(sv);
        STRLEN i;
        if (flags & JIT_TRANS_SIMPLE_LUT) {
            if (!out_count) {
                const U8 *lut = spec->fast_lut;
                for (i = 0; i < len; i++) {
                    p[i] = lut[p[i]];
                }
            }
            else {
                const short *map = spec->map;
                STRLEN matches = 0;
                for (i = 0; i < len; i++) {
                    short ch = map[p[i]];
                    if (ch >= 0) {
                        p[i] = (U8)ch;
                        matches++;
                    }
                    else if (ch == -3) {
                        matches++;
                    }
                }
                *out_count = (IV)matches;
            }
        }
        else {
            const short *map = spec->map;
            bool squash = (flags & JIT_TRANS_SQUASH) ? TRUE : FALSE;
            STRLEN w = 0, matches = 0;
            int last_ch = -1;
            for (i = 0; i < len; i++) {
                U8 c = p[i];
                short ch = map[c];
                if (ch == -1) {
                    p[w++] = c;
                    last_ch = -1;
                }
                else if (ch == -2) {
                    matches++;
                }
                else {
                    U8 outc = (ch == -3) ? c : (U8)ch;
                    matches++;
                    if (!squash || (int)outc != last_ch) {
                        p[w++] = outc;
                        last_ch = (int)outc;
                    }
                }
            }
            p[w] = '\0';
            SvCUR_set(sv, w);
            if (out_count) {
                *out_count = (IV)matches;
            }
        }
    }
    return TRUE;
}

static bool
jit_subst_parse_literal(const char *p, const char *end, U8 *out_buf, U8 *out_len)
{
    U8 len = 0;
    while (p < end) {
        U8 c = (U8)*p++;
        if (c >= 0x80) {
            return FALSE;
        }
        if (c == '\\') {
            U8 esc;
            if (p >= end) return FALSE;
            esc = (U8)*p++;
            switch (esc) {
            case 't': c = '\t'; break;
            case 'n': c = '\n'; break;
            case 'r': c = '\r'; break;
            case 'f': c = '\f'; break;
            case 'a': c = '\a'; break;
            case 'e': c = 0x1B; break;
            default:
                if (esc < 0x80
                    && !(esc >= '0' && esc <= '9')
                    && !(esc >= 'A' && esc <= 'Z')
                    && !(esc >= 'a' && esc <= 'z')
                    && esc != '_') {
                    c = esc;
                }
                else {
                    return FALSE;
                }
                break;
            }
        }
        else if (c == '^' || c == '$' || c == '.' || c == '*' || c == '+'
                 || c == '?' || c == '(' || c == ')' || c == '[' || c == ']'
                 || c == '{' || c == '}' || c == '|') {
            return FALSE;
        }
        if (len >= 64) {
            return FALSE;
        }
        out_buf[len++] = c;
    }
    if (len == 0) {
        return FALSE;
    }
    *out_len = len;
    return TRUE;
}

bool
jit_analyze_subst_op(pTHX_ const OP *op, JitSubstSpec *spec)
{
    const PMOP *pm;
    REGEXP *rx;
    const char *p, *end;
    STRLEN len;
    U32 ext;
    U8 want;
    U8 flags = 0;

    if (!op || !spec || op->op_type != OP_SUBST || (op->op_flags & OPf_MOD)) {
        return FALSE;
    }
    pm = cPMOPx(op);
    if (!(pm->op_pmflags & PMf_CONST)
        || (pm->op_pmflags & (PMf_EVAL | PMf_ONCE | PMf_KEEP | PMf_CONTINUE
                              | RXf_PMf_KEEPCOPY))
        || pm->op_pmreplrootu.op_pmreplroot != NULL) {
        return FALSE;
    }
    if (op->op_flags & OPf_KIDS) {
        OP *kid;
        for (kid = cPMOPx(op)->op_first; kid; kid = OpSIBLING(kid)) {
            if (kid->op_type == OP_REGCOMP) {
                return FALSE;
            }
        }
    }
    want = (op->op_flags & OPf_WANT);
    if (want != OPf_WANT_VOID && want != OPf_WANT_SCALAR) {
        return FALSE;
    }
    rx = PM_GETRE(pm);
    if (!rx || RX_NPARENS(rx) != 0 || SvUTF8((SV *)rx)) {
        return FALSE;
    }
    ext = RX_EXTFLAGS(rx);
    if ((ext & (RXf_PMf_FOLD | RXf_PMf_EXTENDED | RXf_PMf_EXTENDED_MORE
                | RXf_PMf_KEEPCOPY | RXf_PMf_MULTILINE
                | RXf_EVAL_SEEN | RXf_TAINTED))
        || get_regex_charset(ext) == REGEX_LOCALE_CHARSET) {
        return FALSE;
    }
    p   = RX_PRECOMP_const(rx);
    len = RX_PRELEN(rx);
    if (!p || len == 0) {
        return FALSE;
    }
    end = p + len;

    /* Unwrap (?^flags:...) if present */
    if (len >= 5 && p[0] == '(' && p[1] == '?' && p[2] == '^' && end[-1] == ')') {
        const char *q = p + 3;
        while (q < end - 1 && *q != ':') {
            if (*q != 'u' && *q != 'a' && *q != 'd') {
                return FALSE;
            }
            q++;
        }
        if (q >= end - 1 || *q != ':') {
            return FALSE;
        }
        p   = q + 1;
        end = end - 1;
        if (p >= end) {
            return FALSE;
        }
    }

    memset(spec, 0, sizeof(*spec));
    if (pm->op_pmflags & PMf_GLOBAL) {
        flags |= JIT_SUBST_GLOBAL;
    }
    if (pm->op_pmflags & PMf_NONDESTRUCT) {
        flags |= JIT_SUBST_NONDESTRUCT;
    }

    /* 1. Try plain ASCII literal (optionally anchored? unanchored first) */
    if (jit_subst_parse_literal(p, end, spec->lit, &spec->lit_len)) {
        flags |= JIT_SUBST_LITERAL;
    }
    else {
        /* 2. Try optional anchor + ASCII char-class + optional '+' */
        U64 lo = 0, hi = 0;
        U8 cflags = 0;
        if (end - p >= 2 && p[0] == '\\' && p[1] == 'A') {
            flags |= JIT_SUBST_ANCHOR_START;
            p += 2;
        }
        else if (p < end && p[0] == '^') {
            flags |= JIT_SUBST_ANCHOR_START;
            p += 1;
        }
        if (end - p >= 2 && end[-2] == '\\' && end[-1] == 'z') {
            flags |= JIT_SUBST_ANCHOR_END_Z;
            end -= 2;
        }
        else if (p < end && end[-1] == '$'
                 && !(end - p >= 2 && end[-2] == '\\')) {
            flags |= JIT_SUBST_ANCHOR_END_DOLL;
            end -= 1;
        }
        if ((flags & JIT_SUBST_ANCHOR_START)
            && (flags & (JIT_SUBST_ANCHOR_END_Z | JIT_SUBST_ANCHOR_END_DOLL))) {
            return FALSE;
        }
        if (p < end && end[-1] == '+'
            && !(end - p >= 2 && end[-2] == '\\')) {
            flags |= JIT_SUBST_PLUS;
            end -= 1;
        }
        if (p >= end || !jit_parse_cclass_expr(p, end, &lo, &hi, &cflags)) {
            return FALSE;
        }
        flags             |= JIT_SUBST_CCLASS;
        spec->lo_mask      = lo;
        spec->hi_mask      = hi;
        spec->cclass_flags = cflags;
    }

    spec->flags = flags;
    spec->pm_op = (PMOP *)pm;
    if (flags & JIT_SUBST_NONDESTRUCT) {
        if (want != OPf_WANT_SCALAR) {
            return FALSE;
        }
        spec->ret_mode = JIT_SUBST_RET_SV_R;
    }
    else if (want == OPf_WANT_VOID) {
        spec->ret_mode = JIT_SUBST_RET_VOID;
    }
    else if (op->op_private & OPpTRUEBOOL) {
        spec->ret_mode = JIT_SUBST_RET_BOOL;
    }
    else {
        spec->ret_mode = JIT_SUBST_RET_SV_COUNT;
    }
    return TRUE;
}

static bool
jit_sv_subst_record(pTHX_ PMOP *pm, const char *orig_pv, STRLEN orig_len,
                    SSize_t mstart, SSize_t mend)
{
    REGEXP *rx;
    SV *copy;
    if (!pm) {
        return TRUE;
    }
    rx = PM_GETRE(pm);
    if (!rx) {
        return FALSE;
    }
    if (SvREFCNT(rx) > 1) {
        REGEXP *fresh = Perl_reg_temp_copy(aTHX_ NULL, rx);
        if (!fresh) {
            return FALSE;
        }
        PM_SETRE(pm, fresh);
        ReREFCNT_dec(rx);
        rx = fresh;
    }
    if (RX_MATCH_COPIED(rx)) {
        Safefree(RX_SUBBEG(rx));
        RX_MATCH_COPIED_off(rx);
    }
    copy = RX_SAVED_COPY(rx);
    if (copy && SvREFCNT(copy) == 1 && !SvREADONLY(copy) && !SvMAGICAL(copy)) {
        sv_setpvn(copy, orig_pv, orig_len);
        SvUTF8_off(copy);
    }
    else {
        if (copy) {
            SvREFCNT_dec(copy);
        }
        copy = newSVpvn(orig_pv, orig_len);
        RX_SAVED_COPY(rx) = copy;
    }
    RX_EXTFLAGS(rx)      &= ~RXf_MATCH_UTF8;
    RX_SUBBEG(rx)         = SvPVX(copy);
    RX_SUBLEN(rx)         = (SSize_t)SvCUR(copy);
    RX_SUBOFFSET(rx)      = 0;
    RX_SUBCOFFSET(rx)     = 0;
    if (RX_OFFSp(rx)) {
        RX_OFFS_START(rx, 0) = mstart;
        RX_OFFS_END(rx, 0)   = mend;
    }
    RX_LASTPAREN(rx)      = 0;
    RX_LASTCLOSEPAREN(rx) = 0;
    PL_curpm              = pm;
    return TRUE;
}

static inline int
jit_cclass_test_byte(U8 c, U64 lo, U64 hi, bool non_ascii, bool deopt_high)
{
    if (c >= 128) {
        if (deopt_high) return -1;
        return non_ascii ? 1 : 0;
    }
    if (c < 64) {
        return ((lo >> c) & (U64)1) ? 1 : 0;
    }
    return ((hi >> (c - 64)) & (U64)1) ? 1 : 0;
}

static void
jit_sv_buf_append(pTHX_ SV *buf, const char *data, STRLEN dlen)
{
    STRLEN cur;
    char *p;
    if (dlen == 0) return;
    cur = SvCUR(buf);
    p = SvGROW(buf, cur + dlen + 1);
    memcpy(p + cur, data, dlen);
    cur += dlen;
    SvCUR_set(buf, cur);
    p[cur] = '\0';
}

bool
jit_sv_subst_ascii(pTHX_ SV *sv, SV *repl_sv, JitSubstSpec *spec,
                   SV **out_sv_ptr, IV *out_bool_ptr)
{
    U8 flags;
    const U8 *src;
    STRLEN len;
    const char *repl;
    STRLEN rlen;
    bool is_r, is_global;
    STRLEN first_start = 0, first_end = 0;
    bool found = FALSE;

    if (!sv || !repl_sv || !spec
        || (SvFLAGS(sv) & JIT_SV_READ_PV_MASK) != JIT_SV_READ_PV_EXPECT
        || (SvFLAGS(repl_sv) & JIT_SV_READ_PV_MASK) != JIT_SV_READ_PV_EXPECT) {
        return FALSE;
    }
    flags     = spec->flags;
    is_r      = (flags & JIT_SUBST_NONDESTRUCT) ? TRUE : FALSE;
    is_global = (flags & JIT_SUBST_GLOBAL) ? TRUE : FALSE;

    /* For in-place s///, Perl checks writability before matching. */
    if (!is_r) {
        if (sv == &PL_sv_undef || SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT)
            || SvMAGICAL(sv) || SvTYPE(sv) > SVt_PVMG) {
            return FALSE;
        }
    }

    src  = (const U8 *)SvPVX_const(sv);
    len  = SvCUR(sv);
    repl = SvPVX_const(repl_sv);
    rlen = SvCUR(repl_sv);

    /* Phase 1: Find first match (and check for high-byte / $-newline deopts BEFORE any mutation). */
    if (flags & JIT_SUBST_LITERAL) {
        U8 l0   = spec->lit[0];
        U8 llen = spec->lit_len;
        if (len >= (STRLEN)llen) {
            const U8 *cur = src;
            const U8 *end = src + len - llen + 1;
            while (cur < end) {
                const U8 *hit = (const U8 *)memchr(cur, l0, (size_t)(end - cur));
                if (!hit) break;
                if (llen == 1 || memcmp(hit, spec->lit, llen) == 0) {
                    first_start = (STRLEN)(hit - src);
                    first_end   = first_start + llen;
                    found       = TRUE;
                    break;
                }
                cur = hit + 1;
            }
        }
    }
    else {
        U64 lo = spec->lo_mask, hi = spec->hi_mask;
        bool non_ascii  = (spec->cclass_flags & JIT_CCLASS_NON_ASCII) ? TRUE : FALSE;
        bool deopt_high = (spec->cclass_flags & JIT_CCLASS_DEOPT_HIGH) ? TRUE : FALSE;
        bool is_plus    = (flags & JIT_SUBST_PLUS) ? TRUE : FALSE;

        /* Pre-scan for high bytes if DEOPT_HIGH so we never partially mutate before deopting. */
        if (deopt_high) {
            STRLEN i;
            for (i = 0; i < len; i++) {
                if (src[i] >= 128) {
                    return FALSE;
                }
            }
        }

        if (flags & JIT_SUBST_ANCHOR_START) {
            if (len > 0 && jit_cclass_test_byte(src[0], lo, hi, non_ascii, FALSE) == 1) {
                STRLEN e = 1;
                if (is_plus) {
                    while (e < len && jit_cclass_test_byte(src[e], lo, hi, non_ascii, FALSE) == 1) {
                        e++;
                    }
                }
                first_start = 0;
                first_end   = e;
                found       = TRUE;
            }
        }
        else if (flags & (JIT_SUBST_ANCHOR_END_Z | JIT_SUBST_ANCHOR_END_DOLL)) {
            if (len > 0) {
                if ((flags & JIT_SUBST_ANCHOR_END_DOLL) && src[len - 1] == '\n') {
                    bool nl_in = ((lo >> '\n') & (U64)1) ? TRUE : FALSE;
                    if (!is_plus || !nl_in) {
                        return FALSE;
                    }
                }
                if (jit_cclass_test_byte(src[len - 1], lo, hi, non_ascii, FALSE) == 1) {
                    STRLEN s = len - 1;
                    if (is_plus) {
                        while (s > 0 && jit_cclass_test_byte(src[s - 1], lo, hi, non_ascii, FALSE) == 1) {
                            s--;
                        }
                    }
                    first_start = s;
                    first_end   = len;
                    found       = TRUE;
                }
            }
        }
        else {
            STRLEN i;
            for (i = 0; i < len; i++) {
                if (jit_cclass_test_byte(src[i], lo, hi, non_ascii, FALSE) == 1) {
                    STRLEN e = i + 1;
                    if (is_plus) {
                        while (e < len && jit_cclass_test_byte(src[e], lo, hi, non_ascii, FALSE) == 1) {
                            e++;
                        }
                    }
                    first_start = i;
                    first_end   = e;
                    found       = TRUE;
                    break;
                }
            }
        }
    }

    /* No-match fast path: zero mutation for in-place s///, simple copy for /r. */
    if (!found) {
        if (is_r) {
            SV *dst = spec->out_sv;
            char *dp;
            if (!dst) return FALSE;
            SvPOK_only(dst);
            SvUTF8_off(dst);
            dp = SvGROW(dst, len + 1);
            if (len > 0) memcpy(dp, src, len);
            dp[len] = '\0';
            SvCUR_set(dst, len);
            if (out_sv_ptr) *out_sv_ptr = dst;
        }
        if (spec->ret_mode == JIT_SUBST_RET_BOOL) {
            if (out_bool_ptr) *out_bool_ptr = 0;
        }
        else if (spec->ret_mode == JIT_SUBST_RET_SV_COUNT) {
            if (out_sv_ptr) *out_sv_ptr = &PL_sv_no;
        }
        return TRUE;
    }

    /* Phase 2: Build substituted string into target/work buffer and track last match span. */
    {
        SV *buf = is_r ? spec->out_sv : spec->buf_sv;
        STRLEN last_start = first_start;
        STRLEN last_end   = first_end;
        IV matches = 1;

        if (!buf) {
            return FALSE;
        }

        /* Single-match fast path (non-global OR anchored start/end) */
        if (!is_global
            || (flags & (JIT_SUBST_ANCHOR_START | JIT_SUBST_ANCHOR_END_Z | JIT_SUBST_ANCHOR_END_DOLL))) {
            STRLEN tail_len = len - first_end;
            STRLEN new_len  = first_start + rlen + tail_len;

            if (spec->pm_op) {
                if (!jit_sv_subst_record(aTHX_ spec->pm_op, (const char *)src, len,
                                         (SSize_t)last_start, (SSize_t)last_end)) {
                    return FALSE;
                }
            }

            if (is_r) {
                char *dp;
                SvPOK_only(buf);
                SvUTF8_off(buf);
                dp = SvGROW(buf, new_len + 1);
                if (first_start > 0) memcpy(dp, src, first_start);
                if (rlen > 0)        memcpy(dp + first_start, repl, rlen);
                if (tail_len > 0)    memcpy(dp + first_start + rlen, src + first_end, tail_len);
                dp[new_len] = '\0';
                SvCUR_set(buf, new_len);
                if (out_sv_ptr) *out_sv_ptr = buf;
            }
            else if (sv != repl_sv && !SvIsCOW(sv) && !SvOOK(sv) && new_len < SvLEN(sv)) {
                /* Ultra-fast in-place single-match update (zero allocs!) */
                char *dp = SvPVX(sv);
                SvPOK_only(sv);
                SvUTF8_off(sv);
                if (tail_len > 0 && first_start + rlen != first_end) {
                    memmove(dp + first_start + rlen, dp + first_end, tail_len);
                }
                if (rlen > 0) memcpy(dp + first_start, repl, rlen);
                dp[new_len] = '\0';
                SvCUR_set(sv, new_len);
            }
            else {
                char *dp;
                SvPOK_only(buf);
                SvUTF8_off(buf);
                dp = SvGROW(buf, new_len + 1);
                if (first_start > 0) memcpy(dp, src, first_start);
                if (rlen > 0)        memcpy(dp + first_start, repl, rlen);
                if (tail_len > 0)    memcpy(dp + first_start + rlen, src + first_end, tail_len);
                dp[new_len] = '\0';
                SvCUR_set(buf, new_len);
                sv_setpvn(sv, dp, new_len);
                SvUTF8_off(sv);
            }
        }
        else {
            /* Global /g match loop */
            STRLEN pos = first_end;
            SvPOK_only(buf);
            SvUTF8_off(buf);
            SvCUR_set(buf, 0);
            (void)SvGROW(buf, len + rlen + 1);
            jit_sv_buf_append(aTHX_ buf, (const char *)src, first_start);
            jit_sv_buf_append(aTHX_ buf, repl, rlen);

            if (flags & JIT_SUBST_LITERAL) {
                U8 l0   = spec->lit[0];
                U8 llen = spec->lit_len;
                while (pos + (STRLEN)llen <= len) {
                    const U8 *hit = (const U8 *)memchr(src + pos, l0,
                                                       (size_t)(len - pos - llen + 1));
                    STRLEN hs;
                    if (!hit) break;
                    hs = (STRLEN)(hit - src);
                    if (llen == 1 || memcmp(hit, spec->lit, llen) == 0) {
                        jit_sv_buf_append(aTHX_ buf, (const char *)(src + pos), hs - pos);
                        jit_sv_buf_append(aTHX_ buf, repl, rlen);
                        last_start = hs;
                        last_end   = hs + llen;
                        pos        = last_end;
                        matches++;
                    }
                    else {
                        jit_sv_buf_append(aTHX_ buf, (const char *)(src + pos), hs + 1 - pos);
                        pos = hs + 1;
                    }
                }
            }
            else {
                U64 lo = spec->lo_mask, hi = spec->hi_mask;
                bool non_ascii = (spec->cclass_flags & JIT_CCLASS_NON_ASCII) ? TRUE : FALSE;
                bool is_plus   = (flags & JIT_SUBST_PLUS) ? TRUE : FALSE;
                STRLEN i = pos;
                while (i < len) {
                    if (jit_cclass_test_byte(src[i], lo, hi, non_ascii, FALSE) == 1) {
                        STRLEN e = i + 1;
                        if (is_plus) {
                            while (e < len && jit_cclass_test_byte(src[e], lo, hi, non_ascii, FALSE) == 1) {
                                e++;
                            }
                        }
                        jit_sv_buf_append(aTHX_ buf, (const char *)(src + pos), i - pos);
                        jit_sv_buf_append(aTHX_ buf, repl, rlen);
                        last_start = i;
                        last_end   = e;
                        pos        = e;
                        i          = e;
                        matches++;
                    }
                    else {
                        i++;
                    }
                }
            }

            if (pos < len) {
                jit_sv_buf_append(aTHX_ buf, (const char *)(src + pos), len - pos);
            }
            else if (SvCUR(buf) == 0) {
                SvPVX(buf)[0] = '\0';
            }

            if (spec->pm_op) {
                if (!jit_sv_subst_record(aTHX_ spec->pm_op, (const char *)src, len,
                                         (SSize_t)last_start, (SSize_t)last_end)) {
                    return FALSE;
                }
            }

            if (is_r) {
                if (out_sv_ptr) *out_sv_ptr = buf;
            }
            else {
                sv_setpvn(sv, SvPVX_const(buf), SvCUR(buf));
                SvUTF8_off(sv);
            }
        }

        if (spec->ret_mode == JIT_SUBST_RET_BOOL) {
            if (out_bool_ptr) *out_bool_ptr = 1;
        }
        else if (spec->ret_mode == JIT_SUBST_RET_SV_COUNT) {
            if (!spec->out_sv) return FALSE;
            sv_setiv(spec->out_sv, matches);
            if (out_sv_ptr) *out_sv_ptr = spec->out_sv;
        }
    }
    return TRUE;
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

I32
jit_perl_call(pTHX_ const JitPerlCallRuntime *site,
              const JitValue *args, SV **out_sv, SV **out_mut_iter)
{
    dJMPENV;
    int jmp_ret = 0;
    SV * volatile ret_copy = NULL;
    volatile bool ret_pinned = FALSE;
    SV * volatile iter_mut_sv = NULL;
    COP * volatile saved_cop = PL_curcop;
    SV *iter_svs[JIT_PERL_CALL_MAX_ARGS];
    U8 i;

    if (site->call_cop) {
        PL_curcop = site->call_cop;
    }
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

    JMPENV_PUSH(jmp_ret);
    if (jmp_ret == 0) {
        I32 flags = ((site->want_val == 2) ? G_ARRAY
                     : ((site->want_val == 1) ? G_SCALAR : (G_VOID | G_DISCARD)))
                    | (site->is_method ? G_METHOD : 0);
        I32 cnt = call_sv(site->dispatch_sv, flags);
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
            AV *av = (AV *)out_sv;
            if (av) {
                if ((SvFLAGS(av) & JIT_AV_WRITE_MASK) == JIT_AV_WRITE_EXPECT) {
                    if (cnt > 0) {
                        SV **base = PL_stack_sp - cnt + 1;
                        I32 k;
                        for (k = 0; k < cnt; k++) {
                            SV *item = base[k];
                            av_push(av, newSVsv(item ? item : &PL_sv_undef));
                        }
                        rpp_popfree_to(PL_stack_sp - cnt);
                    }
                }
                else {
                    MAGIC *mg = SvTIED_mg((SV *)av, PERL_MAGIC_tied);
                    if (mg) {
                        SV *obj = SvTIED_obj((SV *)av, mg);
                        SV **base = (cnt > 0) ? (PL_stack_sp - cnt + 1) : NULL;
                        I32 k;
                        SV **saved_items = NULL;
                        if (cnt > 0) {
                            Newx(saved_items, cnt, SV *);
                            SAVEFREEPV(saved_items);
                            for (k = 0; k < cnt; k++) {
                                saved_items[k] = sv_mortalcopy(base[k] ? base[k] : &PL_sv_undef);
                            }
                            rpp_popfree_to(PL_stack_sp - cnt);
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
                        if (SvREADONLY(av)) {
                            if (cnt > 0) {
                                rpp_popfree_to(PL_stack_sp - cnt);
                            }
                            Perl_croak_no_modify();
                        }
                        if (cnt > 0) {
                            SV **base = PL_stack_sp - cnt + 1;
                            I32 k;
                            for (k = 0; k < cnt; k++) {
                                SV *item = base[k];
                                av_push(av, newSVsv(item ? item : &PL_sv_undef));
                            }
                            rpp_popfree_to(PL_stack_sp - cnt);
                        }
                    }
                }
            }
            else if (cnt > 0) {
                rpp_popfree_to(PL_stack_sp - cnt);
            }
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

    if (jmp_ret != 0) {
        if (ret_pinned && ret_copy) {
            SvREFCNT_dec(ret_copy);
        }
        if (iter_mut_sv) {
            SvREFCNT_dec(iter_mut_sv);
        }
        /* Perl's die_unwind/dounwind already unwound savestack (including our
         * ENTER/SAVETMPS and SAVEFREESV(ret_copy)), tmps, stack, markstack,
         * curcop, and curpm to the enclosing JMPENV. */
        return (I32)jmp_ret;
    }

    PL_curcop = saved_cop;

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
