#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <math.h>
#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_runtime.h"
#include "jit_ir.h"
#include "jit_ir_sv.h"
#include "jit_sub_common.h"
#include "jit_codegen_ir.h"
#include "jit_mapgrep.h"

#include "ir.h"
#include "ir_builder.h"

#define MG_IR_FLAGS \
    (IR_FUNCTION | IR_USE_FRAME_POINTER | IR_OPT_FOLDING | IR_OPT_CFG | IR_OPT_CODEGEN)

#ifdef MULTIPLICITY
#  define MG_PL_ADDR(thx, field) \
       ir_ADD_OFFSET((thx), (intptr_t)JIT_PL_FIELD_OFFSET(field))
#else
#  define MG_PL_ADDR(thx, field) \
       ir_CONST_ADDR(&PL_##field)
#endif

#define MG_MAX_OPS     64
#define MG_MAX_BLOCKS  24
#define MG_MAX_PREDS   16
#define MG_MAX_STACK   16
#define MG_MAX_CALLS   8
#define MG_MAX_MDEREF  16
#define MG_MAX_ISA     8
#define MG_INLINE_IN   64

typedef struct {
    OP      *op;
    bool     is_defer;
    bool     is_exists;
    U8       num_steps;
    struct {
        JitSubMdStepKind kind;
        bool             is_const_idx;
        bool             root_is_defsv;
        PADOFFSET        root_padix;
        PADOFFSET        idx_padix;
        IV               av_const_idx;
        SV              *key_sv;
    } steps[JIT_SUB_MDEREF_MAX_STEPS];
} MgMderef;

typedef struct {
    OP  *entersub_op;
    SV  *dispatch_sv;
    CV  *callee_cv;
    OP  *callee_first_op;
    COP *call_cop;
    U8   want_val;
    bool is_method;
} MgCall;

typedef struct {
    OP    *leader_op;
    U16    num_preds;
    U16    preds[MG_MAX_PREDS];
    U8     num_succs;
    U16    succ[2];
    bool   has_in_val;
    U8     in_val_type;
    U8     in_mark_sp;
    U8     in_mark_base[4];
    bool   mark_set;
    U8     num_out;
    I32    out_target[2];
    ir_ref out_end[2];
    ir_ref out_val[2];
    U8     out_val_type[2];
} MgBlock;

typedef struct {
    ir_ref ref;
    U8     type; /* JT_I64, JT_F64, JT_BOOL, JT_SV */
    bool   is_alias_sv;
} MgVal;

typedef struct {
    OP       *start_op;
    OP       *while_op;
    OP       *body_start;
    OP       *exit_op;
    bool      is_map;
    U8        want;        /* OPf_WANT_VOID, OPf_WANT_SCALAR, OPf_WANT_LIST */
    bool      has_callouts;
    bool      has_tail_call;

    OP       *ops[MG_MAX_OPS];
    U16       num_ops;

    MgBlock   blocks[MG_MAX_BLOCKS];
    U16       num_blocks;

    MgMderef  mderefs[MG_MAX_MDEREF];
    U16       num_mderefs;

    MgCall    calls[MG_MAX_CALLS];
    U16       num_calls;

    OP       *isa_ops[MG_MAX_ISA];
    U16       num_isas;
} MgCtx;

/* Runtime state allocated on the JIT function's stack frame for callout map/grep */
typedef struct {
    SV     **in_svs;
    SSize_t  cnt;
    AV      *out_av;
    SV      *saved_defsv;
    SV      *inline_buf[MG_INLINE_IN];
    bool     heap_in;
    bool     active_defsv;
} MgRunState;

/* -------------------------------------------------------------------------
 * Runtime C helpers for native map / grep execution, exit, deopt, and throw
 * ------------------------------------------------------------------------- */

static AV *
jit_mg_new_out_av(pTHX_ SSize_t reserve)
{
    AV *av = newAV();
    if (reserve > 0) {
        av_extend(av, reserve - 1);
    }
    return av;
}

static bool
jit_mg_hv_fetch_dyn(pTHX_ HV *hv, SV *ksv, bool is_exists, SV **out_sv)
{
    HE *he;
    if (UNLIKELY(!hv || !ksv || SvGMAGICAL(ksv) || SvROK(ksv))) {
        return FALSE;
    }
    if (is_exists) {
        *out_sv = hv_exists_ent(hv, ksv, 0) ? &PL_sv_yes : &PL_sv_no;
        return TRUE;
    }
    he = hv_fetch_ent(hv, ksv, 0, 0);
    if (he) {
        SV *val = HeVAL(he);
        *out_sv = (val && val != &PL_sv_placeholder) ? val : &PL_sv_undef;
    }
    else {
        *out_sv = &PL_sv_undef;
    }
    return TRUE;
}

static void
jit_mg_push_iv(pTHX_ AV *av, IV val)
{
    av_push(av, newSViv(val));
}

static void
jit_mg_push_nv(pTHX_ AV *av, NV val)
{
    av_push(av, newSVnv(val));
}

static void
jit_mg_push_bool(pTHX_ AV *av, bool val)
{
    SV *s = val ? &PL_sv_yes : &PL_sv_no;
    av_push(av, SvREFCNT_inc_simple_NN(s));
}

static void
jit_mg_push_sv_alias(pTHX_ AV *av, SV *sv)
{
    SV *s = sv ? sv : &PL_sv_undef;
    av_push(av, SvREFCNT_inc_simple_NN(s));
}

static void
jit_mg_push_sv_callout(pTHX_ AV *av, SV *sv)
{
    SV *s = sv ? sv : &PL_sv_undef;
    if (SvTEMP(s) && !SvMAGICAL(s)) {
        av_push(av, SvREFCNT_inc_simple_NN(s));
    }
    else {
        av_push(av, newSVsv(s));
    }
}

static void
jit_mg_push_av_to_stack(pTHX_ AV *out_av)
{
    SSize_t n = out_av ? (AvFILLp(out_av) + 1) : 0;
    if (n > 0) {
        SV **arr = AvARRAY(out_av);
        SSize_t k;
        rpp_extend(n);
        for (k = 0; k < n; k++) {
            SV *s = arr[k] ? arr[k] : &PL_sv_undef;
            rpp_push_1(s);
        }
    }
    if (out_av) {
#ifdef PERL_RC_STACK
        SvREFCNT_dec_NN((SV *)out_av);
#else
        sv_2mortal((SV *)out_av);
#endif
    }
}

static OP *
jit_mg_finish_pure(pTHX_ I32 mark, U8 want, IV out_cnt, AV *out_av, OP *exit_op)
{
    PL_markstack_ptr--;
    rpp_popfree_to(PL_stack_base + mark);
    if (want == OPf_WANT_SCALAR) {
        if (out_av) {
            SvREFCNT_dec_NN((SV *)out_av);
        }
        rpp_extend(1);
        rpp_push_1(sv_2mortal(newSViv(out_cnt)));
    }
    else if (want == OPf_WANT_LIST) {
        jit_mg_push_av_to_stack(aTHX_ out_av);
    }
    else if (out_av) {
        SvREFCNT_dec_NN((SV *)out_av);
    }
    return exit_op;
}

static OP *
jit_mg_abort_pure(pTHX_ AV *out_av, JitRegion *reg)
{
    if (out_av) {
        SvREFCNT_dec_NN((SV *)out_av);
    }
    return jit_entry_bailout(aTHX_ reg);
}

static bool
jit_mg_enter_callout(pTHX_ MgRunState *st, I32 mark, SSize_t cnt, bool want_av, bool is_map)
{
    SSize_t i;
    SV **base;
    st->cnt          = cnt;
    st->out_av       = NULL;
    st->saved_defsv  = NULL;
    st->heap_in      = FALSE;
    st->active_defsv = FALSE;

    if (UNLIKELY(PL_dirty)) {
        return FALSE;
    }
    if (cnt <= 0) {
        st->in_svs = st->inline_buf;
        return TRUE;
    }
    if (cnt <= MG_INLINE_IN) {
        st->in_svs = st->inline_buf;
    }
    else {
        Newx(st->in_svs, cnt, SV *);
        if (!st->in_svs) {
            return FALSE;
        }
        st->heap_in = TRUE;
    }
    base = PL_stack_base + mark + 1;
    for (i = 0; i < cnt; i++) {
        SV *s = base[i] ? base[i] : &PL_sv_undef;
        SvREFCNT_inc_simple_void_NN(s);
        st->in_svs[i] = s;
    }
    PL_markstack_ptr--;
    rpp_popfree_to(PL_stack_base + mark);

    if (want_av) {
        st->out_av = newAV();
        if (is_map && cnt > 0) {
            av_extend(st->out_av, cnt - 1);
        }
    }
    st->saved_defsv  = GvSV(PL_defgv);
    GvSV(PL_defgv)   = NULL;
    st->active_defsv = TRUE;
    return TRUE;
}

static void
jit_mg_set_defsv(pTHX_ SV *elem)
{
    SV *old = GvSV(PL_defgv);
    SV *s   = elem ? elem : &PL_sv_undef;
    GvSV(PL_defgv) = SvREFCNT_inc_simple_NN(s);
    if (old) {
        SvREFCNT_dec_NN(old);
    }
}

static void
jit_mg_cleanup_callout_state(pTHX_ MgRunState *st, bool free_out_av)
{
    SSize_t i;
    if (st->active_defsv) {
        SV *cur = GvSV(PL_defgv);
        GvSV(PL_defgv) = st->saved_defsv;
        st->active_defsv = FALSE;
        if (cur) {
            SvREFCNT_dec_NN(cur);
        }
    }
    for (i = 0; i < st->cnt; i++) {
        if (st->in_svs[i]) {
            SvREFCNT_dec_NN(st->in_svs[i]);
            st->in_svs[i] = NULL;
        }
    }
    if (st->heap_in && st->in_svs) {
        Safefree(st->in_svs);
        st->in_svs  = NULL;
        st->heap_in = FALSE;
    }
    if (free_out_av && st->out_av) {
        SvREFCNT_dec_NN((SV *)st->out_av);
        st->out_av = NULL;
    }
}

static OP *
jit_mg_finish_callout(pTHX_ MgRunState *st, U8 want, IV out_cnt, OP *exit_op)
{
    AV *out_av = st->out_av;
    st->out_av = NULL;
    jit_mg_cleanup_callout_state(aTHX_ st, FALSE);
    if (want == OPf_WANT_SCALAR) {
        if (out_av) {
            SvREFCNT_dec_NN((SV *)out_av);
        }
        rpp_extend(1);
        rpp_push_1(sv_2mortal(newSViv(out_cnt)));
    }
    else if (want == OPf_WANT_LIST) {
        jit_mg_push_av_to_stack(aTHX_ out_av);
    }
    else if (out_av) {
        SvREFCNT_dec_NN((SV *)out_av);
    }
    return exit_op;
}

static OP *
jit_mg_unwind_throw(pTHX_ MgRunState *st, I32 jr)
{
    jit_mg_cleanup_callout_state(aTHX_ st, TRUE);
    JMPENV_JUMP((int)jr);
    NOT_REACHED;
    return NULL;
}

static OP *
jit_mg_deopt_tail(pTHX_ MgRunState *st, JitRegion *reg, SSize_t cur_idx,
                  U8 want, IV out_cnt)
{
    dJMPENV;
    int jr = 0;
    volatile SSize_t tail_base;
    volatile I32 saved_cxix = cxstack_ix;
    OP * volatile exit_op   = reg->exit_op;
    OP * volatile last_op   = NULL;

    /* Record mid-deopt and adaptively disable if map/grep deopts repeatedly */
    jit_runtime_record_mapgrep_deopt(aTHX_ reg);

    /* Restore $_ before running Perl's native mapstart/grepstart on the tail */
    if (st->active_defsv) {
        SV *cur = GvSV(PL_defgv);
        GvSV(PL_defgv) = st->saved_defsv;
        st->active_defsv = FALSE;
        if (cur) {
            SvREFCNT_dec_NN(cur);
        }
    }

    tail_base = PL_stack_sp - PL_stack_base;
    JMPENV_PUSH(jr);
    if (jr == 0) {
        SSize_t j;
        CATCH_SET(TRUE);
        PUSHMARK(PL_stack_sp);
        if (cur_idx < st->cnt) {
            rpp_extend(st->cnt - cur_idx);
            for (j = cur_idx; j < st->cnt; j++) {
                rpp_push_1(st->in_svs[j]);
            }
        }
        PL_op = reg->entry_op;
        PL_op = reg->orig_ppaddr(aTHX);
        while (PL_op && PL_op != exit_op) {
            if (UNLIKELY(cxstack_ix < saved_cxix)) {
                last_op = PL_op;
                break;
            }
            PL_op = PL_op->op_ppaddr(aTHX);
        }
    }
    JMPENV_POP;

    if (jr != 0) {
        jit_mg_cleanup_callout_state(aTHX_ st, TRUE);
        JMPENV_JUMP(jr);
    }
    if (last_op != NULL) {
        jit_mg_cleanup_callout_state(aTHX_ st, TRUE);
        return last_op;
    }

    if (want == OPf_WANT_SCALAR) {
        IV tail_cnt = 0;
        if (PL_stack_sp > PL_stack_base + tail_base) {
            SV *top = *PL_stack_sp;
            tail_cnt = top ? SvIV(top) : 0;
            rpp_popfree_to(PL_stack_base + tail_base);
        }
        return jit_mg_finish_callout(aTHX_ st, want, out_cnt + tail_cnt, exit_op);
    }
    if (want == OPf_WANT_LIST) {
        SSize_t cur_sp = PL_stack_sp - PL_stack_base;
        SSize_t k;
        if (!st->out_av) {
            st->out_av = newAV();
        }
        for (k = tail_base + 1; k <= cur_sp; k++) {
            SV *s = PL_stack_base[k];
            av_push(st->out_av, SvREFCNT_inc_simple_NN(s ? s : &PL_sv_undef));
        }
        rpp_popfree_to(PL_stack_base + tail_base);
        return jit_mg_finish_callout(aTHX_ st, want, 0, exit_op);
    }
    rpp_popfree_to(PL_stack_base + tail_base);
    return jit_mg_finish_callout(aTHX_ st, want, 0, exit_op);
}

static IV
jit_mg_scalar_tail_drain(pTHX_ AV *tmp_av)
{
    IV n = tmp_av ? (IV)(AvFILLp(tmp_av) + 1) : 0;
    if (tmp_av && n > 0) {
        av_clear(tmp_av);
    }
    return n;
}

/* -------------------------------------------------------------------------
 * Discovery & CFG validation for map / grep body
 * ------------------------------------------------------------------------- */

static bool
mg_has_op(const MgCtx *mc, const OP *op)
{
    U16 i;
    for (i = 0; i < mc->num_ops; i++) {
        if (mc->ops[i] == op) return TRUE;
    }
    return FALSE;
}

static I32
mg_find_block(const MgCtx *mc, const OP *op)
{
    U16 i;
    for (i = 0; i < mc->num_blocks; i++) {
        if (mc->blocks[i].leader_op == op) return (I32)i;
    }
    return -1;
}

static I32
mg_add_block(MgCtx *mc, OP *leader)
{
    I32 idx = mg_find_block(mc, leader);
    if (idx >= 0) return idx;
    if (mc->num_blocks >= MG_MAX_BLOCKS) return -1;
    idx = (I32)mc->num_blocks++;
    memset(&mc->blocks[idx], 0, sizeof(MgBlock));
    mc->blocks[idx].leader_op = leader;
    return idx;
}

static bool
mg_add_edge(MgCtx *mc, U16 from, U16 to)
{
    MgBlock *bf = &mc->blocks[from];
    MgBlock *bt = &mc->blocks[to];
    U16 i;
    if (bf->num_succs >= 2) return FALSE;
    bf->succ[bf->num_succs++] = to;
    for (i = 0; i < bt->num_preds; i++) {
        if (bt->preds[i] == from) return TRUE;
    }
    if (bt->num_preds >= MG_MAX_PREDS) return FALSE;
    bt->preds[bt->num_preds++] = from;
    return TRUE;
}

static bool
mg_decode_multideref(pTHX_ const OP *op, MgMderef *plan)
{
    UNOP_AUX_item *items;
    UV actions;

    if (!op || op->op_type != OP_MULTIDEREF || !plan) return FALSE;
    if (op->op_private & (OPpLVAL_INTRO | OPpMULTIDEREF_DELETE)) return FALSE;
    if ((op->op_flags & OPf_MOD) && !(op->op_private & OPpLVAL_DEFER)) {
        return FALSE; /* read-only (or LVDEFER call arg) only */
    }
    if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR) {
        return FALSE;
    }

    items = cUNOP_AUXx((OP *)op)->op_aux;
    if (!items) return FALSE;
    actions = items->uv;
    memset(plan, 0, sizeof(*plan));
    plan->op        = (OP *)op;
    plan->is_defer  = (op->op_private & OPpLVAL_DEFER) ? TRUE : FALSE;
    plan->is_exists = (op->op_private & OPpMULTIDEREF_EXISTS) ? TRUE : FALSE;
    if (plan->is_exists && plan->is_defer) return FALSE;

    while (1) {
        UV act = actions & MDEREF_ACTION_MASK;
        UV idx_kind = actions & MDEREF_INDEX_MASK;
        bool is_hv = FALSE;
        U8 s_i;

        if (act == MDEREF_reload) {
            actions = (++items)->uv;
            continue;
        }
        if (plan->num_steps >= JIT_SUB_MDEREF_MAX_STEPS) return FALSE;
        s_i = plan->num_steps;
        memset(&plan->steps[s_i], 0, sizeof(plan->steps[s_i]));

        switch (act) {
        case MDEREF_HV_gvsv_vivify_rv2hv_helem: {
            SV *gsv;
            if (s_i != 0) return FALSE;
            gsv = UNOP_AUX_item_sv(++items);
            if (gsv != (SV *)PL_defgv) return FALSE;
            plan->steps[s_i].kind          = JIT_SMD_RV_HV;
            plan->steps[s_i].root_is_defsv = TRUE;
            is_hv = TRUE;
            break;
        }
        case MDEREF_AV_gvsv_vivify_rv2av_aelem: {
            SV *gsv;
            if (s_i != 0) return FALSE;
            gsv = UNOP_AUX_item_sv(++items);
            if (gsv != (SV *)PL_defgv) return FALSE;
            plan->steps[s_i].kind          = JIT_SMD_RV_AV;
            plan->steps[s_i].root_is_defsv = TRUE;
            break;
        }
        case MDEREF_HV_padsv_vivify_rv2hv_helem:
            if (s_i != 0) return FALSE;
            plan->steps[s_i].kind       = JIT_SMD_RV_HV;
            plan->steps[s_i].root_padix = (++items)->pad_offset;
            if (plan->steps[s_i].root_padix == 0) return FALSE;
            is_hv = TRUE;
            break;
        case MDEREF_HV_padhv_helem:
            if (s_i != 0) return FALSE;
            plan->steps[s_i].kind       = JIT_SMD_PAD_HV;
            plan->steps[s_i].root_padix = (++items)->pad_offset;
            if (plan->steps[s_i].root_padix == 0) return FALSE;
            is_hv = TRUE;
            break;
        case MDEREF_HV_vivify_rv2hv_helem:
            if (s_i == 0) return FALSE;
            plan->steps[s_i].kind = JIT_SMD_RV_HV;
            is_hv = TRUE;
            break;
        case MDEREF_AV_padsv_vivify_rv2av_aelem:
            if (s_i != 0) return FALSE;
            plan->steps[s_i].kind       = JIT_SMD_RV_AV;
            plan->steps[s_i].root_padix = (++items)->pad_offset;
            if (plan->steps[s_i].root_padix == 0) return FALSE;
            break;
        case MDEREF_AV_padav_aelem:
            if (s_i != 0) return FALSE;
            plan->steps[s_i].kind       = JIT_SMD_PAD_AV;
            plan->steps[s_i].root_padix = (++items)->pad_offset;
            if (plan->steps[s_i].root_padix == 0) return FALSE;
            break;
        case MDEREF_AV_vivify_rv2av_aelem:
            if (s_i == 0) return FALSE;
            plan->steps[s_i].kind = JIT_SMD_RV_AV;
            break;
        default:
            return FALSE;
        }

        switch (idx_kind) {
        case MDEREF_INDEX_const:
            plan->steps[s_i].is_const_idx = TRUE;
            if (is_hv) {
                SV *ksv = UNOP_AUX_item_sv(++items);
                if (!ksv || !SvIsCOW_shared_hash(ksv) || SvUTF8(ksv)) return FALSE;
                plan->steps[s_i].key_sv = ksv;
            }
            else {
                IV idx = (++items)->iv;
                if (idx < 0) return FALSE;
                plan->steps[s_i].av_const_idx = idx;
            }
            break;
        case MDEREF_INDEX_padsv:
            plan->steps[s_i].is_const_idx = FALSE;
            plan->steps[s_i].idx_padix    = (++items)->pad_offset;
            if (plan->steps[s_i].idx_padix == 0) return FALSE;
            break;
        default:
            return FALSE;
        }

        plan->num_steps++;
        if (actions & MDEREF_FLAG_last) break;
        actions >>= MDEREF_SHIFT;
    }

    if (plan->num_steps == 0) return FALSE;
    if (plan->is_exists) {
        JitSubMdStepKind lk = plan->steps[plan->num_steps - 1].kind;
        if (lk != JIT_SMD_RV_HV && lk != JIT_SMD_PAD_HV) return FALSE;
    }
    return TRUE;
}

static I32
jit_mg_sv_truthy_catch(pTHX_ SV *sv, I32 *out_jr)
{
    dJMPENV;
    int jr = 0;
    volatile I32 res = 0;
    *out_jr = 0;
    if (!sv) {
        return 0;
    }
    JMPENV_PUSH(jr);
    if (jr == 0) {
        CATCH_SET(TRUE);
        res = SvTRUE(sv) ? 1 : 0;
    }
    JMPENV_POP;
    if (jr != 0) {
        *out_jr = (I32)jr;
        return -1;
    }
    return res;
}

static bool
mg_discover_from(pTHX_ MgCtx *mc, OP *op, COP *cur_cop, U16 depth, bool seen_callout)
{
    if (depth > 24) return FALSE;
    while (op) {
        OPCODE t;
        if (op == mc->while_op) {
            return TRUE;
        }
        if (mg_has_op(mc, op)) {
            return TRUE;
        }
        if (mc->num_ops >= MG_MAX_OPS) {
            return FALSE;
        }
        t = op->op_type;
        if (t == OP_ENTER) {
            if (op != mc->body_start || seen_callout) return FALSE;
            mc->ops[mc->num_ops++] = op;
            op = op->op_next;
            continue;
        }
        if (t == OP_LEAVE) {
            if (op->op_next != mc->while_op) return FALSE;
            mc->ops[mc->num_ops++] = op;
            op = op->op_next;
            continue;
        }
        if (t == OP_NEXTSTATE) {
            if (seen_callout) return FALSE;
            if (CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE | HINT_INTEGER)) {
                return FALSE;
            }
            cur_cop = (COP *)op;
            mc->ops[mc->num_ops++] = op;
            op = op->op_next;
            continue;
        }
        if (t == OP_NULL) {
            mc->ops[mc->num_ops++] = op;
            op = op->op_next;
            continue;
        }
        if (seen_callout) {
            /* Once an OP_ENTERSUB callout has executed in the current iteration,
             * only infallible post-callout ops (OP_NOT -> grepwhile) are permitted
             * so jit_mg_deopt_tail can never re-execute a side effect. */
            if (t == OP_NOT && !(op->op_flags & OPf_MOD) && !mc->is_map) {
                mc->ops[mc->num_ops++] = op;
                op = op->op_next;
                continue;
            }
            return FALSE;
        }
        if (t == OP_AND || t == OP_OR || t == OP_DOR || t == OP_COND_EXPR) {
            OP *oth = cLOGOPx(op)->op_other;
            OP *nxt = op->op_next;
            if (!oth || !nxt) return FALSE;
            mc->ops[mc->num_ops++] = op;
            if (!mg_discover_from(aTHX_ mc, oth, cur_cop, (U16)(depth + 1), FALSE)) return FALSE;
            if (!mg_discover_from(aTHX_ mc, nxt, cur_cop, (U16)(depth + 1), FALSE)) return FALSE;
            return TRUE;
        }

        switch (t) {
        case OP_PUSHMARK:
        case OP_LIST:
            mc->ops[mc->num_ops++] = op;
            op = op->op_next;
            continue;

        case OP_GVSV:
            if ((op->op_flags & OPf_MOD) && !(op->op_private & OPpLVAL_DEFER)) return FALSE;
            if (cGVOPx_gv(op) != PL_defgv) return FALSE;
            break;

        case OP_CONST: {
            JitType ct;
            if (!jit_sub_const_info(aTHX_ op, &ct, NULL, NULL, NULL)) return FALSE;
            break;
        }

        case OP_PADSV:
            if (op->op_targ == 0 || (op->op_private & OPpLVAL_INTRO)) return FALSE;
            if ((op->op_flags & OPf_MOD) && !(op->op_private & OPpLVAL_DEFER)) return FALSE;
            break;

        case OP_MULTIDEREF:
            if (mc->num_mderefs >= MG_MAX_MDEREF) return FALSE;
            if (!mg_decode_multideref(aTHX_ op, &mc->mderefs[mc->num_mderefs])) {
                return FALSE;
            }
            mc->num_mderefs++;
            break;

        case OP_METHOD_NAMED:
        case OP_GV: {
            OP *es = op->op_next;
            OP *after_es;
            bool is_meth = (t == OP_METHOD_NAMED);
            SV *dsv;
            CV *ccv = NULL;
            OP *cfirst = NULL;
            U8 cw;
            if (!es || es->op_type != OP_ENTERSUB
                || !(es->op_flags & OPf_STACKED) || (es->op_flags & OPf_MOD)) {
                return FALSE;
            }
            if (es->op_private & OPpENTERSUB_AMPER) return FALSE;
            if (mc->num_calls >= MG_MAX_CALLS) return FALSE;
            if (is_meth) {
                dsv = cMETHOPx_meth(op);
                if (!dsv || !SvPOK(dsv)) return FALSE;
            }
            else {
                dsv = (SV *)cGVOPx_gv(op);
                if (!dsv) return FALSE;
                if (isGV(dsv)) {
                    if (GvGP((GV *)dsv)) ccv = GvCVu((GV *)dsv);
                }
                else if (SvROK(dsv) && SvTYPE(SvRV(dsv)) == SVt_PVCV) {
                    ccv = (CV *)SvRV(dsv);
                }
                else {
                    return FALSE;
                }
                cfirst = ccv ? jit_cv_first_op(ccv) : NULL;
            }
            after_es = es->op_next;
            while (after_es && (after_es->op_type == OP_NULL || after_es->op_type == OP_LEAVE)) {
                after_es = after_es->op_next;
            }
            if ((es->op_flags & OPf_WANT) == OPf_WANT_LIST) {
                if (!mc->is_map || after_es != mc->while_op) return FALSE;
                cw = 2; /* G_LIST into out_av */
                mc->has_tail_call = TRUE;
            }
            else if ((es->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                cw = 1;
            }
            else {
                return FALSE;
            }
            mc->calls[mc->num_calls].entersub_op     = es;
            mc->calls[mc->num_calls].dispatch_sv     = dsv;
            mc->calls[mc->num_calls].callee_cv       = ccv;
            mc->calls[mc->num_calls].callee_first_op = cfirst;
            mc->calls[mc->num_calls].call_cop        = cur_cop;
            mc->calls[mc->num_calls].want_val        = cw;
            mc->calls[mc->num_calls].is_method       = is_meth;
            mc->num_calls++;
            mc->has_callouts = TRUE;
            seen_callout = TRUE;
            mc->ops[mc->num_ops++] = op;
            if (mc->num_ops >= MG_MAX_OPS) return FALSE;
            mc->ops[mc->num_ops++] = es;
            op = es->op_next;
            continue;
        }

        case OP_ADD:
        case OP_SUBTRACT:
        case OP_MULTIPLY:
        case OP_DIVIDE:
        case OP_MODULO:
        case OP_POW:
            if (op->op_flags & OPf_STACKED) return FALSE;
            break;

        case OP_NEGATE:
        case OP_SQRT:
        case OP_NOT:
        case OP_DEFINED:
        case OP_LENGTH:
        case OP_ORD:
        case OP_BLESSED:
        case OP_REFTYPE:
            if (op->op_flags & OPf_MOD) return FALSE;
            break;

        case OP_LT:
        case OP_LE:
        case OP_GT:
        case OP_GE:
        case OP_EQ:
        case OP_NE:
        case OP_SEQ:
        case OP_SNE:
            break;

        case OP_ISA:
            if (mc->num_isas >= MG_MAX_ISA) return FALSE;
            mc->isa_ops[mc->num_isas++] = op;
            break;

        default:
            return FALSE;
        }

        mc->ops[mc->num_ops++] = op;
        op = op->op_next;
    }
    return FALSE;
}

static bool
mg_build_cfg(MgCtx *mc, U16 *rpo_rev, U16 *rpo_cnt)
{
    U16 i, j;
    U16 indeg[MG_MAX_OPS];
    U8  num_succs[MG_MAX_BLOCKS];
    U16 succs[MG_MAX_BLOCKS][2];

    if (mg_add_block(mc, mc->body_start) < 0) return FALSE;
    for (i = 0; i < mc->num_ops; i++) {
        OP *op = mc->ops[i];
        if (op->op_type == OP_AND || op->op_type == OP_OR
            || op->op_type == OP_DOR || op->op_type == OP_COND_EXPR) {
            OP *oth = cLOGOPx(op)->op_other;
            OP *nxt = op->op_next;
            if (oth != mc->while_op && mg_add_block(mc, oth) < 0) return FALSE;
            if (nxt != mc->while_op && mg_add_block(mc, nxt) < 0) return FALSE;
        }
    }
    memset(indeg, 0, sizeof(indeg));
    for (i = 0; i < mc->num_ops; i++) {
        OP *op = mc->ops[i];
        OP *t1 = op->op_next;
        OP *t2 = NULL;
        if (op->op_type == OP_AND || op->op_type == OP_OR
            || op->op_type == OP_DOR || op->op_type == OP_COND_EXPR) {
            t2 = cLOGOPx(op)->op_other;
        }
        for (j = 0; j < mc->num_ops; j++) {
            if (mc->ops[j] == t1 || mc->ops[j] == t2) {
                indeg[j]++;
            }
        }
    }
    for (j = 0; j < mc->num_ops; j++) {
        if (indeg[j] >= 2) {
            if (mg_add_block(mc, mc->ops[j]) < 0) return FALSE;
        }
    }

    for (i = 0; i < mc->num_blocks; i++) {
        OP *op = mc->blocks[i].leader_op;
        while (op && op != mc->while_op) {
            OPCODE t = op->op_type;
            if (op != mc->blocks[i].leader_op) {
                I32 tb = mg_find_block(mc, op);
                if (tb >= 0) {
                    if (!mg_add_edge(mc, i, (U16)tb)) return FALSE;
                    break;
                }
            }
            if (t == OP_AND || t == OP_OR || t == OP_DOR || t == OP_COND_EXPR) {
                OP *oth = cLOGOPx(op)->op_other;
                OP *nxt = op->op_next;
                if (oth != mc->while_op) {
                    I32 bo = mg_find_block(mc, oth);
                    if (bo < 0 || !mg_add_edge(mc, i, (U16)bo)) return FALSE;
                }
                if (nxt != mc->while_op) {
                    I32 bn = mg_find_block(mc, nxt);
                    if (bn < 0 || !mg_add_edge(mc, i, (U16)bn)) return FALSE;
                }
                break;
            }
            op = op->op_next;
        }
    }

    for (i = 0; i < mc->num_blocks; i++) {
        num_succs[i] = mc->blocks[i].num_succs;
        succs[i][0]  = mc->blocks[i].succ[0];
        succs[i][1]  = mc->blocks[i].succ[1];
    }
    return jit_sub_cfg_verify_dag_rpo(mc->num_blocks, num_succs, succs,
                                      rpo_rev, rpo_cnt, NULL);
}

/* -------------------------------------------------------------------------
 * Code generation: MgCtx -> dstogov/ir -> machine code
 * ------------------------------------------------------------------------- */

typedef struct {
    ir_ctx  *ctx;
    ir_ref  *fail_list;
    ir_ref   idx_ref;
    ir_ref   out_cnt_ref;
    ir_ref  *fail_idx_slot;
    ir_ref  *fail_cnt_slot;
    bool     has_callouts;
} MgFailCtx;

static void
mg_emit_fail(ir_ctx *ctx, void *fctx_v)
{
    MgFailCtx *fc = (MgFailCtx *)fctx_v;
    if (fc->has_callouts) {
        ir_STORE(*fc->fail_idx_slot, fc->idx_ref);
        ir_STORE(*fc->fail_cnt_slot, fc->out_cnt_ref);
    }
    ir_END_list(*fc->fail_list);
}

static ir_ref
mg_unbox_i64(const JitSvEmit *se, MgVal v)
{
    ir_ctx *ctx = se->ctx;
    if (v.type == JT_I64) return v.ref;
    if (v.type == JT_SV)  return jit_sv_emit_unbox_iv(se, v.ref);
    if (v.type == JT_BOOL) return ir_ZEXT_I64(v.ref);
    return IR_UNUSED;
}

static ir_ref
mg_unbox_f64(const JitSvEmit *se, MgVal v)
{
    if (v.type == JT_F64) return v.ref;
    if (v.type == JT_I64) return jit_sv_emit_i64_to_f64_exact(se, v.ref);
    if (v.type == JT_SV)  return jit_sv_emit_unbox_nv(se, v.ref, TRUE, TRUE);
    return IR_UNUSED;
}

static ir_ref
mg_eval_truthy(const JitSvEmit *se, MgVal v)
{
    ir_ctx *ctx = se->ctx;
    if (v.type == JT_BOOL) return v.ref;
    if (v.type == JT_I64)  return ir_NE(v.ref, ir_CONST_I64(0));
    if (v.type == JT_F64)  return ir_NE(v.ref, ir_CONST_DOUBLE(0.0));
    return jit_sv_emit_truthy(se, v.ref);
}

static ir_ref
mg_eval_truthy_postcall(ir_ctx *ctx, ir_ref thx_ref, MgVal v,
                        ir_ref throw_jr_slot, ir_ref *throw_list)
{
    ir_ref rc, if_exc;
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    if (v.type == JT_BOOL) return v.ref;
    if (v.type == JT_I64)  return ir_NE(v.ref, ir_CONST_I64(0));
    if (v.type == JT_F64)  return ir_NE(v.ref, ir_CONST_DOUBLE(0.0));
#ifdef MULTIPLICITY
    rc = ir_CALL_3(IR_I32, ir_CONST_ADDR(jit_mg_sv_truthy_catch),
                   thx_ref, v.ref, throw_jr_slot);
#else
    rc = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_mg_sv_truthy_catch),
                   v.ref, throw_jr_slot);
#endif
    if_exc = ir_IF(ir_LT(rc, ir_CONST_I32(0)));
    ir_IF_TRUE_cold(if_exc);
    ir_END_list(*throw_list);
    ir_IF_FALSE(if_exc);
    return ir_NE(rc, ir_CONST_I32(0));
}

static ir_ref
mg_eval_defined(const JitSvEmit *se, MgVal v)
{
    ir_ctx *ctx = se->ctx;
    ir_ref rc, if_fail;
    if (v.type == JT_BOOL || v.type == JT_I64 || v.type == JT_F64) {
        return ir_CONST_BOOL(1);
    }
#ifdef MULTIPLICITY
    rc = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_sv_is_defined), se->thx_ref, v.ref);
#else
    rc = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_sv_is_defined), v.ref);
#endif
    if_fail = ir_IF(ir_LT(rc, ir_CONST_I32(0)));
    ir_IF_TRUE_cold(if_fail);
    se->emit_fail(ctx, se->fail_ctx);
    ir_IF_FALSE(if_fail);
    return ir_NE(rc, ir_CONST_I32(0));
}

static I32
mg_find_mderef(const MgCtx *mc, const OP *op)
{
    U16 i;
    for (i = 0; i < mc->num_mderefs; i++) {
        if (mc->mderefs[i].op == op) return (I32)i;
    }
    return -1;
}

static I32
mg_find_call(const MgCtx *mc, const OP *es)
{
    U16 i;
    for (i = 0; i < mc->num_calls; i++) {
        if (mc->calls[i].entersub_op == es) return (I32)i;
    }
    return -1;
}

static I32
mg_find_isa(const MgCtx *mc, const OP *op)
{
    U16 i;
    for (i = 0; i < mc->num_isas; i++) {
        if (mc->isa_ops[i] == op) return (I32)i;
    }
    return -1;
}

static bool
mg_propagate_marks(MgBlock *tbb, const int *mark_base, int mark_sp)
{
    int m;
    if (mark_sp < 0 || mark_sp > 4) return FALSE;
    if (tbb->mark_set) {
        if ((int)tbb->in_mark_sp != mark_sp) return FALSE;
        for (m = 0; m < mark_sp; m++) {
            if ((int)tbb->in_mark_base[m] != mark_base[m]) return FALSE;
        }
        return TRUE;
    }
    tbb->in_mark_sp = (U8)mark_sp;
    for (m = 0; m < mark_sp; m++) {
        tbb->in_mark_base[m] = (U8)mark_base[m];
    }
    tbb->mark_set = TRUE;
    return TRUE;
}

JitRegion *
jit_compile_mapgrep_entry(pTHX_ JitEntry *entry)
{
    MgCtx mc;
    U16 rpo_rev[MG_MAX_BLOCKS];
    U16 rpo_cnt = 0;
    OP *start_op = entry->entry_op;
    OP *while_op;
    JitRegion *reg = NULL;
    JitRejectInfo rej;
    ir_ctx ctx_s;
    ir_ctx *ctx = &ctx_s;
    ir_ref thx_ref = IR_UNUSED;
    ir_ref bail_list = IR_UNUSED;
    ir_ref fail_list = IR_UNUSED;
    ir_ref throw_list = IR_UNUSED;
    ir_ref throw_jr_slot = IR_UNUSED;
    ir_ref fail_idx_slot = IR_UNUSED;
    ir_ref fail_cnt_slot = IR_UNUSED;
    ir_ref state_slot = IR_UNUSED;
    ir_ref sret_slot = IR_UNUSED;
    ir_ref scratch_sv_slot, tmp_iv_slot;
    ir_ref mark_val, sp_base, sp_ptr, cnt_val;
    ir_ref out_av_ref = IR_UNUSED;
    ir_ref items_base_ref = IR_UNUSED;
    ir_ref curpad_ref;
    ir_ref loop_begin, idx_phi, cnt_phi;
    ir_ref iter_ends[MG_MAX_BLOCKS * 2];
    ir_ref iter_cnts[MG_MAX_BLOCKS * 2];
    U16 n_iter_done = 0;
    U16 i;
    int r_i;
    void *code_fn;
    bool want_av;
    bool is_pure;

    memset(&rej, 0, sizeof(rej));
    rej.stage  = "mapgrep";
    rej.reason = "mg_discover";
    rej.bad_op = start_op ? start_op->op_type : OP_NULL;
    if (PL_curcop) {
        rej.file = CopFILE(PL_curcop);
        rej.line = (I32)CopLINE(PL_curcop);
    }

    if (!start_op || (start_op->op_type != OP_MAPSTART && start_op->op_type != OP_GREPSTART)) {
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }
    while_op = start_op->op_next;
    if (!while_op
        || (start_op->op_type == OP_MAPSTART && while_op->op_type != OP_MAPWHILE)
        || (start_op->op_type == OP_GREPSTART && while_op->op_type != OP_GREPWHILE)) {
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }

    memset(&mc, 0, sizeof(mc));
    mc.start_op   = start_op;
    mc.while_op   = while_op;
    mc.body_start = cLOGOPx(while_op)->op_other;
    mc.exit_op    = while_op->op_next;
    mc.is_map     = (start_op->op_type == OP_MAPSTART) ? TRUE : FALSE;
    mc.want       = (U8)(while_op->op_flags & OPf_WANT);

    if (!mc.body_start || !mc.exit_op
        || (mc.want != OPf_WANT_VOID && mc.want != OPf_WANT_SCALAR && mc.want != OPf_WANT_LIST)) {
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }
    if (!mg_discover_from(aTHX_ &mc, mc.body_start, PL_curcop, 0, FALSE)
        || mc.num_ops == 0
        || !mg_build_cfg(&mc, rpo_rev, &rpo_cnt)
        || rpo_cnt == 0) {
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }

    reg = (JitRegion *)calloc(1, sizeof(JitRegion));
    if (!reg) return NULL;
    reg->refcnt      = 1;
    reg->sub_alive   = 1;
    reg->entry_op    = start_op;
    reg->orig_ppaddr = entry->orig_ppaddr;
    reg->exit_op     = mc.exit_op;

    if (mc.num_calls > 0) {
        reg->perl_call_sites = (JitPerlCallRuntime *)calloc(mc.num_calls,
                                                            sizeof(JitPerlCallRuntime));
        if (!reg->perl_call_sites) {
            jit_region_release(aTHX_ reg, TRUE);
            return NULL;
        }
        for (i = 0; i < mc.num_calls; i++) {
            JitPerlCallRuntime *rt = &reg->perl_call_sites[i];
            rt->dispatch_sv = mc.calls[i].dispatch_sv;
            rt->call_cop    = mc.calls[i].call_cop;
            rt->want_val    = mc.calls[i].want_val;
            rt->is_method   = mc.calls[i].is_method ? 1 : 0;
            if (!mc.calls[i].is_method && mc.calls[i].callee_first_op && mc.calls[i].callee_cv) {
                rt->sub_slot  = jit_sub_slot_get_or_create(aTHX_ mc.calls[i].callee_first_op,
                                                           mc.calls[i].callee_cv);
                rt->direct_cv = mc.calls[i].callee_cv;
            }
        }
        reg->num_perl_call_sites = mc.num_calls;
    }
    if (mc.num_isas > 0) {
        reg->isa_pics = (JitIsaPic *)calloc(mc.num_isas, sizeof(JitIsaPic));
        if (!reg->isa_pics) {
            jit_region_release(aTHX_ reg, TRUE);
            return NULL;
        }
        reg->num_isa_pics = mc.num_isas;
    }
    /* Pin dispatch_svs for callout sites */
    if (mc.num_calls > 0) {
        reg->pinned_svs = (SV **)calloc(mc.num_calls, sizeof(SV *));
        if (!reg->pinned_svs) {
            jit_region_release(aTHX_ reg, TRUE);
            return NULL;
        }
        for (i = 0; i < mc.num_calls; i++) {
            SV *dsv = mc.calls[i].dispatch_sv;
            if (dsv) {
                SvREFCNT_inc_simple_void_NN(dsv);
                reg->pinned_svs[reg->num_pinned_svs++] = dsv;
            }
        }
    }

    is_pure = !mc.has_callouts;
    want_av = (mc.want == OPf_WANT_LIST
               || (mc.is_map && mc.want == OPf_WANT_SCALAR && mc.has_tail_call))
              ? TRUE : FALSE;

    ir_init(ctx, MG_IR_FLAGS, 1024, 2048);
    ctx->mflags   = jit_codegen_cpu_mflags();
    ctx->ret_type = IR_ADDR;
    ir_START();
#ifdef MULTIPLICITY
    thx_ref = ir_PARAM(IR_ADDR, "thx", 1);
#endif
    scratch_sv_slot = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(SV *)));
    tmp_iv_slot     = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(IV)));
    if (!is_pure) {
        state_slot    = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(MgRunState)));
        sret_slot     = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(JitStatefulRet)));
        fail_idx_slot = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(I64)));
        fail_cnt_slot = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(I64)));
        throw_jr_slot = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(I32)));
    }

    /* 1. Entry runtime guards (perldb, signals, threads, taint, RC stack) */
    {
        ir_ref pd  = ir_LOAD_U32(MG_PL_ADDR(thx_ref, perldb));
        ir_ref dt  = ir_LOAD_U32(ir_CONST_ADDR(jit_runtime_disabled_threads_addr()));
        ir_ref sig = ir_LOAD_I32(MG_PL_ADDR(thx_ref, sig_pending));
        ir_ref bad = ir_OR_U32(ir_OR_U32(pd, dt), ir_BITCAST_U32(sig));
#ifndef NO_TAINT_SUPPORT
        ir_ref tnt = ir_ZEXT_U32(ir_LOAD_U8(MG_PL_ADDR(thx_ref, tainting)));
        bad = ir_OR_U32(bad, tnt);
#endif
        ir_ref if_bad = ir_IF(ir_NE(bad, ir_CONST_U32(0)));
        ir_IF_TRUE_cold(if_bad);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_bad);
    }
#ifdef PERL_RC_STACK
    {
        ir_ref cs  = ir_LOAD_A(MG_PL_ADDR(thx_ref, curstack));
        ir_ref csf = ir_LOAD_U32(ir_ADD_OFFSET(cs, (intptr_t)JIT_OFF_SV_FLAGS));
        ir_ref si  = ir_LOAD_A(MG_PL_ADDR(thx_ref, curstackinfo));
        ir_ref nrc = ir_LOAD_I32(ir_ADD_OFFSET(si, (intptr_t)JIT_OFF_SI_NONRC_BASE));
        ir_ref ok_rc = ir_AND_B(
            ir_NE(ir_AND_U32(csf, ir_CONST_U32(SVpav_REAL)), ir_CONST_U32(0)),
            ir_EQ(nrc, ir_CONST_I32(0)));
        ir_ref if_nrc = ir_IF(ir_EQ(ok_rc, ir_CONST_BOOL(0)));
        ir_IF_TRUE_cold(if_nrc);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_nrc);
    }
#endif

    /* 2. Read mark & input slice count: cnt = (PL_stack_sp - PL_stack_base) - *PL_markstack_ptr */
    {
        ir_ref mptr = ir_LOAD_A(MG_PL_ADDR(thx_ref, markstack_ptr));
        mark_val = ir_LOAD_I32(mptr);
        sp_base  = ir_LOAD_A(MG_PL_ADDR(thx_ref, stack_base));
        sp_ptr   = ir_LOAD_A(MG_PL_ADDR(thx_ref, stack_sp));
        cnt_val  = ir_SUB_I64(ir_SAR_I64(ir_SUB_I64(ir_BITCAST_I64(sp_ptr),
                                                    ir_BITCAST_I64(sp_base)),
                                         ir_CONST_I64(3)),
                              ir_SEXT_I64(mark_val));
        {
            ir_ref if_empty = ir_IF(ir_LE(cnt_val, ir_CONST_I64(0)));
            ir_IF_TRUE_cold(if_empty);
            {
                ir_ref ret_e;
#ifdef MULTIPLICITY
                ret_e = ir_CALL_6(IR_ADDR, ir_CONST_ADDR(jit_mg_finish_pure),
                                  thx_ref, mark_val, ir_CONST_U8(mc.want),
                                  ir_CONST_I64(0), ir_CONST_ADDR(NULL),
                                  ir_CONST_ADDR(mc.exit_op));
#else
                ret_e = ir_CALL_5(IR_ADDR, ir_CONST_ADDR(jit_mg_finish_pure),
                                  mark_val, ir_CONST_U8(mc.want),
                                  ir_CONST_I64(0), ir_CONST_ADDR(NULL),
                                  ir_CONST_ADDR(mc.exit_op));
#endif
                ir_RETURN(ret_e);
            }
            ir_IF_FALSE(if_empty);
        }
    }

    /* 3. Set up input base pointer and output AV */
    if (is_pure) {
        items_base_ref = ir_ADD_A(sp_base,
                             ir_SHL_A(ir_ADD_A(ir_SEXT_A(mark_val), ir_CONST_ADDR(1)),
                                      ir_CONST_ADDR(3)));
        if (want_av) {
            ir_ref resv = mc.is_map ? cnt_val : ir_CONST_I64(0);
#ifdef MULTIPLICITY
            out_av_ref = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_mg_new_out_av),
                                   thx_ref, resv);
#else
            out_av_ref = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_mg_new_out_av),
                                   resv);
#endif
        }
        else {
            out_av_ref = ir_CONST_ADDR(NULL);
        }
    }
    else {
        ir_ref ok_en, if_en_fail;
#ifdef MULTIPLICITY
        ok_en = ir_CALL_6(IR_BOOL, ir_CONST_ADDR(jit_mg_enter_callout),
                          thx_ref, state_slot, mark_val, cnt_val,
                          ir_CONST_BOOL(want_av ? 1 : 0),
                          ir_CONST_BOOL(mc.is_map ? 1 : 0));
#else
        ok_en = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_mg_enter_callout),
                          state_slot, mark_val, cnt_val,
                          ir_CONST_BOOL(want_av ? 1 : 0),
                          ir_CONST_BOOL(mc.is_map ? 1 : 0));
#endif
        if_en_fail = ir_IF(ir_EQ(ok_en, ir_CONST_BOOL(0)));
        ir_IF_TRUE_cold(if_en_fail);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_en_fail);
        items_base_ref = ir_LOAD_A(ir_ADD_OFFSET(state_slot, (intptr_t)offsetof(MgRunState, in_svs)));
        out_av_ref     = ir_LOAD_A(ir_ADD_OFFSET(state_slot, (intptr_t)offsetof(MgRunState, out_av)));
    }
    curpad_ref = ir_LOAD_A(MG_PL_ADDR(thx_ref, curpad));

    /* 4. Loop header: for (idx = 0; idx < cnt; idx++) */
    {
        ir_ref pre_end = ir_END();
        ir_ref if_more;
        ir_ref elem_raw, elem_sv;

        loop_begin = ir_LOOP_BEGIN(pre_end);
        idx_phi    = ir_PHI_2(IR_I64, ir_CONST_I64(0), IR_UNUSED);
        cnt_phi    = ir_PHI_2(IR_I64, ir_CONST_I64(0), IR_UNUSED);

        if_more = ir_IF(ir_LT(idx_phi, cnt_val));
        ir_IF_FALSE(if_more);
        {
            ir_ref ret_done;
            if (is_pure) {
#ifdef MULTIPLICITY
                ret_done = ir_CALL_6(IR_ADDR, ir_CONST_ADDR(jit_mg_finish_pure),
                                     thx_ref, mark_val, ir_CONST_U8(mc.want),
                                     cnt_phi, out_av_ref, ir_CONST_ADDR(mc.exit_op));
#else
                ret_done = ir_CALL_5(IR_ADDR, ir_CONST_ADDR(jit_mg_finish_pure),
                                     mark_val, ir_CONST_U8(mc.want),
                                     cnt_phi, out_av_ref, ir_CONST_ADDR(mc.exit_op));
#endif
            }
            else {
#ifdef MULTIPLICITY
                ret_done = ir_CALL_5(IR_ADDR, ir_CONST_ADDR(jit_mg_finish_callout),
                                     thx_ref, state_slot, ir_CONST_U8(mc.want),
                                     cnt_phi, ir_CONST_ADDR(mc.exit_op));
#else
                ret_done = ir_CALL_4(IR_ADDR, ir_CONST_ADDR(jit_mg_finish_callout),
                                     state_slot, ir_CONST_U8(mc.want),
                                     cnt_phi, ir_CONST_ADDR(mc.exit_op));
#endif
            }
            ir_RETURN(ret_done);
        }

        ir_IF_TRUE(if_more);
        /* Signal check per iteration */
        {
            ir_ref sig = ir_LOAD_I32(MG_PL_ADDR(thx_ref, sig_pending));
            ir_ref if_sig = ir_IF(ir_NE(sig, ir_CONST_I32(0)));
            ir_IF_TRUE_cold(if_sig);
            if (!is_pure) {
                ir_STORE(fail_idx_slot, idx_phi);
                ir_STORE(fail_cnt_slot, cnt_phi);
            }
            ir_END_list(fail_list);
            ir_IF_FALSE(if_sig);
        }

        elem_raw = ir_LOAD_A(ir_ADD_A(items_base_ref,
                                      ir_SHL_A(ir_BITCAST_A(idx_phi), ir_CONST_ADDR(3))));
        elem_sv  = ir_COND(IR_ADDR, ir_NE(elem_raw, ir_CONST_ADDR(NULL)),
                           elem_raw, MG_PL_ADDR(thx_ref, sv_undef));

        if (!is_pure) {
            /* Keep GvSV(PL_defgv) synced for any callee that reads $_ */
#ifdef MULTIPLICITY
            ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_set_defsv), thx_ref, elem_sv);
#else
            ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_mg_set_defsv), elem_sv);
#endif
        }

        /* 5. Lower body DAG blocks in topological RPO order */
        mc.blocks[0].mark_set = TRUE;
        for (r_i = (int)rpo_cnt - 1; r_i >= 0; r_i--) {
            U16 b = rpo_rev[r_i];
            MgBlock *bb = &mc.blocks[b];
            MgVal stk[MG_MAX_STACK];
            int sp = 0;
            int mark_base[4];
            int mark_sp = (int)bb->in_mark_sp;
            int mi;
            OP *op = bb->leader_op;
            bool terminated = FALSE;
            MgFailCtx fctx;
            JitSvEmit se;

            memset(stk, 0, sizeof(stk));
            for (mi = 0; mi < mark_sp && mi < 4; mi++) {
                mark_base[mi] = (int)bb->in_mark_base[mi];
            }

            fctx.ctx           = ctx;
            fctx.fail_list     = &fail_list;
            fctx.idx_ref       = idx_phi;
            fctx.out_cnt_ref   = cnt_phi;
            fctx.fail_idx_slot = &fail_idx_slot;
            fctx.fail_cnt_slot = &fail_cnt_slot;
            fctx.has_callouts  = !is_pure;

            se.ctx       = ctx;
            se.thx_ref   = thx_ref;
            se.emit_fail = mg_emit_fail;
            se.fail_ctx  = &fctx;

            if (b != 0) {
                ir_ref p_ends[MG_MAX_PREDS];
                ir_ref p_vals[MG_MAX_PREDS];
                U8     p_types[MG_MAX_PREDS];
                U16 np = 0, p;
                U8 mt = JT_VOID;
                for (p = 0; p < bb->num_preds; p++) {
                    U16 pid = bb->preds[p];
                    const MgBlock *pb = &mc.blocks[pid];
                    U8 e;
                    for (e = 0; e < pb->num_out; e++) {
                        if (pb->out_target[e] == (I32)b && pb->out_end[e] != IR_UNUSED) {
                            p_ends[np]  = pb->out_end[e];
                            p_vals[np]  = pb->out_val[e];
                            p_types[np] = (pb->out_val[e] != IR_UNUSED) ? pb->out_val_type[e] : JT_VOID;
                            if (pb->out_val[e] != IR_UNUSED) mt = pb->out_val_type[e];
                            np++;
                        }
                    }
                }
                if (np == 0) continue;
                ir_MERGE_N(np, p_ends);
                if (bb->has_in_val) {
                    U16 k;
                    ir_type itype;
                    for (k = 0; k < np; k++) {
                        if (p_vals[k] == IR_UNUSED || p_types[k] != mt) goto compile_fail;
                    }
                    itype = (mt == JT_I64) ? IR_I64
                          : (mt == JT_F64) ? IR_DOUBLE
                          : (mt == JT_BOOL) ? IR_BOOL : IR_ADDR;
                    stk[0].ref         = (np == 1) ? p_vals[0] : ir_PHI_N(itype, np, p_vals);
                    stk[0].type        = mt;
                    stk[0].is_alias_sv = (mt == JT_SV) ? TRUE : FALSE;
                    sp = 1;
                }
            }

            while (op && op != mc.while_op && !terminated) {
                OPCODE t;
                if (op != bb->leader_op) {
                    I32 tb = mg_find_block(&mc, op);
                    if (tb >= 0) {
                        MgBlock *tbb = &mc.blocks[tb];
                        if (sp > 1 || !mg_propagate_marks(tbb, mark_base, mark_sp)) goto compile_fail;
                        bb->out_target[0] = tb;
                        if (sp == 1) {
                            bb->out_val[0]      = stk[0].ref;
                            bb->out_val_type[0] = stk[0].type;
                            tbb->has_in_val     = TRUE;
                            tbb->in_val_type    = stk[0].type;
                        }
                        else {
                            bb->out_val[0]      = IR_UNUSED;
                            bb->out_val_type[0] = JT_VOID;
                        }
                        bb->out_end[0] = ir_END();
                        bb->num_out    = 1;
                        terminated     = TRUE;
                        break;
                    }
                }
                t = op->op_type;

                switch (t) {
                case OP_ENTER:
                case OP_LEAVE:
                case OP_NULL:
                    op = op->op_next;
                    break;
                case OP_NEXTSTATE:
                    sp      = 0;
                    mark_sp = 0;
                    op      = op->op_next;
                    break;
                case OP_PUSHMARK:
                    if (mark_sp >= 4) goto compile_fail;
                    mark_base[mark_sp++] = sp;
                    op = op->op_next;
                    break;
                case OP_LIST:
                    if (!mc.is_map || mark_sp < 1
                        || (op->op_flags & OPf_WANT) != OPf_WANT_LIST) {
                        goto compile_fail;
                    }
                    mark_sp--;
                    op = op->op_next;
                    break;

                case OP_GVSV:
                    if (sp >= MG_MAX_STACK) goto compile_fail;
                    stk[sp].ref         = elem_sv;
                    stk[sp].type        = JT_SV;
                    stk[sp].is_alias_sv = TRUE;
                    sp++;
                    op = op->op_next;
                    break;

                case OP_CONST: {
                    JitType ct;
                    I64 ci = 0;
                    double cf = 0.0;
                    SV *csv = NULL;
                    if (sp >= MG_MAX_STACK || !jit_sub_const_info(aTHX_ op, &ct, &ci, &cf, &csv)) {
                        goto compile_fail;
                    }
                    if (ct == JT_I64) {
                        stk[sp].ref = ir_CONST_I64(ci);
                    }
                    else if (ct == JT_F64) {
                        stk[sp].ref = ir_CONST_DOUBLE(cf);
                    }
                    else {
                        stk[sp].ref = ir_CONST_ADDR(csv);
                    }
                    stk[sp].type        = (U8)ct;
                    stk[sp].is_alias_sv = (ct == JT_SV) ? TRUE : FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_PADSV: {
                    ir_ref psv;
                    if (sp >= MG_MAX_STACK) goto compile_fail;
                    psv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                    (intptr_t)(op->op_targ * sizeof(SV *))));
                    stk[sp].ref         = psv;
                    stk[sp].type        = JT_SV;
                    stk[sp].is_alias_sv = TRUE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_MULTIDEREF: {
                    I32 midx = mg_find_mderef(&mc, op);
                    const MgMderef *mp;
                    ir_ref cur_sv = IR_UNUSED;
                    U8 s;
                    if (midx < 0 || sp >= MG_MAX_STACK) goto compile_fail;
                    mp = &mc.mderefs[midx];
                    for (s = 0; s < mp->num_steps; s++) {
                        bool is_last = (s == mp->num_steps - 1);
                        ir_ref cont_ref;
                        if (mp->steps[s].kind == JIT_SMD_PAD_HV || mp->steps[s].kind == JIT_SMD_PAD_AV) {
                            ir_ref c_sv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                            (intptr_t)(mp->steps[s].root_padix * sizeof(SV *))));
                            cont_ref = jit_sv_emit_pad_container(&se, c_sv,
                                           mp->steps[s].kind == JIT_SMD_PAD_HV);
                        }
                        else {
                            ir_ref r_sv;
                            if (s == 0) {
                                r_sv = mp->steps[s].root_is_defsv
                                     ? elem_sv
                                     : ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                           (intptr_t)(mp->steps[s].root_padix * sizeof(SV *))));
                            }
                            else {
                                r_sv = cur_sv;
                            }
                            cont_ref = jit_sv_emit_rv_to_container(&se, r_sv,
                                           mp->steps[s].kind == JIT_SMD_RV_HV, FALSE, FALSE);
                        }
                        if (mp->steps[s].kind == JIT_SMD_RV_HV || mp->steps[s].kind == JIT_SMD_PAD_HV) {
                            if (mp->steps[s].is_const_idx) {
                                cur_sv = jit_sv_emit_hv_fetch_const(&se, cont_ref,
                                             mp->steps[s].key_sv, scratch_sv_slot,
                                             (mp->is_exists && is_last));
                            }
                            else {
                                ir_ref ksv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                                 (intptr_t)(mp->steps[s].idx_padix * sizeof(SV *))));
                                ir_ref ok_h, if_hf, raw_sv;
#ifdef MULTIPLICITY
                                ok_h = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_mg_hv_fetch_dyn),
                                                 thx_ref, cont_ref, ksv,
                                                 ir_CONST_BOOL((mp->is_exists && is_last) ? 1 : 0),
                                                 scratch_sv_slot);
#else
                                ok_h = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_mg_hv_fetch_dyn),
                                                 cont_ref, ksv,
                                                 ir_CONST_BOOL((mp->is_exists && is_last) ? 1 : 0),
                                                 scratch_sv_slot);
#endif
                                if_hf = ir_IF(ir_EQ(ok_h, ir_CONST_BOOL(0)));
                                ir_IF_TRUE_cold(if_hf);
                                mg_emit_fail(ctx, &fctx);
                                ir_IF_FALSE(if_hf);
                                raw_sv = ir_LOAD_A(scratch_sv_slot);
                                cur_sv = (mp->is_exists && is_last)
                                       ? ir_EQ(raw_sv, ir_CONST_ADDR(&PL_sv_yes))
                                       : raw_sv;
                            }
                            if (mp->is_defer && is_last) {
                                ir_ref if_miss = ir_IF(ir_EQ(cur_sv, MG_PL_ADDR(thx_ref, sv_undef)));
                                ir_IF_TRUE_cold(if_miss);
                                mg_emit_fail(ctx, &fctx);
                                ir_IF_FALSE(if_miss);
                            }
                        }
                        else {
                            ir_ref idx_r;
                            if (mp->steps[s].is_const_idx) {
                                idx_r = ir_CONST_I64((I64)mp->steps[s].av_const_idx);
                            }
                            else {
                                ir_ref isv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                                 (intptr_t)(mp->steps[s].idx_padix * sizeof(SV *))));
                                idx_r = jit_sv_emit_unbox_iv(&se, isv);
                            }
                            cur_sv = jit_sv_emit_av_fetch(&se, cont_ref, idx_r,
                                         (mp->is_defer && is_last), FALSE);
                        }
                    }
                    stk[sp].ref         = cur_sv;
                    stk[sp].type        = mp->is_exists ? JT_BOOL : JT_SV;
                    stk[sp].is_alias_sv = mp->is_exists ? FALSE : TRUE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_METHOD_NAMED:
                case OP_GV: {
                    OP *es = op->op_next;
                    I32 cidx = mg_find_call(&mc, es);
                    int base, n_args, a;
                    ir_ref rc, if_exc;
                    if (cidx < 0 || mark_sp < 1) goto compile_fail;
                    base   = mark_base[--mark_sp];
                    n_args = sp - base;
                    if (n_args < 0 || n_args > JIT_STATEFUL_MAX_ARGS) goto compile_fail;
                    if (mc.calls[cidx].is_method && n_args < 1) goto compile_fail;
                    if (mc.calls[cidx].want_val == 2 && (base != 0 || mark_sp != 0)) {
                        goto compile_fail;
                    }

                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, sv)),
                             ir_CONST_ADDR(NULL));
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, push_av)),
                             (mc.calls[cidx].want_val == 2) ? out_av_ref : ir_CONST_ADDR(NULL));
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, want)),
                             ir_CONST_U8(mc.calls[cidx].want_val));
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, argc)),
                             ir_CONST_U8((U8)n_args));
                    for (a = 0; a < n_args; a++) {
                        MgVal av = stk[base + a];
                        ir_ref at_p = ir_ADD_OFFSET(sret_slot,
                                          (intptr_t)(offsetof(JitStatefulRet, arg_types) + a));
                        ir_ref ap   = ir_ADD_OFFSET(sret_slot,
                                          (intptr_t)(offsetof(JitStatefulRet, args)
                                                     + (size_t)a * sizeof(JitValue)));
                        if (av.type == JT_I64) {
                            ir_STORE(at_p, ir_CONST_U8(1));
                            ir_STORE(ap, av.ref);
                        }
                        else if (av.type == JT_F64) {
                            ir_STORE(at_p, ir_CONST_U8(2));
                            ir_STORE(ap, av.ref);
                        }
                        else if (av.type == JT_BOOL) {
                            ir_STORE(at_p, ir_CONST_U8(3));
                            ir_STORE(ap, ir_ZEXT_I64(av.ref));
                        }
                        else {
                            ir_STORE(at_p, ir_CONST_U8(4));
                            ir_STORE(ap, av.ref);
                        }
                    }
                    sp = base;
#ifdef MULTIPLICITY
                    rc = ir_CALL_3(IR_I32, ir_CONST_ADDR(jit_call_slot_narg_tail),
                                   thx_ref, ir_CONST_ADDR(&reg->perl_call_sites[cidx]),
                                   sret_slot);
#else
                    rc = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_call_slot_narg_tail),
                                   ir_CONST_ADDR(&reg->perl_call_sites[cidx]),
                                   sret_slot);
#endif
                    if_exc = ir_IF(ir_LT(rc, ir_CONST_I32(0)));
                    ir_IF_TRUE_cold(if_exc);
                    ir_STORE(throw_jr_slot, ir_NEG_I32(rc));
                    ir_END_list(throw_list);
                    ir_IF_FALSE(if_exc);

                    if (mc.calls[cidx].want_val == 2) {
                        /* Tail G_LIST call inside map { ... } */
                        ir_ref new_cnt = cnt_phi;
                        if (mc.want == OPf_WANT_LIST) {
                            ir_ref if_1 = ir_IF(ir_EQ(rc, ir_CONST_I32(1)));
                            ir_ref e1, e2;
                            ir_IF_TRUE(if_1);
                            {
                                ir_ref rsv = ir_LOAD_A(ir_ADD_OFFSET(sret_slot,
                                                 (intptr_t)offsetof(JitStatefulRet, sv)));
#ifdef MULTIPLICITY
                                ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_sv_callout),
                                          thx_ref, out_av_ref, rsv);
#else
                                ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_sv_callout),
                                          out_av_ref, rsv);
#endif
                            }
                            e1 = ir_END();
                            ir_IF_FALSE(if_1);
                            e2 = ir_END();
                            ir_MERGE_2(e1, e2);
                        }
                        else if (mc.want == OPf_WANT_SCALAR) {
                            ir_ref if_1 = ir_IF(ir_EQ(rc, ir_CONST_I32(1)));
                            ir_ref c_ends[3], c_vals[3];
                            ir_IF_TRUE(if_1);
                            c_vals[0] = ir_ADD_I64(cnt_phi, ir_CONST_I64(1));
                            c_ends[0] = ir_END();
                            ir_IF_FALSE(if_1);
                            {
                                ir_ref if_3 = ir_IF(ir_EQ(rc, ir_CONST_I32(3)));
                                ir_IF_TRUE(if_3);
                                {
                                    ir_ref dn;
#ifdef MULTIPLICITY
                                    dn = ir_CALL_2(IR_I64, ir_CONST_ADDR(jit_mg_scalar_tail_drain),
                                                   thx_ref, out_av_ref);
#else
                                    dn = ir_CALL_1(IR_I64, ir_CONST_ADDR(jit_mg_scalar_tail_drain),
                                                   out_av_ref);
#endif
                                    c_vals[1] = ir_ADD_I64(cnt_phi, dn);
                                    c_ends[1] = ir_END();
                                }
                                ir_IF_FALSE(if_3);
                                c_vals[2] = cnt_phi;
                                c_ends[2] = ir_END();
                            }
                            ir_MERGE_N(3, c_ends);
                            new_cnt = ir_PHI_N(IR_I64, 3, c_vals);
                        }
                        iter_cnts[n_iter_done] = new_cnt;
                        iter_ends[n_iter_done] = ir_END();
                        n_iter_done++;
                        terminated = TRUE;
                    }
                    else {
                        ir_ref rsv = ir_LOAD_A(ir_ADD_OFFSET(sret_slot,
                                         (intptr_t)offsetof(JitStatefulRet, sv)));
                        stk[sp].ref = ir_COND(IR_ADDR, ir_EQ(rc, ir_CONST_I32(1)),
                                              rsv, MG_PL_ADDR(thx_ref, sv_undef));
                        stk[sp].type        = JT_SV;
                        stk[sp].is_alias_sv = FALSE;
                        sp++;
                        op = es->op_next;
                    }
                    break;
                }

                case OP_ADD:
                case OP_SUBTRACT:
                case OP_MULTIPLY: {
                    MgVal a, bv;
                    if (sp < 2) goto compile_fail;
                    bv = stk[--sp];
                    a  = stk[--sp];
                    if (a.type == JT_F64 || bv.type == JT_F64) {
                        ir_ref fa = mg_unbox_f64(&se, a);
                        ir_ref fb = mg_unbox_f64(&se, bv);
                        if (fa == IR_UNUSED || fb == IR_UNUSED) goto compile_fail;
                        stk[sp].ref  = (t == OP_ADD) ? ir_ADD_D(fa, fb)
                                     : (t == OP_SUBTRACT) ? ir_SUB_D(fa, fb)
                                     : ir_MUL_D(fa, fb);
                        stk[sp].type = JT_F64;
                    }
                    else {
                        ir_ref ia = mg_unbox_i64(&se, a);
                        ir_ref ib = mg_unbox_i64(&se, bv);
                        ir_ref res, if_ovf;
                        if (ia == IR_UNUSED || ib == IR_UNUSED) goto compile_fail;
                        res = (t == OP_ADD) ? ir_ADD_OV_I64(ia, ib)
                            : (t == OP_SUBTRACT) ? ir_SUB_OV_I64(ia, ib)
                            : ir_MUL_OV_I64(ia, ib);
                        if_ovf = ir_IF(ir_OVERFLOW(res));
                        ir_IF_TRUE_cold(if_ovf);
                        mg_emit_fail(ctx, &fctx);
                        ir_IF_FALSE(if_ovf);
                        stk[sp].ref  = res;
                        stk[sp].type = JT_I64;
                    }
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_DIVIDE: {
                    MgVal a, bv;
                    ir_ref fa, fb, if_z;
                    if (sp < 2) goto compile_fail;
                    bv = stk[--sp];
                    a  = stk[--sp];
                    fa = mg_unbox_f64(&se, a);
                    fb = mg_unbox_f64(&se, bv);
                    if (fa == IR_UNUSED || fb == IR_UNUSED) goto compile_fail;
                    if_z = ir_IF(ir_EQ(fb, ir_CONST_DOUBLE(0.0)));
                    ir_IF_TRUE_cold(if_z);
                    mg_emit_fail(ctx, &fctx);
                    ir_IF_FALSE(if_z);
                    stk[sp].ref         = ir_DIV_D(fa, fb);
                    stk[sp].type        = JT_F64;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_MODULO: {
                    MgVal a, bv;
                    ir_ref ia, ib, if_bad;
                    if (sp < 2) goto compile_fail;
                    bv = stk[--sp];
                    a  = stk[--sp];
                    ia = mg_unbox_i64(&se, a);
                    ib = mg_unbox_i64(&se, bv);
                    if (ia == IR_UNUSED || ib == IR_UNUSED) goto compile_fail;
                    /* Non-negative operands with ib > 0 match Perl unsigned modulo exactly */
                    if_bad = ir_IF(ir_OR_B(ir_LT(ia, ir_CONST_I64(0)),
                                           ir_LE(ib, ir_CONST_I64(0))));
                    ir_IF_TRUE_cold(if_bad);
                    mg_emit_fail(ctx, &fctx);
                    ir_IF_FALSE(if_bad);
                    stk[sp].ref         = ir_MOD_I64(ia, ib);
                    stk[sp].type        = JT_I64;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_POW: {
                    MgVal a, bv;
                    ir_ref fa, fb;
                    if (sp < 2) goto compile_fail;
                    bv = stk[--sp];
                    a  = stk[--sp];
                    fa = mg_unbox_f64(&se, a);
                    fb = mg_unbox_f64(&se, bv);
                    if (fa == IR_UNUSED || fb == IR_UNUSED) goto compile_fail;
                    if (IR_IS_CONST_REF(fb) && ctx->ir_base[fb].val.d == 2.0) {
                        stk[sp].ref = ir_MUL_D(fa, fa);
                    }
                    else {
                        stk[sp].ref = ir_CALL_2(IR_DOUBLE, ir_CONST_ADDR(pow), fa, fb);
                    }
                    stk[sp].type        = JT_F64;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_SQRT: {
                    MgVal a;
                    ir_ref fa, if_bad;
                    if (sp < 1) goto compile_fail;
                    a  = stk[--sp];
                    fa = mg_unbox_f64(&se, a);
                    if (fa == IR_UNUSED) goto compile_fail;
                    if_bad = ir_IF(ir_EQ(ir_GE(fa, ir_CONST_DOUBLE(0.0)), ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_bad);
                    mg_emit_fail(ctx, &fctx);
                    ir_IF_FALSE(if_bad);
                    stk[sp].ref         = ir_CALL_1(IR_DOUBLE, ir_CONST_ADDR(sqrt), fa);
                    stk[sp].type        = JT_F64;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_NEGATE: {
                    MgVal a;
                    if (sp < 1) goto compile_fail;
                    a = stk[--sp];
                    if (a.type == JT_F64) {
                        stk[sp].ref  = ir_NEG_D(a.ref);
                        stk[sp].type = JT_F64;
                    }
                    else {
                        ir_ref ia = mg_unbox_i64(&se, a);
                        ir_ref res, if_ovf;
                        if (ia == IR_UNUSED) goto compile_fail;
                        res = ir_SUB_OV_I64(ir_CONST_I64(0), ia);
                        if_ovf = ir_IF(ir_OVERFLOW(res));
                        ir_IF_TRUE_cold(if_ovf);
                        mg_emit_fail(ctx, &fctx);
                        ir_IF_FALSE(if_ovf);
                        stk[sp].ref  = res;
                        stk[sp].type = JT_I64;
                    }
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_LT:
                case OP_LE:
                case OP_GT:
                case OP_GE:
                case OP_EQ:
                case OP_NE: {
                    MgVal a, bv;
                    if (sp < 2) goto compile_fail;
                    bv = stk[--sp];
                    a  = stk[--sp];
                    if (a.type == JT_F64 || bv.type == JT_F64) {
                        ir_ref fa = mg_unbox_f64(&se, a);
                        ir_ref fb = mg_unbox_f64(&se, bv);
                        if (fa == IR_UNUSED || fb == IR_UNUSED) goto compile_fail;
                        stk[sp].ref = (t == OP_LT) ? ir_LT(fa, fb)
                                    : (t == OP_LE) ? ir_LE(fa, fb)
                                    : (t == OP_GT) ? ir_GT(fa, fb)
                                    : (t == OP_GE) ? ir_GE(fa, fb)
                                    : (t == OP_EQ) ? ir_EQ(fa, fb)
                                    : ir_NE(fa, fb);
                    }
                    else {
                        ir_ref ia = mg_unbox_i64(&se, a);
                        ir_ref ib = mg_unbox_i64(&se, bv);
                        if (ia == IR_UNUSED || ib == IR_UNUSED) goto compile_fail;
                        stk[sp].ref = (t == OP_LT) ? ir_LT(ia, ib)
                                    : (t == OP_LE) ? ir_LE(ia, ib)
                                    : (t == OP_GT) ? ir_GT(ia, ib)
                                    : (t == OP_GE) ? ir_GE(ia, ib)
                                    : (t == OP_EQ) ? ir_EQ(ia, ib)
                                    : ir_NE(ia, ib);
                    }
                    stk[sp].type        = JT_BOOL;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_SEQ:
                case OP_SNE: {
                    MgVal a, bv;
                    ir_ref ok_c, if_cf, cmp_v;
                    if (sp < 2 || stk[sp - 2].type != JT_SV || stk[sp - 1].type != JT_SV) {
                        goto compile_fail;
                    }
                    bv = stk[--sp];
                    a  = stk[--sp];
#ifdef MULTIPLICITY
                    ok_c = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                     thx_ref, a.ref, bv.ref, tmp_iv_slot);
#else
                    ok_c = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                     a.ref, bv.ref, tmp_iv_slot);
#endif
                    if_cf = ir_IF(ir_EQ(ok_c, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_cf);
                    mg_emit_fail(ctx, &fctx);
                    ir_IF_FALSE(if_cf);
                    cmp_v = ir_LOAD_I64(tmp_iv_slot);
                    stk[sp].ref         = (t == OP_SNE)
                                        ? ir_NE(cmp_v, ir_CONST_I64(0))
                                        : ir_EQ(cmp_v, ir_CONST_I64(0));
                    stk[sp].type        = JT_BOOL;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_NOT: {
                    MgVal a;
                    ir_ref tr;
                    if (sp < 1) goto compile_fail;
                    a  = stk[--sp];
                    tr = (!is_pure && a.type == JT_SV && !a.is_alias_sv)
                       ? mg_eval_truthy_postcall(ctx, thx_ref, a, throw_jr_slot, &throw_list)
                       : mg_eval_truthy(&se, a);
                    stk[sp].ref         = ir_XOR_B(tr, ir_CONST_BOOL(1));
                    stk[sp].type        = JT_BOOL;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_DEFINED: {
                    MgVal a;
                    if (sp < 1) goto compile_fail;
                    a = stk[--sp];
                    stk[sp].ref         = mg_eval_defined(&se, a);
                    stk[sp].type        = JT_BOOL;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_LENGTH: {
                    MgVal a;
                    ir_ref ok_l, if_lf;
                    if (sp < 1 || stk[sp - 1].type != JT_SV) goto compile_fail;
                    a = stk[--sp];
#ifdef MULTIPLICITY
                    ok_l = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_length),
                                     thx_ref, a.ref, tmp_iv_slot);
#else
                    ok_l = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_length),
                                     a.ref, tmp_iv_slot);
#endif
                    if_lf = ir_IF(ir_EQ(ok_l, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_lf);
                    mg_emit_fail(ctx, &fctx);
                    ir_IF_FALSE(if_lf);
                    stk[sp].ref         = ir_LOAD_I64(tmp_iv_slot);
                    stk[sp].type        = JT_I64;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_ORD: {
                    MgVal a;
                    ir_ref ok_o, if_of;
                    if (sp < 1 || stk[sp - 1].type != JT_SV) goto compile_fail;
                    a = stk[--sp];
#ifdef MULTIPLICITY
                    ok_o = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_ord),
                                     thx_ref, a.ref, tmp_iv_slot);
#else
                    ok_o = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_ord),
                                     a.ref, tmp_iv_slot);
#endif
                    if_of = ir_IF(ir_EQ(ok_o, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_of);
                    mg_emit_fail(ctx, &fctx);
                    ir_IF_FALSE(if_of);
                    stk[sp].ref         = ir_LOAD_I64(tmp_iv_slot);
                    stk[sp].type        = JT_I64;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_BLESSED: {
                    MgVal a;
                    if (sp < 1 || stk[sp - 1].type != JT_SV) goto compile_fail;
                    a = stk[--sp];
                    if (op->op_next && op->op_next->op_type == OP_DEFINED
                        && mg_find_block(&mc, op->op_next) < 0) {
                        stk[sp].ref         = jit_sv_emit_is_blessed(&se, a.ref);
                        stk[sp].type        = JT_BOOL;
                        stk[sp].is_alias_sv = FALSE;
                        sp++;
                        op = op->op_next->op_next;
                    }
                    else {
                        stk[sp].ref         = jit_sv_emit_blessed(&se, a.ref, IR_UNUSED);
                        stk[sp].type        = JT_SV;
                        stk[sp].is_alias_sv = FALSE;
                        sp++;
                        op = op->op_next;
                    }
                    break;
                }

                case OP_REFTYPE: {
                    MgVal a;
                    if (sp < 1 || stk[sp - 1].type != JT_SV) goto compile_fail;
                    a = stk[--sp];
                    stk[sp].ref         = jit_sv_emit_reftype(&se, a.ref, IR_UNUSED);
                    stk[sp].type        = JT_SV;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_ISA: {
                    MgVal lhs, rhs;
                    I32 iidx = mg_find_isa(&mc, op);
                    JitIsaPic *pic = (iidx >= 0 && reg->isa_pics) ? &reg->isa_pics[iidx] : NULL;
                    if (sp < 2 || stk[sp - 2].type != JT_SV || stk[sp - 1].type != JT_SV) {
                        goto compile_fail;
                    }
                    rhs = stk[--sp];
                    lhs = stk[--sp];
                    stk[sp].ref         = jit_sv_emit_isa(&se, lhs.ref, rhs.ref, tmp_iv_slot,
                                                          pic ? ir_CONST_ADDR(pic) : IR_UNUSED);
                    stk[sp].type        = JT_BOOL;
                    stk[sp].is_alias_sv = FALSE;
                    sp++;
                    op = op->op_next;
                    break;
                }

                case OP_AND:
                case OP_OR:
                case OP_DOR:
                case OP_COND_EXPR: {
                    MgVal cond_v;
                    ir_ref bval, if_c;
                    OP *oth = cLOGOPx(op)->op_other;
                    OP *nxt = op->op_next;
                    I32 bo = (oth == mc.while_op) ? -1 : mg_find_block(&mc, oth);
                    I32 bn = (nxt == mc.while_op) ? -1 : mg_find_block(&mc, nxt);
                    if (sp != 1) goto compile_fail;
                    cond_v = stk[--sp];
                    bval   = (t == OP_DOR) ? mg_eval_defined(&se, cond_v)
                                           : mg_eval_truthy(&se, cond_v);
                    if (bo >= 0 && !mg_propagate_marks(&mc.blocks[bo], mark_base, mark_sp)) {
                        goto compile_fail;
                    }
                    if (bn >= 0 && !mg_propagate_marks(&mc.blocks[bn], mark_base, mark_sp)) {
                        goto compile_fail;
                    }
                    if_c = ir_IF(bval);
                    if (t == OP_AND || t == OP_COND_EXPR) {
                        /* TRUE -> oth, FALSE -> nxt (short-circuit) */
                        ir_IF_TRUE(if_c);
                        if (bo < 0) goto compile_fail;
                        {
                            U8 ei = bb->num_out++;
                            bb->out_target[ei]   = bo;
                            bb->out_val[ei]      = IR_UNUSED;
                            bb->out_val_type[ei] = JT_VOID;
                            bb->out_end[ei]      = ir_END();
                        }
                        ir_IF_FALSE(if_c);
                        if (bn < 0) {
                            /* Short-circuit directly to mapwhile/grepwhile */
                            if (mark_sp != 0) goto compile_fail;
                            if (mc.is_map) {
                                ir_ref nc = cnt_phi;
                                if (mc.want == OPf_WANT_SCALAR) {
                                    nc = ir_ADD_I64(cnt_phi, ir_CONST_I64(1));
                                }
                                else if (mc.want == OPf_WANT_LIST) {
                                    if (cond_v.type == JT_I64) {
#ifdef MULTIPLICITY
                                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_iv), thx_ref, out_av_ref, cond_v.ref);
#else
                                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_iv), out_av_ref, cond_v.ref);
#endif
                                    }
                                    else if (cond_v.type == JT_F64) {
#ifdef MULTIPLICITY
                                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_nv), thx_ref, out_av_ref, cond_v.ref);
#else
                                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_nv), out_av_ref, cond_v.ref);
#endif
                                    }
                                    else if (cond_v.type == JT_BOOL) {
#ifdef MULTIPLICITY
                                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_bool), thx_ref, out_av_ref, ir_CONST_BOOL(0));
#else
                                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_bool), out_av_ref, ir_CONST_BOOL(0));
#endif
                                    }
                                    else if (cond_v.type == JT_SV) {
                                        void *pfn = cond_v.is_alias_sv
                                                  ? (void *)jit_mg_push_sv_alias
                                                  : (void *)jit_mg_push_sv_callout;
#ifdef MULTIPLICITY
                                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(pfn), thx_ref, out_av_ref, cond_v.ref);
#else
                                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(pfn), out_av_ref, cond_v.ref);
#endif
                                    }
                                    else goto compile_fail;
                                }
                                iter_cnts[n_iter_done] = nc;
                                iter_ends[n_iter_done] = ir_END();
                                n_iter_done++;
                            }
                            else {
                                /* grep short-circuit FALSE -> do not keep elem */
                                iter_cnts[n_iter_done] = cnt_phi;
                                iter_ends[n_iter_done] = ir_END();
                                n_iter_done++;
                            }
                        }
                        else {
                            U8 ei = bb->num_out++;
                            bb->out_target[ei] = bn;
                            if (t == OP_AND && (op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                                mc.blocks[bn].has_in_val  = TRUE;
                                mc.blocks[bn].in_val_type = cond_v.type;
                                bb->out_val[ei]           = cond_v.ref;
                                bb->out_val_type[ei]      = cond_v.type;
                            }
                            else {
                                bb->out_val[ei]           = IR_UNUSED;
                                bb->out_val_type[ei]      = JT_VOID;
                            }
                            bb->out_end[ei] = ir_END();
                        }
                    }
                    else {
                        /* OP_OR / OP_DOR: TRUE -> nxt (short-circuit), FALSE -> oth */
                        ir_IF_TRUE(if_c);
                        if (bn < 0) {
                            ir_ref nc = cnt_phi;
                            if (mark_sp != 0) goto compile_fail;
                            if (mc.is_map) {
                                if (mc.want == OPf_WANT_SCALAR) {
                                    nc = ir_ADD_I64(cnt_phi, ir_CONST_I64(1));
                                }
                                else if (mc.want == OPf_WANT_LIST) {
                                    if (cond_v.type == JT_I64) {
#ifdef MULTIPLICITY
                                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_iv), thx_ref, out_av_ref, cond_v.ref);
#else
                                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_iv), out_av_ref, cond_v.ref);
#endif
                                    }
                                    else if (cond_v.type == JT_F64) {
#ifdef MULTIPLICITY
                                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_nv), thx_ref, out_av_ref, cond_v.ref);
#else
                                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_nv), out_av_ref, cond_v.ref);
#endif
                                    }
                                    else if (cond_v.type == JT_BOOL) {
#ifdef MULTIPLICITY
                                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_bool), thx_ref, out_av_ref, ir_CONST_BOOL(1));
#else
                                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_bool), out_av_ref, ir_CONST_BOOL(1));
#endif
                                    }
                                    else {
                                        void *pfn = cond_v.is_alias_sv
                                                  ? (void *)jit_mg_push_sv_alias
                                                  : (void *)jit_mg_push_sv_callout;
#ifdef MULTIPLICITY
                                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(pfn), thx_ref, out_av_ref, cond_v.ref);
#else
                                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(pfn), out_av_ref, cond_v.ref);
#endif
                                    }
                                }
                            }
                            else {
                                /* grep short-circuit TRUE -> keep elem! */
                                if (mc.want == OPf_WANT_SCALAR) {
                                    nc = ir_ADD_I64(cnt_phi, ir_CONST_I64(1));
                                }
                                else if (mc.want == OPf_WANT_LIST) {
#ifdef MULTIPLICITY
                                    ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_sv_alias), thx_ref, out_av_ref, elem_sv);
#else
                                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_sv_alias), out_av_ref, elem_sv);
#endif
                                }
                            }
                            iter_cnts[n_iter_done] = nc;
                            iter_ends[n_iter_done] = ir_END();
                            n_iter_done++;
                        }
                        else {
                            U8 ei = bb->num_out++;
                            bb->out_target[ei] = bn;
                            if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                                mc.blocks[bn].has_in_val  = TRUE;
                                mc.blocks[bn].in_val_type = cond_v.type;
                                bb->out_val[ei]           = cond_v.ref;
                                bb->out_val_type[ei]      = cond_v.type;
                            }
                            else {
                                bb->out_val[ei]           = IR_UNUSED;
                                bb->out_val_type[ei]      = JT_VOID;
                            }
                            bb->out_end[ei] = ir_END();
                        }
                        ir_IF_FALSE(if_c);
                        if (bo < 0) goto compile_fail;
                        {
                            U8 ei = bb->num_out++;
                            bb->out_target[ei]   = bo;
                            bb->out_val[ei]      = IR_UNUSED;
                            bb->out_val_type[ei] = JT_VOID;
                            bb->out_end[ei]      = ir_END();
                        }
                    }
                    terminated = TRUE;
                    break;
                }

                default:
                    goto compile_fail;
                }
            }

            /* Normal block exit reaching while_op with body result(s) on stack */
            if (!terminated && op == mc.while_op) {
                ir_ref new_cnt = cnt_phi;
                if (mark_sp != 0 || n_iter_done >= MG_MAX_BLOCKS * 2) goto compile_fail;
                if (mc.is_map) {
                    int k;
                    if (sp < 1 || sp > 4) goto compile_fail;
                    if (mc.want == OPf_WANT_SCALAR) {
                        new_cnt = ir_ADD_I64(cnt_phi, ir_CONST_I64((I64)sp));
                    }
                    else if (mc.want == OPf_WANT_LIST) {
                        for (k = 0; k < sp; k++) {
                            MgVal res_v = stk[k];
                            if (res_v.type == JT_I64) {
#ifdef MULTIPLICITY
                                ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_iv),
                                          thx_ref, out_av_ref, res_v.ref);
#else
                                ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_iv),
                                          out_av_ref, res_v.ref);
#endif
                            }
                            else if (res_v.type == JT_F64) {
#ifdef MULTIPLICITY
                                ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_nv),
                                          thx_ref, out_av_ref, res_v.ref);
#else
                                ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_nv),
                                          out_av_ref, res_v.ref);
#endif
                            }
                            else if (res_v.type == JT_BOOL) {
#ifdef MULTIPLICITY
                                ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_bool),
                                          thx_ref, out_av_ref, res_v.ref);
#else
                                ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_bool),
                                          out_av_ref, res_v.ref);
#endif
                            }
                            else {
                                void *pfn = res_v.is_alias_sv
                                          ? (void *)jit_mg_push_sv_alias
                                          : (void *)jit_mg_push_sv_callout;
#ifdef MULTIPLICITY
                                ir_CALL_3(IR_VOID, ir_CONST_ADDR(pfn),
                                          thx_ref, out_av_ref, res_v.ref);
#else
                                ir_CALL_2(IR_VOID, ir_CONST_ADDR(pfn),
                                          out_av_ref, res_v.ref);
#endif
                            }
                        }
                    }
                }
                else {
                    /* grep: keep elem_sv iff body result is truthy */
                    MgVal res_v;
                    ir_ref keep;
                    if (sp != 1) goto compile_fail;
                    res_v = stk[0];
                    keep = (!is_pure && res_v.type == JT_SV && !res_v.is_alias_sv)
                         ? mg_eval_truthy_postcall(ctx, thx_ref, res_v,
                                                   throw_jr_slot, &throw_list)
                         : mg_eval_truthy(&se, res_v);
                    if (mc.want == OPf_WANT_SCALAR) {
                        new_cnt = ir_ADD_I64(cnt_phi, ir_ZEXT_I64(keep));
                    }
                    else if (mc.want == OPf_WANT_LIST) {
                        ir_ref if_k = ir_IF(keep);
                        ir_ref e_t, e_f;
                        ir_IF_TRUE(if_k);
#ifdef MULTIPLICITY
                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_mg_push_sv_alias),
                                  thx_ref, out_av_ref, elem_sv);
#else
                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_mg_push_sv_alias),
                                  out_av_ref, elem_sv);
#endif
                        e_t = ir_END();
                        ir_IF_FALSE(if_k);
                        e_f = ir_END();
                        ir_MERGE_2(e_t, e_f);
                    }
                }
                iter_cnts[n_iter_done] = new_cnt;
                iter_ends[n_iter_done] = ir_END();
                n_iter_done++;
            }
        }

        if (n_iter_done == 0) goto compile_fail;
        {
            ir_ref next_cnt, next_idx, back_end;
            if (n_iter_done == 1) {
                ir_BEGIN(iter_ends[0]);
                next_cnt = iter_cnts[0];
            }
            else {
                ir_MERGE_N(n_iter_done, iter_ends);
                next_cnt = ir_PHI_N(IR_I64, n_iter_done, iter_cnts);
            }
            next_idx = ir_ADD_I64(idx_phi, ir_CONST_I64(1));
            back_end = ir_LOOP_END();
            ir_MERGE_SET_OP(loop_begin, 2, back_end);
            ir_PHI_SET_OP(idx_phi, 2, next_idx);
            ir_PHI_SET_OP(cnt_phi, 2, next_cnt);
        }
    }

    /* 6. Cold entry bailout handler */
    if (bail_list != IR_UNUSED) {
        ir_ref bret;
        ir_MERGE_list(bail_list);
#ifdef MULTIPLICITY
        bret = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout),
                         thx_ref, ir_CONST_ADDR(reg));
#else
        bret = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout),
                         ir_CONST_ADDR(reg));
#endif
        ir_RETURN(bret);
    }

    /* 7. Mid-iteration guard failure handler */
    if (fail_list != IR_UNUSED) {
        ir_ref fret;
        ir_MERGE_list(fail_list);
        if (is_pure) {
#ifdef MULTIPLICITY
            fret = ir_CALL_3(IR_ADDR, ir_CONST_ADDR(jit_mg_abort_pure),
                             thx_ref, out_av_ref, ir_CONST_ADDR(reg));
#else
            fret = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_mg_abort_pure),
                             out_av_ref, ir_CONST_ADDR(reg));
#endif
        }
        else {
            ir_ref fidx = ir_LOAD_I64(fail_idx_slot);
            ir_ref fcnt = ir_LOAD_I64(fail_cnt_slot);
#ifdef MULTIPLICITY
            fret = ir_CALL_6(IR_ADDR, ir_CONST_ADDR(jit_mg_deopt_tail),
                             thx_ref, state_slot, ir_CONST_ADDR(reg), fidx,
                             ir_CONST_U8(mc.want), fcnt);
#else
            fret = ir_CALL_5(IR_ADDR, ir_CONST_ADDR(jit_mg_deopt_tail),
                             state_slot, ir_CONST_ADDR(reg), fidx,
                             ir_CONST_U8(mc.want), fcnt);
#endif
        }
        ir_RETURN(fret);
    }

    /* 8. Exception unwind handler (for callout map/grep) */
    if (throw_list != IR_UNUSED) {
        ir_ref tret;
        ir_MERGE_list(throw_list);
#ifdef MULTIPLICITY
        tret = ir_CALL_3(IR_ADDR, ir_CONST_ADDR(jit_mg_unwind_throw),
                         thx_ref, state_slot, ir_LOAD_I32(throw_jr_slot));
#else
        tret = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_mg_unwind_throw),
                         state_slot, ir_LOAD_I32(throw_jr_slot));
#endif
        ir_RETURN(tret);
    }

    {
        char lbl[160];
        snprintf(lbl, sizeof(lbl), "%s@%s:%ld",
                 mc.is_map ? "map" : "grep",
                 jit_cop_file(PL_curcop),
                 PL_curcop ? (long)CopLINE(PL_curcop) : 0L);
        code_fn = jit_codegen_emit_ir(ctx, lbl);
    }
    ir_free(ctx);
    if (!code_fn) {
        jit_region_release(aTHX_ reg, TRUE);
        return NULL;
    }
    reg->code_fn = (JitPpFn)code_fn;
    return reg;

compile_fail:
    ir_free(ctx);
    jit_region_release(aTHX_ reg, TRUE);
    rej.reason = "mg_lower";
    jit_runtime_record_reject(aTHX_ &rej);
    return NULL;
}
