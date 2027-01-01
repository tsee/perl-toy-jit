#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"

#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_frontend.h"

#define JIT_FE_MAX_OPS       256
#define JIT_MAX_INLINE_CALLS 8
#define JIT_MAX_PUSH_SITES   16
#define JIT_MAX_MARK_DEPTH   4
#define JIT_MAX_INLINE_ARGS  4
#define JIT_MAX_CALLEE_OPS   32

typedef struct {
    PADOFFSET padix;
    U32       fieldix;
} JitMethField;

typedef struct {
    U8           argc;
    PADOFFSET    param_padix[JIT_MAX_INLINE_ARGS];
    U16          n_fields;
    JitMethField fields[JIT_MAX_VARS];
    OP          *ops[JIT_MAX_CALLEE_OPS];
    U16          num_ops;
    bool         wants_f64;
    bool         returns_val;
    JitType      ret_type;
} FeCalleePlan;

typedef struct {
    OP          *pushmark_op;
    OP          *dispatch_op;
    OP          *entersub_op;
    bool         is_method;
    U8           argc;
    CV          *callee_cv;
    HV          *expected_stash;
    U16          guard_idx;
    FeCalleePlan plan;
} FeInlineCall;

typedef struct {
    OP *pushmark_op;
    OP *padav_op;
    OP *push_op;
} FePushSite;

typedef struct {
    I32           snap_id;
    int           stk_base;
    FeInlineCall *ic;
    OP           *push_op;
} FeMarkFrame;

typedef struct {
    I32       val_id;
    JitType   type;
    bool      is_pad_lval;
    bool      is_sv_lval;
    PADOFFSET padix;
} OpStackEntry;

typedef struct {
    OP  *leader_op;
    U16  bb_id;
    bool is_header;
    bool is_continue;
    bool is_exit;
} BlockMapEntry;

typedef struct {
    OP  *op;
    U16  bb_id;
} OpEdge;

typedef struct {
#ifdef MULTIPLICITY
    PerlInterpreter *my_perl;
#endif
    JitFunc       *fn;
    JitRejectInfo *rej;
    OP            *entry_op;
    OP            *cond_start;
    OP            *body_start;
    OP            *continue_op;
    OP            *leaveloop;
    OP            *exit_op;
    OP            *iter_op;
    OP            *lo_op;
    OP            *hi_op;
    I32            lo_val;
    I32            hi_val;
    I32            ary_av_val;
    I32            ary_base_val;
    I32            ary_fill_val;
    I32            const_true_val;
    I32            const_false_val;
    I32            iter_elem_var;
    I32            ary_ix_var;
    bool           op_wants_f64[JIT_FE_MAX_OPS];

    /* Discovered ops inside loop */
    OP            *ops[JIT_FE_MAX_OPS];
    U16            num_ops;
    FeInlineCall   inline_calls[JIT_MAX_INLINE_CALLS];
    U16            num_inline_calls;
    FePushSite     push_sites[JIT_MAX_PUSH_SITES];
    U16            num_push_sites;

    /* Leader / block mapping */
    BlockMapEntry  bmap[JIT_MAX_BLOCKS];
    U16            num_bmap;
    U16            preheader_bb;
    U16            header_bb;
    U16            body_bb;
    U16            continue_bb;
    U16            latch_bb;
    U16            exit_bb;
    U16            empty_exit_bb;

    /* Per-block SSA state */
    I32            in_vals[JIT_MAX_BLOCKS][JIT_MAX_VARS];
    I32            out_vals[JIT_MAX_BLOCKS][JIT_MAX_VARS];
    bool           block_done[JIT_MAX_BLOCKS];
    COP           *in_cop[JIT_MAX_BLOCKS];
    U8             in_bdepth[JIT_MAX_BLOCKS];
    bool           has_in_stack_bool[JIT_MAX_BLOCKS];
    I32            in_stack_bool[JIT_MAX_BLOCKS];
    U8             in_stack_bool_val[JIT_MAX_BLOCKS];

    /* Backedges to header_bb: pred_bb -> out_vals */
    U16            backedge_preds[JIT_MAX_PREDS];
    U16            num_backedges;
    I32            header_phis[JIT_MAX_VARS];

    /* Exits to exit_bb */
    U16            exit_preds[JIT_MAX_PREDS];
    bool           exit_pred_is_last[JIT_MAX_PREDS];
    U16            num_exit_preds;
} FeCtx;

static I32
fe_find_or_add_var(FeCtx *fe, PADOFFSET padix, U8 flags)
{
    U16 i;
    for (i = 0; i < fe->fn->num_vars; i++) {
        if (fe->fn->vars[i].padix == padix) {
            fe->fn->vars[i].flags |= flags;
            return (I32)i;
        }
    }
    if (fe->fn->num_vars >= JIT_MAX_VARS) {
        return -1;
    }
    i = fe->fn->num_vars++;
    fe->fn->vars[i].padix      = padix;
    fe->fn->vars[i].flags      = flags;
    fe->fn->vars[i].entry_type = JT_VOID;
    fe->fn->vars[i].loop_type  = JT_VOID;
    return (I32)i;
}

static I32
fe_find_var(const FeCtx *fe, PADOFFSET padix)
{
    U16 i;
    if (padix == 0) {
        return -1;
    }
    for (i = 0; i < fe->fn->num_vars; i++) {
        if (fe->fn->vars[i].padix == padix) {
            return (I32)i;
        }
    }
    return -1;
}

static I32
fe_add_synthetic_var(FeCtx *fe, U8 flags, JitType type)
{
    U16 i;
    if (fe->fn->num_vars >= JIT_MAX_VARS) {
        return -1;
    }
    i = fe->fn->num_vars++;
    fe->fn->vars[i].padix        = 0;
    fe->fn->vars[i].flags        = flags;
    fe->fn->vars[i].entry_type   = type;
    fe->fn->vars[i].loop_type    = type;
    fe->fn->vars[i].obj_field_ix = 0;
    return (I32)i;
}

static I32
fe_add_dyn_key_var(FeCtx *fe, U16 var_idx)
{
    U16 i;
    for (i = 0; i < fe->fn->num_dyn_keys; i++) {
        if (fe->fn->dyn_key_var[i] == var_idx) {
            return (I32)i;
        }
    }
    if (fe->fn->num_dyn_keys >= JIT_MAX_DYN_KEYS) {
        return -1;
    }
    i = fe->fn->num_dyn_keys++;
    fe->fn->dyn_key_var[i] = var_idx;
    return (I32)i;
}

static I32
fe_op_index(const FeCtx *fe, const OP *op)
{
    U16 i;
    for (i = 0; i < fe->num_ops; i++) {
        if (fe->ops[i] == op) {
            return (I32)i;
        }
    }
    return -1;
}

static bool
fe_op_wants_f64(const FeCtx *fe, const OP *op)
{
    I32 idx = fe_op_index(fe, op);
    return (idx >= 0) ? fe->op_wants_f64[idx] : FALSE;
}

static bool
fe_has_op(const FeCtx *fe, const OP *op)
{
    U16 i;
    for (i = 0; i < fe->num_ops; i++) {
        if (fe->ops[i] == op) {
            return TRUE;
        }
    }
    return FALSE;
}

static bool
fe_const_type(pTHX_ const OP *op, JitType *out_type, I64 *out_iv, double *out_nv)
{
    SV *sv;
    if (!op || op->op_type != OP_CONST) {
        return FALSE;
    }
    sv = cSVOPx_sv((OP *)op);
    if (!sv) {
        return FALSE;
    }
    if ((SvFLAGS(sv) & JIT_SV_READ_IV_MASK) == JIT_SV_READ_IV_EXPECT
        && !(SvFLAGS(sv) & SVf_NOK)) {
        if (out_type) *out_type = JT_I64;
        if (out_iv)   *out_iv   = (I64)SvIVX(sv);
        return TRUE;
    }
    if ((SvFLAGS(sv) & JIT_SV_READ_NV_MASK) == JIT_SV_READ_NV_EXPECT) {
        if (out_type) *out_type = JT_F64;
        if (out_nv)   *out_nv   = (double)SvNVX(sv);
        return TRUE;
    }
    if (SvPOK(sv) && !SvGMAGICAL(sv) && !SvROK(sv)) {
        if (out_type) *out_type = JT_SV;
        return TRUE;
    }
    return FALSE;
}

static bool
fe_reject(FeCtx *fe, const char *stage, const char *reason, const OP *op)
{
#ifdef MULTIPLICITY
    pTHX = fe->my_perl;
#endif
    if (fe->rej && !fe->rej->reason) {
        const OP *scan;
        const COP *cop = NULL;
        fe->rej->stage      = stage;
        fe->rej->reason     = reason;
        fe->rej->bad_op     = op ? op->op_type : OP_NULL;
        fe->rej->op_flags   = op ? op->op_flags : 0;
        fe->rej->op_private = op ? op->op_private : 0;
        scan = fe->body_start ? fe->body_start
             : (fe->cond_start ? fe->cond_start
                : (fe->entry_op ? fe->entry_op->op_next : NULL));
        {
            U16 steps = 0;
            while (scan && steps < 16) {
                if (scan->op_type == OP_NEXTSTATE || scan->op_type == OP_DBSTATE) {
                    cop = (const COP *)scan;
                    break;
                }
                scan = scan->op_next;
                steps++;
            }
        }
        if (!cop) {
            cop = PL_curcop;
        }
        if (cop) {
            fe->rej->file = CopFILE(cop);
            fe->rej->line = (I32)CopLINE(cop);
        }
    }
    return FALSE;
}

static bool
fe_recognize_loop_shape(FeCtx *fe, OP *entry_op)
{
    if (!entry_op) {
        return fe_reject(fe, "shape", "null_entry", NULL);
    }
    if (entry_op->op_type == OP_ENTERITER) {
        OP *first_child, *list_op, *mark_op, *lo_op, *hi_op;
        OP *iter_op, *and_op, *leaveloop;
        bool is_rev, is_def, is_pad, is_stacked;
        U8 priv_base;

        if ((entry_op->op_flags & ~(OPf_WANT | OPf_KIDS | OPf_STACKED | OPf_PARENS)) != 0
            || !(entry_op->op_flags & OPf_KIDS)) {
            return fe_reject(fe, "shape", "enteriter_flags", entry_op);
        }
        is_rev    = (entry_op->op_private & OPpITER_REVERSED) ? TRUE : FALSE;
        priv_base = (U8)(entry_op->op_private & ~OPpITER_REVERSED);
        is_def    = (priv_base == OPpITER_DEF && entry_op->op_targ == 0) ? TRUE : FALSE;
        is_pad    = ((priv_base == OPpLVAL_INTRO || priv_base == 0)
                     && entry_op->op_targ != 0) ? TRUE : FALSE;
        if (!is_def && !is_pad) {
            return fe_reject(fe, "shape", "enteriter_private", entry_op);
        }
        is_stacked = (entry_op->op_flags & OPf_STACKED) ? TRUE : FALSE;

        iter_op = entry_op->op_next;
        if (!iter_op || iter_op->op_type != OP_ITER
            || iter_op->op_targ != 0
            || iter_op->op_private != (is_rev ? OPpITER_REVERSED : 0)) {
            return FALSE;
        }
        and_op = iter_op->op_next;
        if (!and_op || and_op->op_type != OP_AND) {
            return FALSE;
        }
        leaveloop = and_op->op_next;
        if (!leaveloop || leaveloop->op_type != OP_LEAVELOOP
            || (leaveloop->op_flags & ~(OPf_WANT | OPf_KIDS | OPf_SPECIAL | OPf_PARENS)) != 0) {
            return FALSE;
        }

        fe->fn->want_mode     = (U8)(leaveloop->op_flags & OPf_WANT);
        fe->fn->iter_is_defgv = is_def;
        fe->fn->is_reversed   = is_rev;

        if (!is_stacked) {
            fe->fn->kind       = JIT_LOOP_PATTERN_LIST;
            fe->fn->loop_op    = (LOOP *)entry_op;
            fe->fn->iter_padix = is_def ? 0 : entry_op->op_targ;
            fe->fn->ary_padix  = 0;
            fe->fn->exit_op    = leaveloop->op_next;
            fe->entry_op       = entry_op;
            fe->iter_op        = iter_op;
            fe->cond_start     = iter_op;
            fe->body_start     = cLOGOPx(and_op)->op_other;
            fe->continue_op    = cLOOPx(entry_op)->op_nextop;
            fe->leaveloop      = leaveloop;
            fe->exit_op        = leaveloop->op_next;
            fe->lo_op          = NULL;
            fe->hi_op          = NULL;

            if (!fe->body_start || !fe->continue_op) {
                return FALSE;
            }
            fe->iter_elem_var = is_def
                ? fe_add_synthetic_var(fe, JIT_VAR_READ | JIT_VAR_LOOP_ITER, JT_SV)
                : fe_find_or_add_var(fe, entry_op->op_targ, JIT_VAR_READ | JIT_VAR_LOOP_ITER);
            fe->ary_ix_var    = fe_add_synthetic_var(fe, JIT_VAR_LOOP_ITER, JT_I64);
            if (fe->iter_elem_var < 0 || fe->ary_ix_var < 0) {
                return FALSE;
            }
            fe->fn->vars[fe->iter_elem_var].entry_type = JT_SV;
            fe->fn->vars[fe->iter_elem_var].loop_type  = JT_SV;
            return TRUE;
        }

        first_child = cLISTOPx(entry_op)->op_first;
        if (!first_child || first_child->op_type != OP_NULL) {
            return fe_reject(fe, "shape", "enteriter_child", entry_op);
        }
        list_op = OpSIBLING(first_child);
        if (!list_op || list_op->op_type != OP_NULL
            || !(list_op->op_flags & OPf_KIDS)) {
            return fe_reject(fe, "shape", "enteriter_list", entry_op);
        }
        if (is_def) {
            OP *gv_sib = OpSIBLING(list_op);
            if (!gv_sib || gv_sib->op_type != OP_GV || OpSIBLING(gv_sib) != NULL) {
                return fe_reject(fe, "shape", "enteriter_list", entry_op);
            }
        }
        else if (OpSIBLING(list_op) != NULL) {
            return fe_reject(fe, "shape", "enteriter_list", entry_op);
        }
        mark_op = cLISTOPx(list_op)->op_first;
        if (!mark_op || mark_op->op_type != OP_PUSHMARK) {
            return FALSE;
        }
        lo_op = OpSIBLING(mark_op);
        hi_op = lo_op ? OpSIBLING(lo_op) : NULL;
        if (!lo_op) {
            return FALSE;
        }

        if (is_rev && hi_op == NULL && lo_op->op_type == OP_NULL && (lo_op->op_flags & OPf_KIDS)) {
            OP *rev_k0 = cLISTOPx(lo_op)->op_first;
            OP *rev_k1 = rev_k0 ? OpSIBLING(rev_k0) : NULL;
            if (rev_k1 && OpSIBLING(rev_k1) == NULL
                && (rev_k1->op_type == OP_PADAV || rev_k1->op_type == OP_RV2AV)) {
                lo_op = rev_k1;
            }
        }
        if (hi_op == NULL && (lo_op->op_type == OP_PADAV || lo_op->op_type == OP_RV2AV)) {
            fe->fn->kind       = JIT_LOOP_PATTERN_B;
            fe->fn->loop_op    = (LOOP *)entry_op;
            fe->fn->iter_padix = is_def ? 0 : entry_op->op_targ;
            fe->fn->ary_padix  = (lo_op->op_type == OP_PADAV) ? lo_op->op_targ : 0;
            fe->fn->exit_op    = leaveloop->op_next;
            fe->entry_op       = entry_op;
            fe->iter_op        = iter_op;
            fe->cond_start     = iter_op;
            fe->body_start     = cLOGOPx(and_op)->op_other;
            fe->continue_op    = cLOOPx(entry_op)->op_nextop;
            fe->leaveloop      = leaveloop;
            fe->exit_op        = leaveloop->op_next;
            fe->lo_op          = lo_op;
            fe->hi_op          = NULL;

            if (!fe->body_start || !fe->continue_op) {
                return FALSE;
            }
            fe->iter_elem_var = is_def
                ? fe_add_synthetic_var(fe, JIT_VAR_READ | JIT_VAR_LOOP_ITER, JT_SV)
                : fe_find_or_add_var(fe, entry_op->op_targ, JIT_VAR_READ | JIT_VAR_LOOP_ITER);
            fe->ary_ix_var    = fe_add_synthetic_var(fe, JIT_VAR_LOOP_ITER, JT_I64);
            if (fe->iter_elem_var < 0 || fe->ary_ix_var < 0) {
                return FALSE;
            }
            fe->fn->vars[fe->iter_elem_var].entry_type = JT_SV;
            fe->fn->vars[fe->iter_elem_var].loop_type  = JT_SV;
            return TRUE;
        }

        if (is_rev) {
            return fe_reject(fe, "shape", "enteriter_flags", entry_op);
        }
        if (!hi_op || OpSIBLING(hi_op) != NULL) {
            return fe_reject(fe, "shape", "enteriter_bounds", entry_op);
        }
        if (lo_op->op_type == OP_PADAV || lo_op->op_type == OP_RV2AV
            || hi_op->op_type == OP_PADAV || hi_op->op_type == OP_RV2AV) {
            return FALSE;
        }

        fe->fn->kind       = JIT_LOOP_PATTERN_A;
        fe->fn->loop_op    = (LOOP *)entry_op;
        fe->fn->iter_padix = is_def ? 0 : entry_op->op_targ;
        fe->fn->exit_op    = leaveloop->op_next;
        fe->entry_op       = entry_op;
        fe->iter_op        = iter_op;
        fe->cond_start     = iter_op;
        fe->body_start     = cLOGOPx(and_op)->op_other;
        fe->continue_op    = cLOOPx(entry_op)->op_nextop;
        fe->leaveloop      = leaveloop;
        fe->exit_op        = leaveloop->op_next;
        fe->lo_op          = lo_op;
        fe->hi_op          = hi_op;

        if (!fe->body_start || !fe->continue_op) {
            return FALSE;
        }
        {
            I32 iv = is_def
                ? fe_add_synthetic_var(fe, JIT_VAR_READ | JIT_VAR_LOOP_ITER, JT_I64)
                : fe_find_or_add_var(fe, entry_op->op_targ, JIT_VAR_READ | JIT_VAR_LOOP_ITER);
            if (iv < 0) {
                return FALSE;
            }
            fe->iter_elem_var = iv;
            fe->fn->vars[iv].entry_type = JT_I64;
            fe->fn->vars[iv].loop_type  = JT_I64;
        }
        return TRUE;
    }
    else if (entry_op->op_type == OP_ENTERLOOP) {
        OP *leaveloop;
        if ((entry_op->op_flags & ~(OPf_WANT | OPf_PARENS)) != 0) {
            return fe_reject(fe, "shape", "enterloop_flags", entry_op);
        }
        leaveloop = cLOOPx(entry_op)->op_lastop;
        if (!leaveloop || leaveloop->op_type != OP_LEAVELOOP
            || (leaveloop->op_flags & ~(OPf_WANT | OPf_KIDS | OPf_SPECIAL | OPf_PARENS)) != 0) {
            return fe_reject(fe, "shape", "leaveloop_flags", entry_op);
        }
        fe->fn->kind       = JIT_LOOP_PATTERN_C;
        fe->fn->want_mode  = (U8)(leaveloop->op_flags & OPf_WANT);
        fe->fn->loop_op    = (LOOP *)entry_op;
        fe->fn->iter_padix = 0;
        fe->fn->exit_op    = leaveloop->op_next;
        fe->entry_op       = entry_op;
        fe->iter_op        = NULL;
        fe->cond_start     = entry_op->op_next;
        fe->body_start     = cLOOPx(entry_op)->op_redoop;
        fe->continue_op    = cLOOPx(entry_op)->op_nextop;
        fe->leaveloop      = leaveloop;
        fe->exit_op        = leaveloop->op_next;
        if (!fe->cond_start || !fe->body_start || !fe->continue_op) {
            return FALSE;
        }
        return TRUE;
    }
    return fe_reject(fe, "shape", "unknown_entry", entry_op);
}

#define JIT_MDEREF_MAX_STEPS 8

typedef enum {
    MSTEP_RV_HV = 1,
    MSTEP_PAD_HV,
    MSTEP_RV_AV,
    MSTEP_PAD_AV
} MderefStepKind;

typedef struct {
    MderefStepKind kind;
    PADOFFSET      root_padix;
    bool           root_is_defgv;
    bool           is_const_idx;
    SV            *key_sv;
    IV             av_const_idx;
    PADOFFSET      idx_padix;
} MderefStep;

typedef struct {
    U16        num_steps;
    bool       is_defer;
    bool       is_mod;
    bool       is_exists;
    MderefStep steps[JIT_MDEREF_MAX_STEPS];
} MderefPlan;

static bool
fe_decode_multideref(pTHX_ const OP *op, MderefPlan *plan)
{
    UNOP_AUX_item *items;
    UV actions;

    if (!op || op->op_type != OP_MULTIDEREF) {
        return FALSE;
    }
    if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR) {
        return FALSE;
    }
    if (op->op_private & (OPpLVAL_INTRO | OPpMULTIDEREF_DELETE)) {
        return FALSE;
    }

    items = cUNOP_AUXx((OP *)op)->op_aux;
    if (!items) {
        return FALSE;
    }
    actions = items->uv;
    memset(plan, 0, sizeof(*plan));
    plan->is_defer  = (op->op_private & OPpLVAL_DEFER) ? TRUE : FALSE;
    plan->is_mod    = (op->op_flags & OPf_MOD) ? TRUE : FALSE;
    plan->is_exists = (op->op_private & OPpMULTIDEREF_EXISTS) ? TRUE : FALSE;
    if (plan->is_exists && (plan->is_mod || plan->is_defer)) {
        return FALSE;
    }

    while (1) {
        UV act = actions & MDEREF_ACTION_MASK;
        UV idx_kind = actions & MDEREF_INDEX_MASK;
        MderefStep *st;
        bool is_hv = FALSE;

        if (act == MDEREF_reload) {
            actions = (++items)->uv;
            continue;
        }
        if (plan->num_steps >= JIT_MDEREF_MAX_STEPS) {
            return FALSE;
        }
        st = &plan->steps[plan->num_steps];
        memset(st, 0, sizeof(*st));

        switch (act) {
        case MDEREF_HV_padsv_vivify_rv2hv_helem:
            if (plan->num_steps != 0) return FALSE;
            st->kind = MSTEP_RV_HV;
            st->root_padix = (++items)->pad_offset;
            if (st->root_padix == 0) return FALSE;
            is_hv = TRUE;
            break;
        case MDEREF_HV_gvsv_vivify_rv2hv_helem: {
            SV *gsv = UNOP_AUX_item_sv(++items);
            if (plan->num_steps != 0 || (GV *)gsv != PL_defgv) return FALSE;
            st->kind = MSTEP_RV_HV;
            st->root_is_defgv = TRUE;
            is_hv = TRUE;
            break;
        }
        case MDEREF_HV_vivify_rv2hv_helem:
            if (plan->num_steps == 0) return FALSE;
            st->kind = MSTEP_RV_HV;
            is_hv = TRUE;
            break;
        case MDEREF_HV_padhv_helem:
            if (plan->num_steps != 0) return FALSE;
            st->kind = MSTEP_PAD_HV;
            st->root_padix = (++items)->pad_offset;
            if (st->root_padix == 0) return FALSE;
            is_hv = TRUE;
            break;
        case MDEREF_AV_padsv_vivify_rv2av_aelem:
            if (plan->num_steps != 0) return FALSE;
            st->kind = MSTEP_RV_AV;
            st->root_padix = (++items)->pad_offset;
            if (st->root_padix == 0) return FALSE;
            break;
        case MDEREF_AV_gvsv_vivify_rv2av_aelem: {
            SV *gsv = UNOP_AUX_item_sv(++items);
            if (plan->num_steps != 0 || (GV *)gsv != PL_defgv) return FALSE;
            st->kind = MSTEP_RV_AV;
            st->root_is_defgv = TRUE;
            break;
        }
        case MDEREF_AV_vivify_rv2av_aelem:
            if (plan->num_steps == 0) return FALSE;
            st->kind = MSTEP_RV_AV;
            break;
        case MDEREF_AV_padav_aelem:
            if (plan->num_steps != 0) return FALSE;
            st->kind = MSTEP_PAD_AV;
            st->root_padix = (++items)->pad_offset;
            if (st->root_padix == 0) return FALSE;
            break;
        default:
            return FALSE;
        }

        switch (idx_kind) {
        case MDEREF_INDEX_const:
            st->is_const_idx = TRUE;
            if (is_hv) {
                SV *ksv = UNOP_AUX_item_sv(++items);
                if (!ksv || !SvIsCOW_shared_hash(ksv) || SvUTF8(ksv)) {
                    return FALSE;
                }
                st->key_sv = ksv;
            }
            else {
                IV idx = (++items)->iv;
                if (idx < 0) {
                    return FALSE;
                }
                st->av_const_idx = idx;
            }
            break;
        case MDEREF_INDEX_padsv:
            st->is_const_idx = FALSE;
            st->idx_padix = (++items)->pad_offset;
            if (st->idx_padix == 0) {
                return FALSE;
            }
            break;
        default:
            return FALSE;
        }

        plan->num_steps++;
        if (actions & MDEREF_FLAG_last) {
            break;
        }
        actions >>= MDEREF_SHIFT;
    }

    if (plan->num_steps == 0) {
        return FALSE;
    }
    if (plan->is_exists) {
        MderefStepKind lk = plan->steps[plan->num_steps - 1].kind;
        if (lk != MSTEP_RV_HV && lk != MSTEP_PAD_HV) {
            return FALSE;
        }
    }
    return TRUE;
}

#ifndef OPpSELF_IN_PAD
#  define OPpSELF_IN_PAD 0x40
#endif

static bool
jit_extract_methstart_fields(const OP *ms_op, JitMethField *out, U16 max_out,
                             U16 *out_count, U32 *out_max_fieldix)
{
    UNOP_AUX_item *aux;
    U32 fieldcount, max_fix, i;

    *out_count = 0;
    *out_max_fieldix = 0;
    if (!ms_op || ms_op->op_type != OP_METHSTART) {
        return FALSE;
    }
    if ((ms_op->op_private & OPpINITFIELDS) || !(ms_op->op_private & OPpSELF_IN_PAD)) {
        return FALSE;
    }
    aux = cUNOP_AUXx((OP *)ms_op)->op_aux;
    if (!aux) {
        return TRUE;
    }
    fieldcount = (U32)(aux++)->uv;
    max_fix    = (U32)(aux++)->uv;
    if (fieldcount > max_out) {
        return FALSE;
    }
    for (i = 0; i < fieldcount; i++) {
        out[i].padix   = (PADOFFSET)(aux++)->uv;
        out[i].fieldix = (U32)(aux++)->uv;
    }
    *out_count = (U16)fieldcount;
    *out_max_fieldix = max_fix;
    return TRUE;
}

static bool
fe_detect_class_fields(pTHX_ FeCtx *fe)
{
#ifdef ObjectFIELDS
    CV *curcv = NULL;
    OP *op;
    U16 steps = 0;
    JitMethField fields[JIT_MAX_VARS];
    U16 n_fields = 0;
    U32 max_fix = 0;
    U16 v, f;
    bool any = FALSE;

    if (cxstack_ix >= 0 && CxTYPE(CX_CUR()) == CXt_SUB) {
        curcv = CX_CUR()->blk_sub.cv;
    }
    else {
        curcv = find_runcv(NULL);
    }
    if (!curcv || CvISXSUB(curcv)) {
        return TRUE;
    }
    op = CvSTART(curcv);
    while (op && steps < 16) {
        if (op->op_type == OP_METHSTART) {
            if (!jit_extract_methstart_fields(op, fields, JIT_MAX_VARS, &n_fields, &max_fix)) {
                return FALSE;
            }
            for (v = 0; v < fe->fn->num_vars; v++) {
                if (fe->fn->vars[v].padix == 1 && (fe->fn->vars[v].flags & JIT_VAR_WRITTEN)) {
                    return FALSE;
                }
                for (f = 0; f < n_fields; f++) {
                    if (fe->fn->vars[v].padix == fields[f].padix) {
                        fe->fn->vars[v].flags |= JIT_VAR_OBJECT_FIELD;
                        fe->fn->vars[v].obj_field_ix = fields[f].fieldix;
                        any = TRUE;
                    }
                }
            }
            if (any) {
                fe->fn->methstart_op    = op;
                fe->fn->self_padix      = 1;
                fe->fn->max_obj_fieldix = max_fix;
            }
            break;
        }
        op = op->op_next;
        steps++;
    }
#endif
    return TRUE;
}

static FePushSite *
fe_find_push_site_by_pushmark(FeCtx *fe, const OP *op)
{
    U16 i;
    for (i = 0; i < fe->num_push_sites; i++) {
        if (fe->push_sites[i].pushmark_op == op) {
            return &fe->push_sites[i];
        }
    }
    return NULL;
}

static FePushSite *
fe_find_push_site_by_padav(FeCtx *fe, const OP *op)
{
    U16 i;
    for (i = 0; i < fe->num_push_sites; i++) {
        if (fe->push_sites[i].padav_op == op) {
            return &fe->push_sites[i];
        }
    }
    return NULL;
}

static FePushSite *
fe_find_push_site_by_push(FeCtx *fe, const OP *op)
{
    U16 i;
    for (i = 0; i < fe->num_push_sites; i++) {
        if (fe->push_sites[i].push_op == op) {
            return &fe->push_sites[i];
        }
    }
    return NULL;
}

static bool
fe_is_whitelisted_op(pTHX_ FeCtx *fe, OP *op)
{
    OPCODE t = op->op_type;
    switch (t) {
    case OP_NULL:
    case OP_UNSTACK:
        return TRUE;

    case OP_NEXTSTATE:
        return !(CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE));

    case OP_ENTER:
    case OP_LEAVE:
        return (op->op_flags & OPf_WANT) == OPf_WANT_VOID
            && !(op->op_flags & OPf_SPECIAL);

    case OP_CONST:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && fe_const_type(aTHX_ op, NULL, NULL, NULL);

    case OP_PADSV: {
        U8 flags;
        if ((op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO)) || op->op_targ == 0) {
            return FALSE;
        }
        if ((fe->fn->kind == JIT_LOOP_PATTERN_A || fe->fn->kind == JIT_LOOP_PATTERN_B
             || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
            && !fe->fn->iter_is_defgv
            && op->op_targ == fe->fn->iter_padix && (op->op_flags & OPf_MOD)) {
            return FALSE;
        }
        flags = (op->op_flags & OPf_MOD) ? (JIT_VAR_READ | JIT_VAR_WRITTEN) : JIT_VAR_READ;
        return fe_find_or_add_var(fe, op->op_targ, flags) >= 0;
    }

    case OP_GVSV:
        return fe->fn->iter_is_defgv && fe->iter_elem_var >= 0
            && !(op->op_flags & OPf_MOD)
            && cGVOPx_gv(op) == PL_defgv;

    case OP_PADSV_STORE: {
        U8 flags;
        if ((op->op_private & OPpPAD_STATE) || op->op_targ == 0) {
            return FALSE;
        }
        if ((fe->fn->kind == JIT_LOOP_PATTERN_A || fe->fn->kind == JIT_LOOP_PATTERN_B
             || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
            && !fe->fn->iter_is_defgv
            && op->op_targ == fe->fn->iter_padix) {
            return FALSE;
        }
        flags = JIT_VAR_WRITTEN;
        if (op->op_private & OPpLVAL_INTRO) {
            flags |= JIT_VAR_LOOP_LOCAL;
        }
        return fe_find_or_add_var(fe, op->op_targ, flags) >= 0;
    }

    case OP_MULTIDEREF: {
        MderefPlan plan;
        U16 s;
        if (!fe_decode_multideref(aTHX_ op, &plan)) {
            return fe_reject(fe, "discover",
                             (op->op_flags & OPf_MOD) && !(op->op_private & OPpLVAL_DEFER)
                             ? "multideref_mod" : "multideref_plan",
                             op);
        }
        for (s = 0; s < plan.num_steps; s++) {
            const MderefStep *st = &plan.steps[s];
            if (st->root_is_defgv) {
                if (!fe->fn->iter_is_defgv
                    || (fe->fn->kind != JIT_LOOP_PATTERN_B && fe->fn->kind != JIT_LOOP_PATTERN_LIST)
                    || fe->iter_elem_var < 0) {
                    return FALSE;
                }
            }
            else if (st->root_padix != 0) {
                if (st->kind == MSTEP_PAD_AV || st->kind == MSTEP_PAD_HV) {
                    I32 v = fe_find_or_add_var(fe, st->root_padix,
                                               JIT_VAR_READ | JIT_VAR_INVARIANT_SV);
                    JitType kt = (st->kind == MSTEP_PAD_AV) ? JT_AV : JT_HV;
                    if (v < 0) return FALSE;
                    if (fe->fn->vars[v].entry_type != JT_VOID
                        && fe->fn->vars[v].entry_type != kt) {
                        return FALSE;
                    }
                    fe->fn->vars[v].entry_type = kt;
                    fe->fn->vars[v].loop_type  = kt;
                }
                else {
                    U8 rf = (st->root_padix == fe->fn->iter_padix
                             && (fe->fn->kind == JIT_LOOP_PATTERN_B
                                 || fe->fn->kind == JIT_LOOP_PATTERN_LIST))
                            ? JIT_VAR_READ : (JIT_VAR_READ | JIT_VAR_INVARIANT_SV);
                    I32 v = fe_find_or_add_var(fe, st->root_padix, rf);
                    if (v < 0) return FALSE;
                    if (fe->fn->vars[v].entry_type == JT_VOID) {
                        fe->fn->vars[v].entry_type = JT_SV;
                        fe->fn->vars[v].loop_type  = JT_SV;
                    }
                }
            }
            if (!st->is_const_idx && st->idx_padix != 0) {
                bool is_hv = (st->kind == MSTEP_RV_HV || st->kind == MSTEP_PAD_HV);
                bool is_iter_sv = (st->idx_padix == fe->fn->iter_padix
                                   && (fe->fn->kind == JIT_LOOP_PATTERN_B
                                       || fe->fn->kind == JIT_LOOP_PATTERN_LIST));
                U8 kf = (is_hv && !is_iter_sv)
                        ? (JIT_VAR_READ | JIT_VAR_INVARIANT_SV) : JIT_VAR_READ;
                I32 v = fe_find_or_add_var(fe, st->idx_padix, kf);
                if (v < 0) return FALSE;
                if (is_hv) {
                    if (fe->fn->vars[v].entry_type != JT_VOID
                        && fe->fn->vars[v].entry_type != JT_SV) {
                        return FALSE;
                    }
                    fe->fn->vars[v].entry_type = JT_SV;
                    fe->fn->vars[v].loop_type  = JT_SV;
                    if (!is_iter_sv) {
                        if (fe_add_dyn_key_var(fe, (U16)v) < 0) {
                            return FALSE;
                        }
                    }
                    else if ((op->op_flags & OPf_MOD) && !plan.is_exists) {
                        return FALSE;
                    }
                }
            }
        }
        return TRUE;
    }

    case OP_AELEMFAST_LEX: {
        I32 v;
        if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
            || op->op_targ == 0 || (I8)op->op_private < 0) {
            return FALSE;
        }
        v = fe_find_or_add_var(fe, op->op_targ, JIT_VAR_READ | JIT_VAR_INVARIANT_SV);
        if (v < 0) return FALSE;
        if (fe->fn->vars[v].entry_type != JT_VOID && fe->fn->vars[v].entry_type != JT_AV) {
            return FALSE;
        }
        fe->fn->vars[v].entry_type = JT_AV;
        fe->fn->vars[v].loop_type  = JT_AV;
        return TRUE;
    }

    case OP_AELEMFASTLEX_STORE: {
        I32 v;
        if ((op->op_flags & OPf_WANT) == OPf_WANT_LIST || (op->op_flags & OPf_MOD)
            || op->op_targ == 0 || (I8)op->op_private < 0) {
            return FALSE;
        }
        v = fe_find_or_add_var(fe, op->op_targ, JIT_VAR_READ | JIT_VAR_INVARIANT_SV);
        if (v < 0) return FALSE;
        if (fe->fn->vars[v].entry_type != JT_VOID && fe->fn->vars[v].entry_type != JT_AV) {
            return FALSE;
        }
        fe->fn->vars[v].entry_type = JT_AV;
        fe->fn->vars[v].loop_type  = JT_AV;
        return TRUE;
    }

    case OP_PADAV: {
        I32 v;
        if (fe_find_push_site_by_padav(fe, op) != NULL) {
            return TRUE;
        }
        if (op->op_targ == 0 || (op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
            || (op->op_flags & OPf_MOD)) {
            return FALSE;
        }
        if ((op->op_flags & OPf_REF)
            && op->op_next && op->op_next->op_type == OP_AV2ARYLEN) {
            /* $#arr */
        }
        else if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                 || (op->op_flags & OPf_REF)) {
            return FALSE;
        }
        v = fe_find_or_add_var(fe, op->op_targ, JIT_VAR_READ | JIT_VAR_INVARIANT_SV);
        if (v < 0) return FALSE;
        if (fe->fn->vars[v].entry_type != JT_VOID && fe->fn->vars[v].entry_type != JT_AV) {
            return FALSE;
        }
        fe->fn->vars[v].entry_type = JT_AV;
        fe->fn->vars[v].loop_type  = JT_AV;
        return TRUE;
    }

    case OP_RV2AV:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && !(op->op_flags & (OPf_REF | OPf_MOD))
            && (op->op_flags & OPf_KIDS);

    case OP_AV2ARYLEN:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && !(op->op_flags & OPf_MOD)
            && (op->op_flags & OPf_KIDS);

    case OP_REF:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && (op->op_private & OPpTRUEBOOL)
            && (op->op_flags & OPf_KIDS)
            && !(op->op_flags & OPf_MOD);

    case OP_PADRANGE: {
        U8 cnt = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
        I32 v0;
        if ((op->op_private & OPpLVAL_INTRO) || cnt != 2 || op->op_targ == 0
            || !op->op_next || op->op_next->op_type != OP_PUSH) {
            return FALSE;
        }
        v0 = fe_find_or_add_var(fe, op->op_targ, JIT_VAR_READ | JIT_VAR_INVARIANT_SV);
        if (v0 < 0) return FALSE;
        if (fe->fn->vars[v0].entry_type != JT_VOID && fe->fn->vars[v0].entry_type != JT_AV) {
            return FALSE;
        }
        fe->fn->vars[v0].entry_type = JT_AV;
        fe->fn->vars[v0].loop_type  = JT_AV;
        return fe_find_or_add_var(fe, op->op_targ + 1, JIT_VAR_READ) >= 0;
    }

    case OP_PUSH:
        return (op->op_flags & OPf_WANT) == OPf_WANT_VOID
            && (op->op_flags & OPf_KIDS)
            && (fe_find_push_site_by_push(fe, op) != NULL
                || (cLISTOPx(op)->op_first
                    && cLISTOPx(op)->op_first->op_type == OP_PADRANGE));

    case OP_DEFINED:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR && !(op->op_flags & OPf_MOD);

    case OP_LENGTH:
    case OP_ORD:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && (op->op_flags & OPf_KIDS) && !(op->op_flags & OPf_MOD);

    case OP_INDEX: {
        int argc = 0;
        OP *kid;
        if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
            || !(op->op_flags & OPf_KIDS) || (op->op_flags & OPf_MOD)) {
            return FALSE;
        }
        for (kid = cLISTOPx(op)->op_first; kid; kid = OpSIBLING(kid)) {
            if (kid->op_type != OP_PUSHMARK && kid->op_type != OP_NULL) {
                argc++;
            }
        }
        return (argc == 2 || argc == 3) ? TRUE : FALSE;
    }

    case OP_SEQ:
    case OP_SNE:
    case OP_SLT:
    case OP_SLE:
    case OP_SGT:
    case OP_SGE:
        return TRUE;

    case OP_CONCAT:
        if ((op->op_flags & OPf_WANT) == OPf_WANT_LIST
            || (op->op_private & OPpLVAL_INTRO)) {
            return FALSE;
        }
        if (op->op_private & OPpTARGET_MY) {
            if (op->op_targ == 0) return FALSE;
            if ((fe->fn->kind == JIT_LOOP_PATTERN_A || fe->fn->kind == JIT_LOOP_PATTERN_B
                 || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
                && !fe->fn->iter_is_defgv
                && op->op_targ == fe->fn->iter_padix) {
                return FALSE;
            }
            return fe_find_or_add_var(fe, op->op_targ, JIT_VAR_READ | JIT_VAR_WRITTEN) >= 0;
        }
        return (op->op_flags & OPf_STACKED) ? TRUE : FALSE;

    case OP_MULTICONCAT: {
        UNOP_AUX_item *aux;
        SSize_t nargs;
        if (!(op->op_private & OPpTARGET_MY)
            || (op->op_private & (OPpMULTICONCAT_FAKE | OPpLVAL_INTRO))
            || (op->op_flags & OPf_STACKED)
            || (op->op_flags & OPf_WANT) == OPf_WANT_LIST
            || op->op_targ == 0) {
            return FALSE;
        }
        if ((fe->fn->kind == JIT_LOOP_PATTERN_A || fe->fn->kind == JIT_LOOP_PATTERN_B
             || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
            && !fe->fn->iter_is_defgv
            && op->op_targ == fe->fn->iter_padix) {
            return FALSE;
        }
        aux = cUNOP_AUXx(op)->op_aux;
        if (!aux) return FALSE;
        nargs = aux[PERL_MULTICONCAT_IX_NARGS].ssize;
        if (nargs < 1 || nargs > 2) return FALSE;
        return fe_find_or_add_var(fe, op->op_targ, JIT_VAR_READ | JIT_VAR_WRITTEN) >= 0;
    }

    case OP_SASSIGN:
        return !(op->op_private & OPpASSIGN_BACKWARDS);

    case OP_ADD:
    case OP_SUBTRACT:
    case OP_MULTIPLY:
    case OP_DIVIDE:
    case OP_I_ADD:
    case OP_I_SUBTRACT:
    case OP_I_MULTIPLY:
    case OP_I_DIVIDE:
    case OP_I_MODULO:
        if (op->op_private & OPpTARGET_MY) {
            if (op->op_targ == 0) {
                return FALSE;
            }
            if ((fe->fn->kind == JIT_LOOP_PATTERN_A || fe->fn->kind == JIT_LOOP_PATTERN_B
                 || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
                && !fe->fn->iter_is_defgv
                && op->op_targ == fe->fn->iter_padix) {
                return FALSE;
            }
            if (fe_find_or_add_var(fe, op->op_targ, JIT_VAR_WRITTEN) < 0) {
                return FALSE;
            }
        }
        return TRUE;

    case OP_NEGATE:
    case OP_I_NEGATE:
        return TRUE;

    case OP_PREINC:
    case OP_PREDEC:
    case OP_POSTINC:
    case OP_POSTDEC:
    case OP_I_PREINC:
    case OP_I_PREDEC:
    case OP_I_POSTINC:
    case OP_I_POSTDEC:
        return (op->op_flags & OPf_WANT) == OPf_WANT_VOID;

    case OP_LT:
    case OP_LE:
    case OP_GT:
    case OP_GE:
    case OP_EQ:
    case OP_NE:
    case OP_I_LT:
    case OP_I_LE:
    case OP_I_GT:
    case OP_I_GE:
    case OP_I_EQ:
    case OP_I_NE:
    case OP_NOT:
        return TRUE;

    case OP_AND:
    case OP_OR:
    case OP_COND_EXPR:
        return cLOGOPx(op)->op_other != NULL;

    case OP_ITER:
        return (fe->fn->kind == JIT_LOOP_PATTERN_A || fe->fn->kind == JIT_LOOP_PATTERN_B
                || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
            && op == fe->iter_op;

    case OP_NEXT:
    case OP_LAST:
        return (op->op_flags & OPf_SPECIAL) != 0
            && !(op->op_flags & (OPf_KIDS | OPf_STACKED));

    default:
        return fe_reject(fe, "discover", "unsupported_op", op);
    }
}

static FeInlineCall *
fe_find_inline_call_by_pushmark(FeCtx *fe, const OP *op)
{
    U16 i;
    for (i = 0; i < fe->num_inline_calls; i++) {
        if (fe->inline_calls[i].pushmark_op == op) {
            return &fe->inline_calls[i];
        }
    }
    return NULL;
}

static FeInlineCall *
fe_find_inline_call_by_entersub(FeCtx *fe, const OP *op)
{
    U16 i;
    for (i = 0; i < fe->num_inline_calls; i++) {
        if (fe->inline_calls[i].entersub_op == op) {
            return &fe->inline_calls[i];
        }
    }
    return NULL;
}

static I32
fe_callee_param_index(const FeCalleePlan *plan, PADOFFSET padix)
{
    U8 i;
    for (i = 0; i < plan->argc; i++) {
        if (plan->param_padix[i] == padix) {
            return (I32)i;
        }
    }
    return -1;
}

static I32
fe_callee_field_index(const FeCalleePlan *plan, PADOFFSET padix)
{
    U16 i;
    for (i = 0; i < plan->n_fields; i++) {
        if (plan->fields[i].padix == padix) {
            return (I32)plan->fields[i].fieldix;
        }
    }
    return -1;
}

static bool
fe_validate_pure_leaf_callee(pTHX_ CV *cv, U8 argc, bool is_method, FeCalleePlan *plan)
{
    OP *op;
    SV **saved_curpad = PL_curpad;
    bool has_multiparam = FALSE;
    bool saw_leavesub   = FALSE;
    int  csp = 0;

    memset(plan, 0, sizeof(*plan));
    plan->argc     = argc;
    plan->ret_type = JT_SV;

    if (!cv || SvTYPE((SV *)cv) != SVt_PVCV || CvISXSUB(cv)
        || !CvSTART(cv) || !CvROOT(cv) || CvCLONE(cv) || CvLVALUE(cv) || CvCONST(cv)) {
        return FALSE;
    }
    if (CvPADLIST(cv) && PadlistMAX(CvPADLIST(cv)) >= 1) {
        PL_curpad = PadARRAY(PadlistARRAY(CvPADLIST(cv))[1]);
    }

    op = CvSTART(cv);
    while (op && !has_multiparam) {
        if (op->op_type == OP_NEXTSTATE || op->op_type == OP_NULL) {
            op = op->op_next;
            continue;
        }
        if (op->op_type == OP_MULTIPARAM) {
            struct op_multiparam_aux *aux =
                (struct op_multiparam_aux *)cUNOP_AUXx(op)->op_aux;
            U8 i;
            if (!aux || aux->n_named != 0 || aux->slurpy != 0
                || aux->min_args != aux->n_positional
                || aux->n_positional != (size_t)argc
                || argc > JIT_MAX_INLINE_ARGS) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            for (i = 0; i < argc; i++) {
                if (aux->param_padix[i] == 0) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                plan->param_padix[i] = aux->param_padix[i];
            }
            has_multiparam = TRUE;
            op = op->op_next;
            break;
        }
        if (op->op_type == OP_PADRANGE) {
            U8 cnt = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
            U8 i;
            OP *aassign = op->op_next;
            PADNAMELIST *pnl = CvPADLIST(cv) ? PadlistNAMES(CvPADLIST(cv)) : NULL;
            if (!(op->op_private & OPpLVAL_INTRO)
                || !(op->op_flags & OPf_SPECIAL)
                || !pnl
                || cnt < 1 || cnt > argc
                || cnt > JIT_MAX_INLINE_ARGS || op->op_targ == 0
                || !aassign || aassign->op_type != OP_AASSIGN
                || (aassign->op_flags & OPf_MOD)
                || (aassign->op_private & OPpASSIGN_COMMON_AGG)
                || (aassign->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            for (i = 0; i < cnt; i++) {
                PADOFFSET pix = op->op_targ + i;
                PADNAME *pn = (pix <= (PADOFFSET)PadnamelistMAX(pnl))
                              ? PadnamelistARRAY(pnl)[pix] : NULL;
                if (!pn || !PadnamePV(pn) || PadnamePV(pn)[0] != '$') {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                plan->param_padix[i] = pix;
            }
            has_multiparam = TRUE;
            op = aassign->op_next;
            break;
        }
        if (op->op_type == OP_SHIFT) {
            U8 next_p = 0;
            while (op && op->op_type == OP_SHIFT) {
                OP *st = op->op_next;
                if ((op->op_flags & OPf_KIDS) || !st || st->op_type != OP_PADSV_STORE
                    || !(st->op_private & OPpLVAL_INTRO) || st->op_targ == 0
                    || next_p >= argc || next_p >= JIT_MAX_INLINE_ARGS) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                plan->param_padix[next_p++] = st->op_targ;
                op = st->op_next;
                while (op && (op->op_type == OP_NEXTSTATE || op->op_type == OP_NULL)) {
                    op = op->op_next;
                }
            }
            if (next_p == 0) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            has_multiparam = TRUE;
            break;
        }
        PL_curpad = saved_curpad;
        return FALSE;
    }
    if (!has_multiparam) {
        PL_curpad = saved_curpad;
        return FALSE;
    }

#ifdef ObjectFIELDS
    if (is_method && op && op->op_type == OP_METHSTART) {
        U32 max_fix = 0;
        if (!jit_extract_methstart_fields(op, plan->fields, JIT_MAX_VARS,
                                          &plan->n_fields, &max_fix)) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        op = op->op_next;
    }
#else
    PERL_UNUSED_ARG(is_method);
#endif

    while (op) {
        OPCODE t = op->op_type;
        if (plan->num_ops >= JIT_MAX_CALLEE_OPS) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        if (t == OP_NEXTSTATE) {
            if (CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE)) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            op = op->op_next;
            continue;
        }
        if (t == OP_NULL) {
            op = op->op_next;
            continue;
        }
        if (t == OP_LEAVESUB || (t == OP_RETURN && (op->op_flags & OPf_WANT) != OPf_WANT_LIST)) {
            plan->ops[plan->num_ops++] = op;
            saw_leavesub = TRUE;
            break;
        }
        switch (t) {
        case OP_CONST: {
            JitType ct = JT_VOID;
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !fe_const_type(aTHX_ op, &ct, NULL, NULL)) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            if (ct == JT_F64) plan->wants_f64 = TRUE;
            csp++;
            break;
        }
        case OP_PADSV:
            if ((op->op_flags & OPf_MOD)
                || (op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
                || op->op_targ == 0) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            if (fe_callee_param_index(plan, op->op_targ) < 0
                && fe_callee_field_index(plan, op->op_targ) < 0) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            csp++;
            break;
        case OP_MULTIDEREF: {
            MderefPlan mp;
            U16 s;
            if (!fe_decode_multideref(aTHX_ op, &mp) || mp.is_mod || mp.is_defer) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            for (s = 0; s < mp.num_steps; s++) {
                const MderefStep *st = &mp.steps[s];
                bool is_hv = (st->kind == MSTEP_RV_HV || st->kind == MSTEP_PAD_HV);
                if (st->kind == MSTEP_PAD_AV || st->kind == MSTEP_PAD_HV) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                if (st->root_padix != 0
                    && fe_callee_param_index(plan, st->root_padix) < 0) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                if (!st->is_const_idx) {
                    if (is_hv || fe_callee_param_index(plan, st->idx_padix) < 0) {
                        PL_curpad = saved_curpad;
                        return FALSE;
                    }
                }
            }
            csp++;
            break;
        }
        case OP_ADD: case OP_SUBTRACT: case OP_MULTIPLY: case OP_DIVIDE:
        case OP_I_ADD: case OP_I_SUBTRACT: case OP_I_MULTIPLY:
        case OP_I_DIVIDE: case OP_I_MODULO:
            if ((op->op_flags & OPf_STACKED) || (op->op_private & OPpTARGET_MY)
                || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR || csp < 2) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            if (t == OP_DIVIDE) plan->wants_f64 = TRUE;
            csp--;
            break;
        case OP_NEGATE: case OP_I_NEGATE:
        case OP_NOT:
        case OP_DEFINED:
        case OP_LENGTH:
        case OP_ORD:
            if (csp < 1) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            break;
        case OP_LT: case OP_LE: case OP_GT: case OP_GE: case OP_EQ: case OP_NE:
        case OP_I_LT: case OP_I_LE: case OP_I_GT: case OP_I_GE: case OP_I_EQ: case OP_I_NE:
        case OP_SEQ: case OP_SNE: case OP_SLT: case OP_SLE: case OP_SGT: case OP_SGE:
            if (csp < 2) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            csp--;
            break;
        default:
            PL_curpad = saved_curpad;
            return FALSE;
        }
        plan->ops[plan->num_ops++] = op;
        op = op->op_next;
    }

    PL_curpad = saved_curpad;
    if (!saw_leavesub || csp > 1) {
        return FALSE;
    }
    plan->returns_val = (csp == 1) ? TRUE : FALSE;
    plan->ret_type = JT_SV;
    if (csp == 1 && plan->num_ops >= 2) {
        OPCODE last_op = plan->ops[plan->num_ops - 2]->op_type;
        if (last_op == OP_DIVIDE || plan->wants_f64) {
            if (last_op == OP_ADD || last_op == OP_SUBTRACT || last_op == OP_MULTIPLY
                || last_op == OP_DIVIDE || last_op == OP_NEGATE || last_op == OP_CONST) {
                plan->ret_type = JT_F64;
            }
        }
        if (last_op == OP_LT || last_op == OP_LE || last_op == OP_GT || last_op == OP_GE
            || last_op == OP_EQ || last_op == OP_NE
            || last_op == OP_I_LT || last_op == OP_I_LE || last_op == OP_I_GT
            || last_op == OP_I_GE || last_op == OP_I_EQ || last_op == OP_I_NE
            || last_op == OP_SEQ || last_op == OP_SNE || last_op == OP_SLT
            || last_op == OP_SLE || last_op == OP_SGT || last_op == OP_SGE
            || last_op == OP_NOT || last_op == OP_DEFINED) {
            plan->ret_type = JT_BOOL;
        }
        else if (last_op == OP_LENGTH || last_op == OP_ORD
                 || last_op == OP_I_ADD || last_op == OP_I_SUBTRACT
                 || last_op == OP_I_MULTIPLY || last_op == OP_I_DIVIDE
                 || last_op == OP_I_MODULO || last_op == OP_I_NEGATE) {
            plan->ret_type = JT_I64;
        }
    }
    return TRUE;
}

static I32
fe_add_call_guard(FeCtx *fe, const JitCallGuard *cg)
{
    U16 i;
    for (i = 0; i < fe->fn->num_call_guards; i++) {
        const JitCallGuard *e = &fe->fn->call_guards[i];
        if (e->kind == cg->kind) {
            if (cg->kind == JIT_CGUARD_DIRECT
                && e->gv == cg->gv && e->cv == cg->cv && e->cv_root == cg->cv_root) {
                return (I32)i;
            }
            if (cg->kind == JIT_CGUARD_METHOD && e->stash == cg->stash) {
                return (I32)i;
            }
        }
    }
    if (fe->fn->num_call_guards >= JIT_MAX_CALL_GUARDS) {
        return -1;
    }
    i = fe->fn->num_call_guards++;
    fe->fn->call_guards[i] = *cg;
    return (I32)i;
}

static SV *
fe_sample_pad_sv(pTHX_ FeCtx *fe, PADOFFSET padix)
{
    if (fe->fn->kind == JIT_LOOP_PATTERN_B && padix == fe->fn->iter_padix) {
        SV *ary_sv = (fe->fn->ary_padix != 0) ? PL_curpad[fe->fn->ary_padix] : NULL;
        if (!ary_sv && fe->lo_op && fe->lo_op->op_type == OP_RV2AV
            && cUNOPx(fe->lo_op)->op_first
            && cUNOPx(fe->lo_op)->op_first->op_type == OP_PADSV) {
            SV *rv = PL_curpad[cUNOPx(fe->lo_op)->op_first->op_targ];
            if (rv && SvROK(rv) && SvTYPE(SvRV(rv)) == SVt_PVAV) {
                ary_sv = SvRV(rv);
            }
        }
        if (ary_sv && SvTYPE(ary_sv) == SVt_PVAV && AvFILLp((AV *)ary_sv) >= 0) {
            SV **elem = av_fetch((AV *)ary_sv, 0, 0);
            return elem ? *elem : NULL;
        }
        return NULL;
    }
    return PL_curpad[padix];
}

static OP *
fe_find_mark_consumer(OP *pushmark_op)
{
    OP *scan;
    int depth = 0;
    U16 steps = 0;
    if (!pushmark_op || pushmark_op->op_type != OP_PUSHMARK) {
        return NULL;
    }
    scan = pushmark_op->op_next;
    while (scan && steps < 64) {
        OPCODE t = scan->op_type;
        if (t == OP_PUSHMARK) {
            depth++;
        }
        else if (t == OP_PADRANGE && scan->op_next && scan->op_next->op_type == OP_PUSH) {
            depth++;
        }
        else if (t == OP_PUSH || t == OP_ENTERSUB) {
            if (depth == 0) {
                return scan;
            }
            depth--;
        }
        else if (t == OP_AND || t == OP_OR || t == OP_COND_EXPR
                 || t == OP_NEXT || t == OP_LAST || t == OP_ITER
                 || t == OP_LEAVELOOP || t == OP_NEXTSTATE) {
            return NULL;
        }
        scan = scan->op_next;
        steps++;
    }
    return NULL;
}

static bool
fe_try_recognize_inline_call(pTHX_ FeCtx *fe, OP *pushmark_op, OP *entersub_op)
{
    OP *list_first;
    OP *k;
    OP *last_k = NULL;
    OP *arg0 = NULL;
    OP *dispatch_op = NULL;
    int arg_cnt = 0;
    PADOFFSET invocant_padix = 0;
    bool is_method = FALSE;
    CV *cv = NULL;
    HV *stash = NULL;
    JitCallGuard cg;
    FeInlineCall ic;
    I32 gidx;

    if (fe->num_inline_calls >= JIT_MAX_INLINE_CALLS
        || !entersub_op || entersub_op->op_type != OP_ENTERSUB
        || !(entersub_op->op_flags & OPf_STACKED)
        || !(entersub_op->op_flags & OPf_KIDS)) {
        return FALSE;
    }

    list_first = cUNOPx(entersub_op)->op_first;
    if (list_first && list_first->op_type == OP_NULL && (list_first->op_flags & OPf_KIDS)) {
        list_first = cLISTOPx(list_first)->op_first;
    }
    if (list_first != pushmark_op) {
        return FALSE;
    }

    for (k = OpSIBLING(list_first); k; k = OpSIBLING(k)) {
        if (!arg0) {
            arg0 = k;
        }
        last_k = k;
        arg_cnt++;
    }
    if (!last_k || arg_cnt < 1) {
        return FALSE;
    }
    arg_cnt--; /* exclude dispatch_op */
    if (arg_cnt > JIT_MAX_INLINE_ARGS) {
        return FALSE;
    }

    dispatch_op = last_k;
    while (dispatch_op && dispatch_op->op_type == OP_NULL && (dispatch_op->op_flags & OPf_KIDS)) {
        dispatch_op = cUNOPx(dispatch_op)->op_first;
    }
    if (!dispatch_op
        || (dispatch_op->op_type != OP_GV && dispatch_op->op_type != OP_METHOD_NAMED)
        || dispatch_op->op_next != entersub_op) {
        return FALSE;
    }
    if (dispatch_op->op_type == OP_METHOD_NAMED) {
        if (arg_cnt < 1 || !arg0 || arg0->op_type != OP_PADSV
            || (arg0->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
            || arg0->op_targ == 0) {
            return FALSE;
        }
        invocant_padix = arg0->op_targ;
    }

    memset(&cg, 0, sizeof(cg));
    memset(&ic, 0, sizeof(ic));

    if (dispatch_op->op_type == OP_GV) {
        SV *gv_sv = (SV *)cGVOPx_gv(dispatch_op);
        if (!gv_sv) return FALSE;
        if (isGV(gv_sv)) {
            if (!GvGP((GV *)gv_sv)) return FALSE;
            cv = GvCVu((GV *)gv_sv);
            cg.gv = (GV *)gv_sv;
        }
        else if (SvROK(gv_sv) && SvTYPE(SvRV(gv_sv)) == SVt_PVCV) {
            cv = (CV *)SvRV(gv_sv);
            cg.gv = NULL;
        }
        else {
            return FALSE;
        }
        if (!cv) return FALSE;
        cg.kind    = JIT_CGUARD_DIRECT;
        cg.cv      = cv;
        cg.cv_root = CvROOT(cv);
        cg.sub_gen = PL_sub_generation;
    }
    else {
        SV *sample;
        SV *meth_sv = cMETHOPx_meth(dispatch_op);
        GV *mgv;
        struct mro_meta *meta;
        const char *pname;
        STRLEN plen;
        if (arg_cnt < 1 || invocant_padix == 0 || !meth_sv) return FALSE;
        sample = fe_sample_pad_sv(aTHX_ fe, invocant_padix);
        if (!sample || !SvROK(sample) || !SvOBJECT(SvRV(sample))) return FALSE;
        stash = SvSTASH(SvRV(sample));
        if (!stash) return FALSE;
        pname = HvNAME(stash);
        plen  = HvNAMELEN(stash);
        if (!pname || plen == 0 || plen >= sizeof(cg.pkg_name)) return FALSE;
        meta = HvMROMETA(stash);
        if (!meta) return FALSE;
        mgv = gv_fetchmethod_sv_flags(stash, meth_sv, 0);
        if (!mgv || !isGV(mgv)) return FALSE;
        cv = GvCV(mgv);
        if (!cv) return FALSE;
        is_method = TRUE;
        cg.kind      = JIT_CGUARD_METHOD;
        cg.cv        = cv;
        cg.stash     = stash;
        memcpy(cg.pkg_name, pname, plen);
        cg.pkg_name[plen] = '\0';
        cg.pkg_len   = plen;
        cg.pkg_gen   = meta->pkg_gen;
        cg.cache_gen = meta->cache_gen;
        cg.sub_gen   = PL_sub_generation;
    }

    if (!fe_validate_pure_leaf_callee(aTHX_ cv, (U8)arg_cnt, is_method, &ic.plan)) {
        return FALSE;
    }
    if ((entersub_op->op_flags & OPf_WANT) == OPf_WANT_LIST && !ic.plan.returns_val) {
        return FALSE;
    }
    gidx = fe_add_call_guard(fe, &cg);
    if (gidx < 0) {
        return FALSE;
    }

    ic.pushmark_op    = pushmark_op;
    ic.dispatch_op    = dispatch_op;
    ic.entersub_op    = entersub_op;
    ic.is_method      = is_method;
    ic.argc           = (U8)arg_cnt;
    ic.callee_cv      = cv;
    ic.expected_stash = stash;
    ic.guard_idx      = (U16)gidx;
    fe->inline_calls[fe->num_inline_calls++] = ic;
    return TRUE;
}

static bool
fe_try_recognize_push_av(pTHX_ FeCtx *fe, OP *pushmark_op, OP *push_op)
{
    OP *k0, *k1, *k2;
    I32 v0;
    FePushSite ps;
    if (fe->num_push_sites >= JIT_MAX_PUSH_SITES
        || !push_op || push_op->op_type != OP_PUSH
        || (push_op->op_flags & OPf_WANT) != OPf_WANT_VOID
        || !(push_op->op_flags & OPf_KIDS)) {
        return FALSE;
    }
    k0 = cLISTOPx(push_op)->op_first;
    if (k0 != pushmark_op) {
        return FALSE;
    }
    k1 = OpSIBLING(k0);
    if (!k1 || k1->op_type != OP_PADAV || k1->op_targ == 0
        || (k1->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))) {
        return FALSE;
    }
    k2 = OpSIBLING(k1);
    if (!k2 || OpSIBLING(k2) != NULL) {
        return FALSE;
    }
    v0 = fe_find_or_add_var(fe, k1->op_targ, JIT_VAR_READ | JIT_VAR_INVARIANT_SV);
    if (v0 < 0) {
        return FALSE;
    }
    if (fe->fn->vars[v0].entry_type != JT_VOID && fe->fn->vars[v0].entry_type != JT_AV) {
        return FALSE;
    }
    fe->fn->vars[v0].entry_type = JT_AV;
    fe->fn->vars[v0].loop_type  = JT_AV;
    ps.pushmark_op = pushmark_op;
    ps.padav_op    = k1;
    ps.push_op     = push_op;
    fe->push_sites[fe->num_push_sites++] = ps;
    return TRUE;
}

static bool
fe_discover_call_span(pTHX_ FeCtx *fe, OP *pushmark_op, OP *entersub_op, int depth)
{
    OP *c = pushmark_op;
    if (depth >= JIT_MAX_MARK_DEPTH) {
        return fe_reject(fe, "discover", "mark_depth", pushmark_op);
    }
    while (c) {
        if (fe->num_ops >= JIT_FE_MAX_OPS) {
            return fe_reject(fe, "discover", "max_ops", c);
        }
        if (c == pushmark_op) {
            fe->ops[fe->num_ops++] = c;
            c = c->op_next;
            continue;
        }
        if (c == entersub_op) {
            fe->ops[fe->num_ops++] = c;
            return TRUE;
        }
        if (c->op_type == OP_PUSHMARK) {
            OP *sub_cons = fe_find_mark_consumer(c);
            if (!sub_cons || sub_cons->op_type != OP_ENTERSUB
                || !fe_try_recognize_inline_call(aTHX_ fe, c, sub_cons)) {
                return fe_reject(fe, "discover", "unsupported_op", c);
            }
            if (!fe_discover_call_span(aTHX_ fe, c, sub_cons, depth + 1)) {
                return FALSE;
            }
            c = sub_cons->op_next;
            continue;
        }
        if (c->op_type == OP_GV || c->op_type == OP_METHOD_NAMED) {
            if (c->op_next != entersub_op) {
                return fe_reject(fe, "discover", "unsupported_op", c);
            }
            fe->ops[fe->num_ops++] = c;
            c = c->op_next;
            continue;
        }
        if (c->op_type == OP_PADSV) {
            if ((c->op_private & (OPpPAD_STATE | OPpLVAL_INTRO)) || c->op_targ == 0) {
                return fe_reject(fe, "discover", "whitelist_failed", c);
            }
            if (fe_find_or_add_var(fe, c->op_targ, JIT_VAR_READ) < 0) {
                return fe_reject(fe, "discover", "var_limit", c);
            }
            fe->ops[fe->num_ops++] = c;
            c = c->op_next;
            continue;
        }
        if (c->op_type == OP_ADD || c->op_type == OP_SUBTRACT || c->op_type == OP_MULTIPLY
            || c->op_type == OP_DIVIDE || c->op_type == OP_I_ADD || c->op_type == OP_I_SUBTRACT
            || c->op_type == OP_I_MULTIPLY || c->op_type == OP_I_DIVIDE || c->op_type == OP_I_MODULO) {
            if ((c->op_flags & OPf_STACKED) || (c->op_private & OPpTARGET_MY)) {
                return fe_reject(fe, "discover", "whitelist_failed", c);
            }
            fe->ops[fe->num_ops++] = c;
            c = c->op_next;
            continue;
        }
        if (c->op_type == OP_LENGTH || c->op_type == OP_ORD) {
            if ((c->op_flags & OPf_WANT) != OPf_WANT_SCALAR || !(c->op_flags & OPf_KIDS)) {
                return fe_reject(fe, "discover", "whitelist_failed", c);
            }
            fe->ops[fe->num_ops++] = c;
            c = c->op_next;
            continue;
        }
        if (c->op_type == OP_DEFINED || c->op_type == OP_REF) {
            if ((c->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || (c->op_type == OP_REF && (!(c->op_private & OPpTRUEBOOL) || !(c->op_flags & OPf_KIDS)))) {
                return fe_reject(fe, "discover", "whitelist_failed", c);
            }
            fe->ops[fe->num_ops++] = c;
            c = c->op_next;
            continue;
        }
        if (!fe_is_whitelisted_op(aTHX_ fe, c)) {
            return fe_reject(fe, "discover", "whitelist_failed", c);
        }
        fe->ops[fe->num_ops++] = c;
        c = c->op_next;
    }
    return fe_reject(fe, "discover", "unterminated_call", pushmark_op);
}

static bool
fe_discover_ops(pTHX_ FeCtx *fe)
{
    OP *stack[JIT_FE_MAX_OPS];
    U16 top = 0;

    if (PL_curcop
        && (CopHINTS_get(PL_curcop) & (HINT_BYTES | HINT_LOCALE))) {
        return fe_reject(fe, "discover", "bytes_or_locale_pragma", fe->entry_op);
    }
    stack[top++] = fe->cond_start;
    while (top > 0) {
        OP *op = stack[--top];
        if (!op || op == fe->leaveloop || op == fe->exit_op) {
            continue;
        }
        if (fe_has_op(fe, op)) {
            continue;
        }
        if (fe->num_ops >= JIT_FE_MAX_OPS) {
            return fe_reject(fe, "discover", "max_ops", op);
        }
        if (op->op_type == OP_PUSHMARK) {
            OP *cons = fe_find_mark_consumer(op);
            if (cons && cons->op_type == OP_ENTERSUB
                && fe_try_recognize_inline_call(aTHX_ fe, op, cons)) {
                if (!fe_discover_call_span(aTHX_ fe, op, cons, 0)) {
                    return FALSE;
                }
                if (cons->op_next && cons->op_next != fe->leaveloop && cons->op_next != fe->exit_op) {
                    if (top >= JIT_FE_MAX_OPS) return FALSE;
                    stack[top++] = cons->op_next;
                }
                continue;
            }
            if (cons && cons->op_type == OP_PUSH
                && fe_try_recognize_push_av(aTHX_ fe, op, cons)) {
                fe->ops[fe->num_ops++] = op;
                if (op->op_next && op->op_next != fe->leaveloop && op->op_next != fe->exit_op) {
                    if (top >= JIT_FE_MAX_OPS) return FALSE;
                    stack[top++] = op->op_next;
                }
                continue;
            }
            return fe_reject(fe, "discover", "unsupported_op", op);
        }
        if (!fe_is_whitelisted_op(aTHX_ fe, op)) {
            return fe_reject(fe, "discover", "whitelist_failed", op);
        }
        fe->ops[fe->num_ops++] = op;

        if (op->op_type == OP_NEXT) {
            if (top >= JIT_FE_MAX_OPS) return FALSE;
            stack[top++] = fe->continue_op;
            continue;
        }
        if (op->op_type == OP_LAST) {
            continue;
        }
        if (op->op_type == OP_AND || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
            OP *oth = cLOGOPx(op)->op_other;
            if (oth && oth != fe->leaveloop && oth != fe->exit_op) {
                if (top >= JIT_FE_MAX_OPS) return FALSE;
                stack[top++] = oth;
            }
        }
        if (op->op_next && op->op_next != fe->leaveloop && op->op_next != fe->exit_op) {
            if (top >= JIT_FE_MAX_OPS) return FALSE;
            stack[top++] = op->op_next;
        }
    }
    return fe->num_ops > 0;
}

static bool
fe_init_var_types(pTHX_ FeCtx *fe)
{
    U16 i;
    for (i = 0; i < fe->fn->num_vars; i++) {
        JitVarInfo *vi = &fe->fn->vars[i];
        SV *sv;
        if (vi->flags & JIT_VAR_LOOP_ITER) {
            continue;
        }
        if (vi->flags & JIT_VAR_LOOP_LOCAL) {
            vi->entry_type = JT_VOID;
            vi->loop_type  = JT_VOID;
            continue;
        }
        if (vi->flags & JIT_VAR_INVARIANT_SV) {
            if (vi->flags & JIT_VAR_WRITTEN) {
                return FALSE;
            }
            sv = PL_curpad[vi->padix];
            if (!sv) {
                return FALSE;
            }
            if (vi->entry_type == JT_AV) {
                if ((SvFLAGS(sv) & JIT_AV_PLAIN_MASK) != JIT_AV_PLAIN_EXPECT) {
                    return FALSE;
                }
            }
            else if (vi->entry_type == JT_HV) {
                if ((SvFLAGS(sv) & JIT_HV_PLAIN_MASK) != JIT_HV_PLAIN_EXPECT) {
                    return FALSE;
                }
            }
            else {
                if (SvGMAGICAL(sv) || (!SvROK(sv) && !SvPOK(sv))) {
                    return FALSE;
                }
                vi->entry_type = JT_SV;
                vi->loop_type  = JT_SV;
            }
            continue;
        }
        sv = PL_curpad[vi->padix];
        if (!sv) {
            return FALSE;
        }
        if ((SvFLAGS(sv) & JIT_SV_READ_IV_MASK) == JIT_SV_READ_IV_EXPECT
            && !(SvFLAGS(sv) & SVf_NOK)) {
            vi->entry_type = JT_I64;
            vi->loop_type  = JT_I64;
        }
        else if ((SvFLAGS(sv) & JIT_SV_READ_NV_MASK) == JIT_SV_READ_NV_EXPECT) {
            vi->entry_type = JT_F64;
            vi->loop_type  = JT_F64;
        }
        else if (!SvGMAGICAL(sv) && !SvMAGICAL(sv)
                 && (!(vi->flags & JIT_VAR_WRITTEN)
                     || (!SvREADONLY(sv) && !(SvFLAGS(sv) & SVf_PROTECT)
                         && SvTYPE(sv) <= SVt_PVMG))) {
            vi->entry_type = JT_SV;
            vi->loop_type  = JT_SV;
        }
        else {
            return fe_reject(fe, "var_types", "var_type_unsupported", fe->entry_op);
        }
    }
    for (i = 0; i < fe->fn->num_dyn_keys; i++) {
        U16 dv = fe->fn->dyn_key_var[i];
        if (dv >= fe->fn->num_vars
            || (fe->fn->vars[dv].flags & (JIT_VAR_LOOP_ITER | JIT_VAR_LOOP_LOCAL | JIT_VAR_WRITTEN))) {
            return fe_reject(fe, "var_types", "dyn_key_not_invariant", fe->entry_op);
        }
    }
    return TRUE;
}

static bool
fe_op_propagates_f64(U16 t)
{
    switch (t) {
    case OP_ADD:
    case OP_SUBTRACT:
    case OP_MULTIPLY:
    case OP_DIVIDE:
    case OP_NEGATE:
    case OP_LT: case OP_LE: case OP_GT: case OP_GE: case OP_EQ: case OP_NE:
    case OP_SASSIGN:
    case OP_PADSV_STORE:
    case OP_AELEMFASTLEX_STORE:
    case OP_COND_EXPR:
        return TRUE;
    default:
        return FALSE;
    }
}

static void
fe_compute_expr_f64(pTHX_ FeCtx *fe)
{
    U16 i;
    bool changed = TRUE;

    for (i = 0; i < fe->num_ops; i++) {
        OP *op = fe->ops[i];
        JitType ct = JT_VOID;
        fe->op_wants_f64[i] = FALSE;
        if (op->op_type == OP_DIVIDE
            || (op->op_type == OP_CONST
                && fe_const_type(aTHX_ op, &ct, NULL, NULL)
                && ct == JT_F64)) {
            fe->op_wants_f64[i] = TRUE;
        }
        else if (op->op_type == OP_PADSV || op->op_type == OP_PADSV_STORE) {
            I32 v_idx = fe_find_var(fe, op->op_targ);
            if (v_idx >= 0 && fe->fn->vars[v_idx].loop_type == JT_F64) {
                fe->op_wants_f64[i] = TRUE;
            }
        }
    }

    while (changed) {
        changed = FALSE;
        for (i = 0; i < fe->num_ops; i++) {
            OP *op = fe->ops[i];
            OP *kid;
            if (!fe_op_propagates_f64((U16)op->op_type) || !(op->op_flags & OPf_KIDS)) {
                continue;
            }
            for (kid = cUNOPx(op)->op_first; kid; kid = OpSIBLING(kid)) {
                I32 kidx = fe_op_index(fe, kid);
                if (kidx >= 0 && fe->op_wants_f64[kidx] && !fe->op_wants_f64[i]) {
                    fe->op_wants_f64[i] = TRUE;
                    changed = TRUE;
                }
            }
            if (fe->op_wants_f64[i]) {
                for (kid = cUNOPx(op)->op_first; kid; kid = OpSIBLING(kid)) {
                    I32 kidx = fe_op_index(fe, kid);
                    if (kidx >= 0 && fe_op_propagates_f64((U16)kid->op_type)
                        && !fe->op_wants_f64[kidx]) {
                        fe->op_wants_f64[kidx] = TRUE;
                        changed = TRUE;
                    }
                }
            }
        }
    }
}

static bool
fe_infer_types(pTHX_ FeCtx *fe)
{
    U16 iter, i;
    bool changed = TRUE;

    /* Per-expression stack-type propagation over linear op chains */
    for (iter = 0; iter < 8 && changed; iter++) {
        JitType tstk[JIT_MAX_STACK_LIVE];
        PADOFFSET lval_pad[JIT_MAX_STACK_LIVE];
        int tsp = 0;
        changed = FALSE;

        for (i = 0; i < fe->num_ops; i++) {
            OP *op = fe->ops[i];
            OPCODE t = op->op_type;
            switch (t) {
            case OP_NEXTSTATE:
            case OP_UNSTACK:
            case OP_ENTER:
            case OP_LEAVE:
            case OP_AND:
            case OP_OR:
            case OP_COND_EXPR:
            case OP_ITER:
            case OP_NEXT:
            case OP_LAST:
                tsp = 0;
                break;

        case OP_CONST: {
                JitType ct = JT_I64;
                if (tsp < JIT_MAX_STACK_LIVE && fe_const_type(aTHX_ op, &ct, NULL, NULL)) {
                    tstk[tsp] = ct;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;
            }

            case OP_PADSV: {
                I32 v = fe_find_var(fe, op->op_targ);
                if (v >= 0 && tsp < JIT_MAX_STACK_LIVE) {
                    JitType vt = fe->fn->vars[v].loop_type;
                    tstk[tsp] = (vt == JT_VOID) ? JT_I64 : vt;
                    lval_pad[tsp] = (op->op_flags & OPf_MOD) ? op->op_targ : 0;
                    tsp++;
                }
                break;
            }

            case OP_GVSV:
                if (tsp < JIT_MAX_STACK_LIVE && fe->iter_elem_var >= 0) {
                    tstk[tsp] = fe->fn->vars[fe->iter_elem_var].loop_type;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;

            case OP_MULTIDEREF: {
                MderefPlan mp;
                if (tsp < JIT_MAX_STACK_LIVE) {
                    tstk[tsp] = (fe_decode_multideref(aTHX_ op, &mp) && mp.is_exists)
                                ? JT_BOOL : JT_SV;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;
            }
            case OP_AELEMFAST_LEX:
                if (tsp < JIT_MAX_STACK_LIVE) {
                    tstk[tsp] = JT_SV;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;

            case OP_PADAV:
                if (tsp < JIT_MAX_STACK_LIVE) {
                    bool is_av_ref = (((op->op_flags & OPf_REF)
                                       && op->op_next && op->op_next->op_type == OP_AV2ARYLEN)
                                      || fe_find_push_site_by_padav(fe, op) != NULL);
                    tstk[tsp] = is_av_ref ? JT_AV : JT_I64;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;

            case OP_RV2AV:
            case OP_AV2ARYLEN:
                if (tsp >= 1) {
                    tstk[tsp - 1] = JT_I64;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_REF:
                if (tsp >= 1) {
                    tstk[tsp - 1] = JT_BOOL;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_PADRANGE: {
                I32 v1 = fe_find_var(fe, op->op_targ + 1);
                if (tsp + 2 <= JIT_MAX_STACK_LIVE && v1 >= 0) {
                    JitType vt = fe->fn->vars[v1].loop_type;
                    tstk[tsp]     = JT_AV;
                    lval_pad[tsp] = 0;
                    tstk[tsp + 1]     = (vt == JT_VOID) ? JT_I64 : vt;
                    lval_pad[tsp + 1] = 0;
                    tsp += 2;
                }
                break;
            }

            case OP_PUSH:
                if (tsp >= 2) {
                    tsp -= 2;
                }
                break;

            case OP_DEFINED:
                if (tsp >= 1) {
                    tstk[tsp - 1] = JT_BOOL;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_LENGTH:
            case OP_ORD:
                if (tsp >= 1) {
                    tstk[tsp - 1] = JT_I64;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_INDEX: {
                int argc = 0;
                OP *kid;
                for (kid = cLISTOPx(op)->op_first; kid; kid = OpSIBLING(kid)) {
                    if (kid->op_type != OP_PUSHMARK && kid->op_type != OP_NULL) argc++;
                }
                if (tsp >= argc && argc >= 2) {
                    tsp -= argc;
                    tstk[tsp] = JT_I64;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;
            }

            case OP_CONCAT:
                if (tsp >= 2) {
                    tsp -= 2;
                    if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                        tstk[tsp] = JT_SV;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
                }
                break;

            case OP_MULTICONCAT: {
                UNOP_AUX_item *aux = cUNOP_AUXx(op)->op_aux;
                int nargs = aux ? (int)aux[PERL_MULTICONCAT_IX_NARGS].ssize : 0;
                if (tsp >= nargs) {
                    tsp -= nargs;
                    if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                        tstk[tsp] = JT_SV;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
                }
                break;
            }

            case OP_AELEMFASTLEX_STORE:
                if (tsp >= 1 && (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR) {
                    tsp--;
                }
                break;

            case OP_PUSHMARK:
            case OP_GV:
            case OP_METHOD_NAMED:
                break;

            case OP_ENTERSUB: {
                FeInlineCall *ic = fe_find_inline_call_by_entersub(fe, op);
                if (ic && tsp >= ic->argc) {
                    bool any_arg_f64 = FALSE;
                    U8 ai;
                    for (ai = 0; ai < ic->argc; ai++) {
                        if (tstk[tsp - ic->argc + ai] == JT_F64) {
                            any_arg_f64 = TRUE;
                        }
                    }
                    tsp -= ic->argc;
                    if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                        JitType rt = ic->plan.ret_type;
                        if (rt == JT_SV && (ic->plan.wants_f64 || any_arg_f64)) {
                            rt = JT_F64;
                        }
                        tstk[tsp] = rt;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
                }
                break;
            }

            case OP_PADSV_STORE: {
                I32 v = fe_find_var(fe, op->op_targ);
                if (v >= 0 && tsp >= 1) {
                    JitType rhs_t = tstk[tsp - 1];
                    if (rhs_t == JT_SV) {
                        if (fe->fn->vars[v].entry_type == JT_SV) {
                            rhs_t = JT_SV;
                        }
                        else if (fe->fn->vars[v].loop_type == JT_F64) {
                            rhs_t = JT_F64;
                        }
                        else if (fe->fn->vars[v].loop_type == JT_I64) {
                            rhs_t = JT_I64;
                        }
                    }
                    if (fe->fn->vars[v].loop_type == JT_VOID) {
                        fe->fn->vars[v].loop_type = rhs_t;
                        changed = TRUE;
                    }
                    else if (rhs_t == JT_F64 && fe->fn->vars[v].loop_type == JT_I64) {
                        fe->fn->vars[v].loop_type = JT_F64;
                        changed = TRUE;
                    }
                    if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR) {
                        tsp--;
                    }
                }
                break;
            }

            case OP_SASSIGN:
                if (tsp >= 2) {
                    JitType rhs_t = tstk[tsp - 2];
                    if (lval_pad[tsp - 1] != 0) {
                        I32 v = fe_find_var(fe, lval_pad[tsp - 1]);
                        if (rhs_t == JT_SV) {
                            if (v >= 0 && fe->fn->vars[v].entry_type == JT_SV) {
                                rhs_t = JT_SV;
                            }
                            else if (v >= 0 && fe->fn->vars[v].loop_type == JT_F64) {
                                rhs_t = JT_F64;
                            }
                            else if (v >= 0 && fe->fn->vars[v].loop_type == JT_I64) {
                                rhs_t = JT_I64;
                            }
                        }
                        if (v >= 0 && (fe->fn->vars[v].loop_type == JT_VOID
                                       || (rhs_t == JT_F64 && fe->fn->vars[v].loop_type == JT_I64))) {
                            fe->fn->vars[v].loop_type = rhs_t;
                            changed = TRUE;
                        }
                    }
                    tsp -= 2;
                    if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                        tstk[tsp] = rhs_t;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
                }
                break;

            case OP_ADD:
            case OP_SUBTRACT:
            case OP_MULTIPLY:
            case OP_DIVIDE: {
                if (tsp >= 2) {
                    JitType res_t = (t == OP_DIVIDE || tstk[tsp - 2] == JT_F64 || tstk[tsp - 1] == JT_F64)
                                    ? JT_F64 : JT_I64;
                    if ((op->op_flags & OPf_STACKED) && lval_pad[tsp - 2] != 0) {
                        I32 v = fe_find_var(fe, lval_pad[tsp - 2]);
                        if (v >= 0 && res_t == JT_F64 && fe->fn->vars[v].loop_type != JT_F64) {
                            fe->fn->vars[v].loop_type = JT_F64;
                            changed = TRUE;
                        }
                    }
                    else if (op->op_private & OPpTARGET_MY) {
                        I32 v = fe_find_var(fe, op->op_targ);
                        if (v >= 0 && res_t == JT_F64 && fe->fn->vars[v].loop_type != JT_F64) {
                            fe->fn->vars[v].loop_type = JT_F64;
                            changed = TRUE;
                        }
                    }
                    tsp -= 2;
                    if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                        tstk[tsp] = res_t;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
                }
                break;
            }

            case OP_I_ADD:
            case OP_I_SUBTRACT:
            case OP_I_MULTIPLY:
            case OP_I_DIVIDE:
            case OP_I_MODULO:
                if (tsp >= 2) {
                    if (tstk[tsp - 2] == JT_F64 || tstk[tsp - 1] == JT_F64) {
                        return FALSE;
                    }
                    tsp -= 2;
                    if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                        tstk[tsp] = JT_I64;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
                }
                break;

            case OP_NEGATE:
            case OP_I_NEGATE:
                if (tsp >= 1) {
                    if (t == OP_I_NEGATE && tstk[tsp - 1] == JT_F64) {
                        return FALSE;
                    }
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_PREINC:
            case OP_PREDEC:
            case OP_POSTINC:
            case OP_POSTDEC:
            case OP_I_PREINC:
            case OP_I_PREDEC:
            case OP_I_POSTINC:
            case OP_I_POSTDEC:
                if (tsp >= 1) {
                    tsp--;
                }
                break;

            case OP_LT: case OP_LE: case OP_GT: case OP_GE: case OP_EQ: case OP_NE:
            case OP_I_LT: case OP_I_LE: case OP_I_GT: case OP_I_GE: case OP_I_EQ: case OP_I_NE:
            case OP_SEQ: case OP_SNE: case OP_SLT: case OP_SLE: case OP_SGT: case OP_SGE:
                if (tsp >= 2) {
                    tsp -= 2;
                    tstk[tsp] = JT_BOOL;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;

            case OP_NOT:
                if (tsp >= 1) {
                    tstk[tsp - 1] = JT_BOOL;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            default:
                break;
            }
        }
    }
    fe_compute_expr_f64(aTHX_ fe);
    return TRUE;
}

static I32
fe_find_bmap(const FeCtx *fe, const OP *op)
{
    U16 i;
    for (i = 0; i < fe->num_bmap; i++) {
        if (fe->bmap[i].leader_op == op) {
            return (I32)i;
        }
    }
    return -1;
}

static I32
fe_add_leader(FeCtx *fe, OP *op, bool is_hdr)
{
    I32 idx = fe_find_bmap(fe, op);
    I32 bb;
    if (idx >= 0) {
        return (I32)fe->bmap[idx].bb_id;
    }
    if (fe->num_bmap >= JIT_MAX_BLOCKS) {
        return -1;
    }
    bb = jit_ir_new_block(fe->fn, is_hdr);
    if (bb < 0) {
        return -1;
    }
    idx = (I32)fe->num_bmap++;
    fe->bmap[idx].leader_op = op;
    fe->bmap[idx].bb_id     = (U16)bb;
    fe->bmap[idx].is_header = is_hdr;
    return bb;
}

static I32
fe_ensure_f64(FeCtx *fe, U16 bb_id, I32 val_id, JitType *io_type)
{
    if (*io_type == JT_F64) {
        return val_id;
    }
    if (*io_type == JT_I64) {
        I32 conv = jit_ir_emit(fe->fn, bb_id, JIR_I64_TO_F64, JT_F64, val_id, JIT_VAL_NONE);
        *io_type = JT_F64;
        return conv;
    }
    return -1;
}

static I32
fe_to_bool(FeCtx *fe, U16 bb_id, I32 val_id, JitType type)
{
    if (type == JT_BOOL) {
        return val_id;
    }
    if (type == JT_I64) {
        I32 z = jit_ir_emit_const_i64(fe->fn, bb_id, 0);
        return jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, JCMP_NE, val_id, z);
    }
    if (type == JT_F64) {
        I32 z = jit_ir_emit_const_f64(fe->fn, bb_id, 0.0);
        return jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_F64, JCMP_NE, val_id, z);
    }
    return -1;
}

static U8
fe_snap_rebuild_kind(const FeCtx *fe, U8 block_depth)
{
    if (fe->fn->kind == JIT_LOOP_PATTERN_A) {
        return block_depth > 0 ? JIT_REBUILD_LAZYIV_BLOCK : JIT_REBUILD_LAZYIV;
    }
    if (fe->fn->kind == JIT_LOOP_PATTERN_B) {
        return block_depth > 0 ? JIT_REBUILD_ARY_BLOCK : JIT_REBUILD_ARY;
    }
    if (fe->fn->kind == JIT_LOOP_PATTERN_LIST) {
        return block_depth > 0 ? JIT_REBUILD_LIST_BLOCK : JIT_REBUILD_LIST;
    }
    return block_depth > 0 ? JIT_REBUILD_PLAIN_BLOCK : JIT_REBUILD_PLAIN;
}

static I32
fe_build_snap(FeCtx *fe, OP *resume_op, COP *resume_cop, U8 block_depth,
              bool check_sig, const I32 *cur_vals,
              const OpStackEntry *stk, int sp, int stacked_lval_idx)
{
    JitSnapSpec snap;
    U16 v;
    int s;
    (void)stacked_lval_idx;
    memset(&snap, 0, sizeof(snap));
    snap.resume_op          = resume_op;
    snap.resume_cop         = resume_cop;
    snap.rebuild_loop_cx    = fe_snap_rebuild_kind(fe, block_depth);
    snap.block_depth        = block_depth;
    snap.check_signals      = check_sig ? 1 : 0;
    snap.loop_iter_is_defgv = fe->fn->iter_is_defgv ? 1 : 0;
    snap.loop_is_reversed   = fe->fn->is_reversed ? 1 : 0;
    snap.deopt_reason       = check_sig ? JIT_DEOPT_SIGNAL : JIT_DEOPT_TYPE_GUARD;
    snap.loop_cur_val_id    = JIT_VAL_NONE;
    snap.loop_end_val_id    = JIT_VAL_NONE;
    snap.loop_ary_val_id    = JIT_VAL_NONE;
    snap.loop_elem_val_id   = JIT_VAL_NONE;

    if (fe->fn->kind == JIT_LOOP_PATTERN_B) {
        snap.loop_ary_val_id  = fe->ary_av_val;
        snap.loop_cur_val_id  = cur_vals[fe->ary_ix_var];
        snap.loop_elem_val_id = cur_vals[fe->iter_elem_var];
    }
    else if (fe->fn->kind == JIT_LOOP_PATTERN_LIST) {
        snap.loop_cur_val_id  = cur_vals[fe->ary_ix_var];
        snap.loop_elem_val_id = cur_vals[fe->iter_elem_var];
    }

    for (v = 0; v < fe->fn->num_vars; v++) {
        const JitVarInfo *vi = &fe->fn->vars[v];
        if (vi->flags & JIT_VAR_LOOP_ITER) {
            if (fe->fn->kind == JIT_LOOP_PATTERN_A) {
                snap.loop_cur_val_id = cur_vals[v];
                snap.loop_end_val_id = fe->hi_val;
            }
            continue;
        }
        if ((vi->flags & JIT_VAR_WRITTEN)
            && !(vi->loop_type == JT_SV && !(vi->flags & JIT_VAR_LOOP_LOCAL))) {
            if (cur_vals[v] >= 0) {
                snap.pad_var_idx[snap.num_pad_slots] = v;
                snap.pad_val_id[snap.num_pad_slots]  = cur_vals[v];
                snap.num_pad_slots++;
            }
        }
    }

    for (s = 0; s < sp; s++) {
        if (snap.num_stack_slots >= JIT_MAX_STACK_LIVE) {
            return -1;
        }
        if (stk[s].is_pad_lval) {
            snap.stack_kind[snap.num_stack_slots]   = DEOPT_DEST_STACK_PAD_SV;
            snap.stack_padix[snap.num_stack_slots]  = stk[s].padix;
            snap.stack_val_id[snap.num_stack_slots] = JIT_VAL_NONE;
        }
        else if (stk[s].type == JT_I64) {
            snap.stack_kind[snap.num_stack_slots]   = DEOPT_DEST_STACK_IV;
            snap.stack_padix[snap.num_stack_slots]  = 0;
            snap.stack_val_id[snap.num_stack_slots] = stk[s].val_id;
        }
        else if (stk[s].type == JT_F64) {
            snap.stack_kind[snap.num_stack_slots]   = DEOPT_DEST_STACK_NV;
            snap.stack_padix[snap.num_stack_slots]  = 0;
            snap.stack_val_id[snap.num_stack_slots] = stk[s].val_id;
        }
        else if (stk[s].type == JT_SV || stk[s].type == JT_AV) {
            snap.stack_kind[snap.num_stack_slots]   = DEOPT_DEST_STACK_SV;
            snap.stack_padix[snap.num_stack_slots]  = 0;
            snap.stack_val_id[snap.num_stack_slots] = stk[s].val_id;
        }
        else {
            return -1;
        }
        snap.num_stack_slots++;
    }

    return jit_ir_add_snap(fe->fn, &snap);
}

static bool
fe_lower_block(pTHX_ FeCtx *fe, U16 bb_id, OP *start_op)
{
    OP *op = start_op;
    I32 cur_vals[JIT_MAX_VARS];
    OpStackEntry stk[JIT_MAX_STACK_LIVE];
    int sp = 0;
    FeMarkFrame marks[JIT_MAX_MARK_DEPTH];
    int mark_sp = 0;
    COP *cur_cop = fe->in_cop[bb_id];
    U8 bdepth = fe->in_bdepth[bb_id];
    U16 v;
    bool terminated = FALSE;

    for (v = 0; v < JIT_MAX_VARS; v++) {
        cur_vals[v] = fe->in_vals[bb_id][v];
    }

    if (fe->has_in_stack_bool[bb_id]) {
        stk[sp].val_id      = fe->in_stack_bool[bb_id];
        stk[sp].type        = JT_BOOL;
        stk[sp].is_pad_lval = FALSE;
        stk[sp].is_sv_lval  = FALSE;
        stk[sp].padix       = 0;
        sp++;
    }

    /* Pattern B / List: load current element at top of body_bb BEFORE JIR_CHECK_SIG */
    if ((fe->fn->kind == JIT_LOOP_PATTERN_B || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
        && bb_id == fe->body_bb) {
        COP *iter_cop = cur_cop;
        I32 snap_iter, elem_id;
        if (!iter_cop && fe->body_start && fe->body_start->op_type == OP_NEXTSTATE) {
            iter_cop = (COP *)fe->body_start;
        }
        snap_iter = fe_build_snap(fe, fe->iter_op, iter_cop, 0, FALSE,
                                  cur_vals, NULL, 0, -1);
        if (snap_iter < 0) return FALSE;
        fe->fn->snaps[snap_iter].rebuild_loop_cx =
            (fe->fn->kind == JIT_LOOP_PATTERN_LIST) ? JIT_REBUILD_LIST_ITER : JIT_REBUILD_ARY_ITER;
        if (fe->fn->kind == JIT_LOOP_PATTERN_LIST) {
            elem_id = jit_ir_emit(fe->fn, bb_id, JIR_LOAD_LIST_ELEM, JT_SV,
                                  fe->ary_base_val, cur_vals[fe->ary_ix_var]);
        }
        else {
            elem_id = jit_ir_emit(fe->fn, bb_id, JIR_LOAD_ITER_ELEM, JT_SV,
                                  cur_vals[fe->ary_ix_var], JIT_VAL_NONE);
        }
        if (elem_id < 0) return FALSE;
        fe->fn->insns[elem_id].snap_id = snap_iter;
        cur_vals[fe->iter_elem_var] = elem_id;
    }

    /* Emit top-of-loop signal check before any body mutation */
    if (((fe->fn->kind == JIT_LOOP_PATTERN_A || fe->fn->kind == JIT_LOOP_PATTERN_B
          || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
         && bb_id == fe->body_bb)
        || (fe->fn->kind == JIT_LOOP_PATTERN_C && bb_id == fe->header_bb)) {
        OP *sig_resume = (fe->fn->kind == JIT_LOOP_PATTERN_C) ? fe->cond_start : fe->body_start;
        COP *sig_cop = cur_cop;
        I32 snap_id, sig_ins;
        if (!sig_cop && fe->body_start && fe->body_start->op_type == OP_NEXTSTATE) {
            sig_cop = (COP *)fe->body_start;
        }
        snap_id = fe_build_snap(fe, sig_resume, sig_cop, 0, TRUE,
                                cur_vals, NULL, 0, -1);
        if (snap_id < 0) {
            return FALSE;
        }
        sig_ins = jit_ir_emit(fe->fn, bb_id, JIR_CHECK_SIG, JT_VOID,
                              JIT_VAL_NONE, JIT_VAL_NONE);
        if (sig_ins < 0) {
            return FALSE;
        }
        fe->fn->insns[sig_ins].snap_id = snap_id;
    }

    while (op != NULL && !terminated) {
        OPCODE t = op->op_type;

        if (op != start_op) {
            I32 bidx = fe_find_bmap(fe, op);
            if (bidx >= 0) {
                U16 tgt = fe->bmap[bidx].bb_id;
                if (tgt == fe->header_bb) {
                    if (sp != 0 || fe->num_backedges >= JIT_MAX_PREDS) {
                        return FALSE;
                    }
                    if (fe->fn->kind == JIT_LOOP_PATTERN_A) {
                        I32 one, i_next;
                        if (fe->iter_elem_var < 0 || cur_vals[fe->iter_elem_var] < 0) return FALSE;
                        one    = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                        i_next = jit_ir_emit(fe->fn, bb_id, JIR_ADD_I64_WRAP, JT_I64,
                                             cur_vals[fe->iter_elem_var], one);
                        if (one < 0 || i_next < 0) return FALSE;
                        cur_vals[fe->iter_elem_var] = i_next;
                    }
                    else if (fe->fn->kind == JIT_LOOP_PATTERN_B) {
                        I32 one, ix_next;
                        if (cur_vals[fe->ary_ix_var] < 0) return FALSE;
                        one     = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                        ix_next = jit_ir_emit(fe->fn, bb_id,
                                              fe->fn->is_reversed ? JIR_SUB_I64_WRAP : JIR_ADD_I64_WRAP,
                                              JT_I64, cur_vals[fe->ary_ix_var], one);
                        if (one < 0 || ix_next < 0) return FALSE;
                        cur_vals[fe->ary_ix_var] = ix_next;
                    }
                    else if (fe->fn->kind == JIT_LOOP_PATTERN_LIST) {
                        I32 one, ix_next;
                        if (cur_vals[fe->ary_ix_var] < 0) return FALSE;
                        one     = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                        ix_next = jit_ir_emit(fe->fn, bb_id,
                                              fe->fn->is_reversed ? JIR_SUB_I64_WRAP : JIR_ADD_I64_WRAP,
                                              JT_I64, cur_vals[fe->ary_ix_var], one);
                        if (one < 0 || ix_next < 0) return FALSE;
                        cur_vals[fe->ary_ix_var] = ix_next;
                    }
                    fe->backedge_preds[fe->num_backedges++] = bb_id;
                    tgt = fe->latch_bb;
                }
                else {
                    if (sp != 0) {
                        return FALSE;
                    }
                    fe->in_cop[tgt]    = cur_cop;
                    fe->in_bdepth[tgt] = bdepth;
                }
                if (!jit_ir_emit_jmp(fe->fn, bb_id, tgt)) {
                    return FALSE;
                }
                terminated = TRUE;
                break;
            }
        }

        if (op == fe->leaveloop || op == fe->exit_op) {
            if (sp != 0 || fe->num_exit_preds >= JIT_MAX_PREDS) {
                return FALSE;
            }
            fe->exit_preds[fe->num_exit_preds++] = bb_id;
            if (!jit_ir_emit_jmp(fe->fn, bb_id, fe->exit_bb)) {
                return FALSE;
            }
            terminated = TRUE;
            break;
        }

        switch (t) {
        case OP_NULL:
        case OP_UNSTACK:
            op = op->op_next;
            break;

        case OP_NEXTSTATE:
            cur_cop = (COP *)op;
            op = op->op_next;
            break;

        case OP_ENTER:
            if (bdepth >= 4) return FALSE;
            bdepth++;
            op = op->op_next;
            break;

        case OP_LEAVE:
            if (bdepth == 0) return FALSE;
            bdepth--;
            op = op->op_next;
            break;

        case OP_PUSHMARK: {
            FeInlineCall *ic = fe_find_inline_call_by_pushmark(fe, op);
            FePushSite *ps = ic ? NULL : fe_find_push_site_by_pushmark(fe, op);
            I32 snap_id;
            if ((!ic && !ps) || mark_sp >= JIT_MAX_MARK_DEPTH) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            marks[mark_sp].snap_id  = snap_id;
            marks[mark_sp].stk_base = sp;
            marks[mark_sp].ic       = ic;
            marks[mark_sp].push_op  = ps ? ps->push_op : NULL;
            mark_sp++;
            op = op->op_next;
            break;
        }

        case OP_GV:
        case OP_METHOD_NAMED:
            if (mark_sp <= 0 || !marks[mark_sp - 1].ic
                || marks[mark_sp - 1].ic->dispatch_op != op) {
                return FALSE;
            }
            op = op->op_next;
            break;

        case OP_ENTERSUB: {
            FeMarkFrame mf;
            FeInlineCall *ic;
            I32 cur_call_snap;
            OpStackEntry args[JIT_MAX_INLINE_ARGS];
            OpStackEntry cstk[16];
            int csp = 0;
            U8 a_i;
            U16 ci;
            bool callee_f64;
            if (mark_sp <= 0) return FALSE;
            mf = marks[--mark_sp];
            ic = mf.ic;
            cur_call_snap = mf.snap_id;
            if (!ic || ic->entersub_op != op || cur_call_snap < 0
                || sp != mf.stk_base + ic->argc) {
                return FALSE;
            }
            for (a_i = 0; a_i < ic->argc; a_i++) {
                args[a_i] = stk[sp - ic->argc + a_i];
            }
            sp -= ic->argc;
            if (ic->is_method) {
                I32 g_id;
                if (args[0].type != JT_SV) return FALSE;
                g_id = jit_ir_emit(fe->fn, bb_id, JIR_GUARD_OBJ_STASH, JT_VOID,
                                   args[0].val_id, JIT_VAL_NONE);
                if (g_id < 0) return FALSE;
                fe->fn->insns[g_id].imm_ptr = (void *)ic->expected_stash;
                fe->fn->insns[g_id].snap_id = cur_call_snap;
            }
            callee_f64 = ic->plan.wants_f64;
            for (a_i = 0; a_i < ic->argc; a_i++) {
                if (args[a_i].type == JT_F64) callee_f64 = TRUE;
            }
            {
                SV **saved_curpad = PL_curpad;
                bool callee_ok = TRUE;
                if (CvPADLIST(ic->callee_cv) && PadlistMAX(CvPADLIST(ic->callee_cv)) >= 1) {
                    PL_curpad = PadARRAY(PadlistARRAY(CvPADLIST(ic->callee_cv))[1]);
                }

            for (ci = 0; ci < ic->plan.num_ops && callee_ok; ci++) {
                OP *cop_op = ic->plan.ops[ci];
                OPCODE ct_op = cop_op->op_type;
                if (ct_op == OP_LEAVESUB || ct_op == OP_RETURN) {
                    break;
                }
                switch (ct_op) {
                case OP_CONST: {
                    JitType ctype;
                    I64 iv = 0;
                    double nv = 0.0;
                    I32 cid;
                    if (csp >= 16 || !fe_const_type(aTHX_ cop_op, &ctype, &iv, &nv)) {
                        callee_ok = FALSE;
                        break;
                    }
                    if (ctype == JT_I64)      cid = jit_ir_emit_const_i64(fe->fn, bb_id, iv);
                    else if (ctype == JT_F64) cid = jit_ir_emit_const_f64(fe->fn, bb_id, nv);
                    else {
                        cid = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV, JIT_VAL_NONE, JIT_VAL_NONE);
                        if (cid >= 0) fe->fn->insns[cid].imm_ptr = (void *)cSVOPx_sv(cop_op);
                    }
                    if (cid < 0) {
                        callee_ok = FALSE;
                        break;
                    }
                    cstk[csp].val_id = cid;
                    cstk[csp].type   = ctype;
                    csp++;
                    break;
                }
                case OP_PADSV: {
                    I32 pidx = fe_callee_param_index(&ic->plan, cop_op->op_targ);
                    if (csp >= 16) { callee_ok = FALSE; break; }
                    if (pidx >= 0) {
                        cstk[csp++] = args[pidx];
                    }
                    else {
                        I32 fix = fe_callee_field_index(&ic->plan, cop_op->op_targ);
                        I32 fld;
                        if (fix < 0 || !ic->is_method || args[0].type != JT_SV) {
                            callee_ok = FALSE;
                            break;
                        }
                        fld = jit_ir_emit(fe->fn, bb_id, JIR_OBJ_FIELD, JT_SV,
                                          args[0].val_id, JIT_VAL_NONE);
                        if (fld < 0) { callee_ok = FALSE; break; }
                        fe->fn->insns[fld].imm_ptr = (void *)ic->expected_stash;
                        fe->fn->insns[fld].imm_u32 = (U32)fix;
                        fe->fn->insns[fld].snap_id = cur_call_snap;
                        cstk[csp].val_id = fld;
                        cstk[csp].type   = JT_SV;
                        csp++;
                    }
                    break;
                }
                case OP_MULTIDEREF: {
                    MderefPlan mp;
                    I32 cur_sv = JIT_VAL_NONE;
                    U16 ms;
                    if (csp >= 16 || !fe_decode_multideref(aTHX_ cop_op, &mp)) {
                        callee_ok = FALSE;
                        break;
                    }
                    for (ms = 0; ms < mp.num_steps && callee_ok; ms++) {
                        const MderefStep *st = &mp.steps[ms];
                        bool is_hv = (st->kind == MSTEP_RV_HV);
                        I32 c_val;
                        I32 rv_in;
                        if (st->root_padix != 0) {
                            I32 pidx = fe_callee_param_index(&ic->plan, st->root_padix);
                            if (pidx < 0 || args[pidx].type != JT_SV) { callee_ok = FALSE; break; }
                            rv_in = args[pidx].val_id;
                        }
                        else {
                            rv_in = cur_sv;
                        }
                        c_val = jit_ir_emit(fe->fn, bb_id,
                                            is_hv ? JIR_RV_TO_HV : JIR_RV_TO_AV,
                                            is_hv ? JT_HV : JT_AV,
                                            rv_in, JIT_VAL_NONE);
                        if (c_val < 0) { callee_ok = FALSE; break; }
                        fe->fn->insns[c_val].snap_id = cur_call_snap;
                        if (is_hv) {
                            I32 res = jit_ir_emit(fe->fn, bb_id, JIR_HV_FETCH_CONST, JT_SV,
                                                  c_val, JIT_VAL_NONE);
                            if (res < 0) { callee_ok = FALSE; break; }
                            fe->fn->insns[res].imm_ptr = (void *)st->key_sv;
                            fe->fn->insns[res].imm_u8  = (ms + 1 < mp.num_steps) ? 1 : 0;
                            fe->fn->insns[res].snap_id = cur_call_snap;
                            cur_sv = res;
                        }
                        else {
                            I32 idx_val;
                            I32 res;
                            if (st->is_const_idx) {
                                idx_val = jit_ir_emit_const_i64(fe->fn, bb_id, (I64)st->av_const_idx);
                                if (idx_val < 0) { callee_ok = FALSE; break; }
                            }
                            else {
                                I32 ip = fe_callee_param_index(&ic->plan, st->idx_padix);
                                if (ip < 0) { callee_ok = FALSE; break; }
                                idx_val = args[ip].val_id;
                                if (args[ip].type == JT_SV) {
                                    idx_val = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV, JT_I64,
                                                          idx_val, JIT_VAL_NONE);
                                    if (idx_val < 0) { callee_ok = FALSE; break; }
                                    fe->fn->insns[idx_val].snap_id = cur_call_snap;
                                }
                                else if (args[ip].type != JT_I64) {
                                    callee_ok = FALSE;
                                    break;
                                }
                            }
                            res = jit_ir_emit(fe->fn, bb_id, JIR_AV_FETCH, JT_SV, c_val, idx_val);
                            if (res < 0) { callee_ok = FALSE; break; }
                            fe->fn->insns[res].snap_id = cur_call_snap;
                            fe->fn->insns[res].imm_u8  = (ms + 1 < mp.num_steps) ? 1 : 0;
                            cur_sv = res;
                        }
                    }
                    if (!callee_ok) break;
                    cstk[csp].val_id = cur_sv;
                    cstk[csp].type   = JT_SV;
                    csp++;
                    break;
                }
                case OP_ADD: case OP_SUBTRACT: case OP_MULTIPLY: case OP_DIVIDE:
                case OP_I_ADD: case OP_I_SUBTRACT: case OP_I_MULTIPLY:
                case OP_I_DIVIDE: case OP_I_MODULO: {
                    bool is_int_op = (ct_op == OP_I_ADD || ct_op == OP_I_SUBTRACT
                                      || ct_op == OP_I_MULTIPLY || ct_op == OP_I_DIVIDE
                                      || ct_op == OP_I_MODULO);
                    OpStackEntry lhs, rhs;
                    JitType res_t;
                    JitIrOp ir_op;
                    I32 res_id;
                    if (csp < 2) { callee_ok = FALSE; break; }
                    lhs = cstk[csp - 2];
                    rhs = cstk[csp - 1];
                    if (lhs.type == JT_SV || rhs.type == JT_SV) {
                        bool direct_f64 = (!is_int_op && (ct_op == OP_DIVIDE
                                                          || lhs.type == JT_F64
                                                          || rhs.type == JT_F64));
                        bool spec_f64 = (!is_int_op && !direct_f64 && callee_f64);
                        JitType ut = (direct_f64 || spec_f64) ? JT_F64 : JT_I64;
                        if (lhs.type == JT_SV) {
                            lhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                                     (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                                     ut, lhs.val_id, JIT_VAL_NONE);
                            if (lhs.val_id < 0) { callee_ok = FALSE; break; }
                            fe->fn->insns[lhs.val_id].snap_id = cur_call_snap;
                            if (spec_f64) fe->fn->insns[lhs.val_id].imm_u8 = 1;
                            lhs.type = ut;
                        }
                        if (rhs.type == JT_SV) {
                            rhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                                     (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                                     ut, rhs.val_id, JIT_VAL_NONE);
                            if (rhs.val_id < 0) { callee_ok = FALSE; break; }
                            fe->fn->insns[rhs.val_id].snap_id = cur_call_snap;
                            if (spec_f64) fe->fn->insns[rhs.val_id].imm_u8 = 1;
                            rhs.type = ut;
                        }
                    }
                    if (is_int_op) {
                        if (lhs.type != JT_I64 || rhs.type != JT_I64) { callee_ok = FALSE; break; }
                        res_t = JT_I64;
                        if (ct_op == OP_I_ADD)           ir_op = JIR_ADD_I64_WRAP;
                        else if (ct_op == OP_I_SUBTRACT) ir_op = JIR_SUB_I64_WRAP;
                        else if (ct_op == OP_I_MULTIPLY) ir_op = JIR_MUL_I64_WRAP;
                        else if (ct_op == OP_I_DIVIDE)   ir_op = JIR_DIV_I64_GUARDED;
                        else                             ir_op = JIR_MOD_I64_GUARDED;
                    }
                    else if (ct_op == OP_DIVIDE || lhs.type == JT_F64 || rhs.type == JT_F64) {
                        res_t = JT_F64;
                        lhs.val_id = fe_ensure_f64(fe, bb_id, lhs.val_id, &lhs.type);
                        rhs.val_id = fe_ensure_f64(fe, bb_id, rhs.val_id, &rhs.type);
                        if (ct_op == OP_ADD)           ir_op = JIR_ADD_F64;
                        else if (ct_op == OP_SUBTRACT) ir_op = JIR_SUB_F64;
                        else if (ct_op == OP_MULTIPLY) ir_op = JIR_MUL_F64;
                        else                           ir_op = JIR_DIV_F64_GUARDED;
                    }
                    else {
                        res_t = JT_I64;
                        if (ct_op == OP_ADD)           ir_op = JIR_ADD_I64_OVF;
                        else if (ct_op == OP_SUBTRACT) ir_op = JIR_SUB_I64_OVF;
                        else                           ir_op = JIR_MUL_I64_OVF;
                    }
                    res_id = jit_ir_emit(fe->fn, bb_id, ir_op, res_t, lhs.val_id, rhs.val_id);
                    if (res_id < 0) { callee_ok = FALSE; break; }
                    if (ir_op == JIR_ADD_I64_OVF || ir_op == JIR_SUB_I64_OVF
                        || ir_op == JIR_MUL_I64_OVF || ir_op == JIR_DIV_I64_GUARDED
                        || ir_op == JIR_MOD_I64_GUARDED || ir_op == JIR_DIV_F64_GUARDED) {
                        fe->fn->insns[res_id].snap_id = cur_call_snap;
                    }
                    csp -= 2;
                    cstk[csp].val_id = res_id;
                    cstk[csp].type   = res_t;
                    csp++;
                    break;
                }
                case OP_NEGATE: case OP_I_NEGATE: {
                    OpStackEntry x;
                    JitIrOp ir_op;
                    I32 res_id;
                    if (csp < 1) { callee_ok = FALSE; break; }
                    x = cstk[csp - 1];
                    if (x.type == JT_SV) {
                        bool spec_f64 = (ct_op != OP_I_NEGATE && callee_f64);
                        JitType ut = spec_f64 ? JT_F64 : JT_I64;
                        x.val_id = jit_ir_emit(fe->fn, bb_id,
                                               (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                               ut, x.val_id, JIT_VAL_NONE);
                        if (x.val_id < 0) { callee_ok = FALSE; break; }
                        fe->fn->insns[x.val_id].snap_id = cur_call_snap;
                        if (spec_f64) fe->fn->insns[x.val_id].imm_u8 = 1;
                        x.type = ut;
                    }
                    ir_op = (ct_op == OP_I_NEGATE) ? JIR_NEG_I64_WRAP
                          : (x.type == JT_F64 ? JIR_NEG_F64 : JIR_NEG_I64_OVF);
                    res_id = jit_ir_emit(fe->fn, bb_id, ir_op, x.type, x.val_id, JIT_VAL_NONE);
                    if (res_id < 0) { callee_ok = FALSE; break; }
                    if (ir_op == JIR_NEG_I64_OVF) {
                        fe->fn->insns[res_id].snap_id = cur_call_snap;
                    }
                    cstk[csp - 1].val_id = res_id;
                    cstk[csp - 1].type   = x.type;
                    break;
                }
                case OP_LT: case OP_LE: case OP_GT: case OP_GE: case OP_EQ: case OP_NE:
                case OP_I_LT: case OP_I_LE: case OP_I_GT: case OP_I_GE: case OP_I_EQ: case OP_I_NE: {
                    bool is_ic = (ct_op >= OP_I_LT && ct_op <= OP_I_NE);
                    OpStackEntry lhs, rhs;
                    JitCmpOp cmp;
                    I32 res_id;
                    if (csp < 2) { callee_ok = FALSE; break; }
                    lhs = cstk[csp - 2];
                    rhs = cstk[csp - 1];
                    if (lhs.type == JT_SV || rhs.type == JT_SV) {
                        bool direct_f64 = (!is_ic && (lhs.type == JT_F64 || rhs.type == JT_F64));
                        bool spec_f64 = (!is_ic && !direct_f64 && callee_f64);
                        JitType ut = (direct_f64 || spec_f64) ? JT_F64 : JT_I64;
                        if (lhs.type == JT_SV) {
                            lhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                                     (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                                     ut, lhs.val_id, JIT_VAL_NONE);
                            if (lhs.val_id < 0) { callee_ok = FALSE; break; }
                            fe->fn->insns[lhs.val_id].snap_id = cur_call_snap;
                            if (spec_f64) fe->fn->insns[lhs.val_id].imm_u8 = 1;
                            lhs.type = ut;
                        }
                        if (rhs.type == JT_SV) {
                            rhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                                     (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                                     ut, rhs.val_id, JIT_VAL_NONE);
                            if (rhs.val_id < 0) { callee_ok = FALSE; break; }
                            fe->fn->insns[rhs.val_id].snap_id = cur_call_snap;
                            if (spec_f64) fe->fn->insns[rhs.val_id].imm_u8 = 1;
                            rhs.type = ut;
                        }
                    }
                    switch (ct_op) {
                    case OP_LT: case OP_I_LT: cmp = JCMP_LT; break;
                    case OP_LE: case OP_I_LE: cmp = JCMP_LE; break;
                    case OP_GT: case OP_I_GT: cmp = JCMP_GT; break;
                    case OP_GE: case OP_I_GE: cmp = JCMP_GE; break;
                    case OP_EQ: case OP_I_EQ: cmp = JCMP_EQ; break;
                    default:                  cmp = JCMP_NE; break;
                    }
                    if (lhs.type == JT_F64 || rhs.type == JT_F64) {
                        lhs.val_id = fe_ensure_f64(fe, bb_id, lhs.val_id, &lhs.type);
                        rhs.val_id = fe_ensure_f64(fe, bb_id, rhs.val_id, &rhs.type);
                        res_id = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_F64, cmp, lhs.val_id, rhs.val_id);
                    }
                    else {
                        res_id = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, cmp, lhs.val_id, rhs.val_id);
                    }
                    if (res_id < 0) { callee_ok = FALSE; break; }
                    csp -= 2;
                    cstk[csp].val_id = res_id;
                    cstk[csp].type   = JT_BOOL;
                    csp++;
                    break;
                }
                case OP_NOT: {
                    I32 bval, res_id;
                    if (csp < 1) { callee_ok = FALSE; break; }
                    if (cstk[csp - 1].type == JT_SV) {
                        bval = jit_ir_emit(fe->fn, bb_id, JIR_SV_TRUTHY, JT_BOOL,
                                           cstk[csp - 1].val_id, JIT_VAL_NONE);
                        if (bval < 0) { callee_ok = FALSE; break; }
                        fe->fn->insns[bval].snap_id = cur_call_snap;
                    }
                    else {
                        bval = fe_to_bool(fe, bb_id, cstk[csp - 1].val_id, cstk[csp - 1].type);
                    }
                    res_id = jit_ir_emit(fe->fn, bb_id, JIR_NOT_BOOL, JT_BOOL, bval, JIT_VAL_NONE);
                    if (res_id < 0) { callee_ok = FALSE; break; }
                    cstk[csp - 1].val_id = res_id;
                    cstk[csp - 1].type   = JT_BOOL;
                    break;
                }
                case OP_DEFINED: {
                    I32 res_id;
                    if (csp < 1) { callee_ok = FALSE; break; }
                    if (cstk[csp - 1].type == JT_SV) {
                        res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_DEFINED, JT_BOOL,
                                             cstk[csp - 1].val_id, JIT_VAL_NONE);
                        if (res_id < 0) { callee_ok = FALSE; break; }
                        fe->fn->insns[res_id].snap_id = cur_call_snap;
                    }
                    else {
                        res_id = jit_ir_emit_const_bool(fe->fn, bb_id, TRUE);
                        if (res_id < 0) { callee_ok = FALSE; break; }
                    }
                    cstk[csp - 1].val_id = res_id;
                    cstk[csp - 1].type   = JT_BOOL;
                    break;
                }
                case OP_LENGTH:
                case OP_ORD: {
                    I32 res_id;
                    if (csp < 1 || cstk[csp - 1].type != JT_SV) { callee_ok = FALSE; break; }
                    res_id = jit_ir_emit(fe->fn, bb_id,
                                         (ct_op == OP_LENGTH) ? JIR_SV_LENGTH : JIR_SV_ORD,
                                         JT_I64, cstk[csp - 1].val_id, JIT_VAL_NONE);
                    if (res_id < 0) { callee_ok = FALSE; break; }
                    fe->fn->insns[res_id].snap_id = cur_call_snap;
                    cstk[csp - 1].val_id = res_id;
                    cstk[csp - 1].type   = JT_I64;
                    break;
                }
                case OP_SEQ: case OP_SNE: case OP_SLT:
                case OP_SLE: case OP_SGT: case OP_SGE: {
                    JitCmpOp cmp;
                    I32 res_id;
                    if (csp < 2 || cstk[csp - 2].type != JT_SV || cstk[csp - 1].type != JT_SV) {
                        callee_ok = FALSE;
                        break;
                    }
                    switch (ct_op) {
                    case OP_SEQ: cmp = JCMP_EQ; break;
                    case OP_SNE: cmp = JCMP_NE; break;
                    case OP_SLT: cmp = JCMP_LT; break;
                    case OP_SLE: cmp = JCMP_LE; break;
                    case OP_SGT: cmp = JCMP_GT; break;
                    default:     cmp = JCMP_GE; break;
                    }
                    res_id = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_STR, cmp,
                                             cstk[csp - 2].val_id, cstk[csp - 1].val_id);
                    if (res_id < 0) { callee_ok = FALSE; break; }
                    fe->fn->insns[res_id].snap_id = cur_call_snap;
                    csp -= 2;
                    cstk[csp].val_id = res_id;
                    cstk[csp].type   = JT_BOOL;
                    csp++;
                    break;
                }
                default:
                    callee_ok = FALSE;
                    break;
                }
            }
            PL_curpad = saved_curpad;
            if (!callee_ok) {
                return FALSE;
            }
            }

            if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                if (csp < 1 || sp >= JIT_MAX_STACK_LIVE) return FALSE;
                stk[sp].val_id      = cstk[csp - 1].val_id;
                stk[sp].type        = cstk[csp - 1].type;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
            }
            op = op->op_next;
            break;
        }

        case OP_CONST: {
            JitType ct;
            I64 iv = 0;
            double nv = 0.0;
            I32 cid;
            if (sp >= JIT_MAX_STACK_LIVE || !fe_const_type(aTHX_ op, &ct, &iv, &nv)) {
                return FALSE;
            }
            if (ct == JT_I64)      cid = jit_ir_emit_const_i64(fe->fn, bb_id, iv);
            else if (ct == JT_F64) cid = jit_ir_emit_const_f64(fe->fn, bb_id, nv);
            else {
                cid = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV, JIT_VAL_NONE, JIT_VAL_NONE);
                if (cid >= 0) fe->fn->insns[cid].imm_ptr = (void *)cSVOPx_sv(op);
            }
            if (cid < 0) return FALSE;
            stk[sp].val_id      = cid;
            stk[sp].type        = ct;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_PADSV: {
            I32 v_idx = fe_find_var(fe, op->op_targ);
            if (v_idx < 0 || sp >= JIT_MAX_STACK_LIVE || cur_vals[v_idx] < 0) {
                return FALSE;
            }
            stk[sp].val_id      = cur_vals[v_idx];
            stk[sp].type        = fe->fn->insns[cur_vals[v_idx]].type;
            stk[sp].is_pad_lval = (!(mark_sp > 0 && marks[mark_sp - 1].ic != NULL)
                                   && (op->op_flags & OPf_MOD)) ? TRUE : FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = op->op_targ;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_GVSV: {
            if (sp >= JIT_MAX_STACK_LIVE || fe->iter_elem_var < 0
                || cur_vals[fe->iter_elem_var] < 0) {
                return FALSE;
            }
            stk[sp].val_id      = cur_vals[fe->iter_elem_var];
            stk[sp].type        = fe->fn->insns[cur_vals[fe->iter_elem_var]].type;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_PADSV_STORE: {
            I32 v_idx = fe_find_var(fe, op->op_targ);
            I32 rhs;
            JitType rhs_t;
            if (v_idx < 0 || sp < 1) {
                return FALSE;
            }
            rhs   = stk[sp - 1].val_id;
            rhs_t = stk[sp - 1].type;
            if (fe->fn->vars[v_idx].loop_type == JT_SV) {
                if (rhs_t != JT_SV) return FALSE;
                if (fe->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL) {
                    cur_vals[v_idx] = rhs;
                }
                else {
                    I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                                cur_vals, stk, sp, -1);
                    I32 st_id;
                    if (snap_id < 0 || cur_vals[v_idx] < 0) return FALSE;
                    st_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_STORE_SV, JT_VOID,
                                        cur_vals[v_idx], rhs);
                    if (st_id < 0) return FALSE;
                    fe->fn->insns[st_id].snap_id = snap_id;
                    rhs = cur_vals[v_idx];
                }
                if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                    stk[sp - 1].val_id      = rhs;
                    stk[sp - 1].type        = JT_SV;
                    stk[sp - 1].is_pad_lval = FALSE;
                    stk[sp - 1].is_sv_lval  = FALSE;
                    stk[sp - 1].padix       = 0;
                }
                else {
                    sp--;
                }
                op = op->op_next;
                break;
            }
            if (rhs_t == JT_SV) {
                JitType ut = (fe->fn->vars[v_idx].loop_type == JT_F64) ? JT_F64 : JT_I64;
                I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                            cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                rhs = jit_ir_emit(fe->fn, bb_id,
                                  (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                  ut, rhs, JIT_VAL_NONE);
                if (rhs < 0) return FALSE;
                fe->fn->insns[rhs].snap_id = snap_id;
                rhs_t = ut;
            }
            if (rhs_t != JT_I64 && rhs_t != JT_F64) {
                return FALSE;
            }
            if (fe->fn->vars[v_idx].loop_type == JT_F64 && rhs_t == JT_I64) {
                rhs = fe_ensure_f64(fe, bb_id, rhs, &rhs_t);
            }
            else if (rhs_t == JT_F64 && fe->fn->vars[v_idx].loop_type != JT_F64) {
                fe->fn->vars[v_idx].loop_type = JT_F64;
            }
            cur_vals[v_idx] = rhs;
            if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                stk[sp - 1].val_id      = rhs;
                stk[sp - 1].type        = rhs_t;
                stk[sp - 1].is_pad_lval = FALSE;
                stk[sp - 1].is_sv_lval  = FALSE;
                stk[sp - 1].padix       = 0;
            }
            else {
                sp--;
            }
            op = op->op_next;
            break;
        }

        case OP_SASSIGN: {
            I32 v_idx;
            I32 rhs;
            JitType rhs_t;
            if (sp < 2 || !stk[sp - 1].is_pad_lval) {
                return FALSE;
            }
            v_idx = fe_find_var(fe, stk[sp - 1].padix);
            if (v_idx < 0) return FALSE;
            rhs   = stk[sp - 2].val_id;
            rhs_t = stk[sp - 2].type;
            if (fe->fn->vars[v_idx].loop_type == JT_SV) {
                if (rhs_t != JT_SV) return FALSE;
                if (fe->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL) {
                    cur_vals[v_idx] = rhs;
                }
                else {
                    I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                                cur_vals, stk, sp, -1);
                    I32 st_id;
                    if (snap_id < 0 || cur_vals[v_idx] < 0) return FALSE;
                    st_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_STORE_SV, JT_VOID,
                                        cur_vals[v_idx], rhs);
                    if (st_id < 0) return FALSE;
                    fe->fn->insns[st_id].snap_id = snap_id;
                    rhs = cur_vals[v_idx];
                }
                sp -= 2;
                if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                    stk[sp].val_id      = rhs;
                    stk[sp].type        = JT_SV;
                    stk[sp].is_pad_lval = FALSE;
                    stk[sp].is_sv_lval  = FALSE;
                    stk[sp].padix       = 0;
                    sp++;
                }
                op = op->op_next;
                break;
            }
            if (rhs_t == JT_SV) {
                JitType ut = (fe->fn->vars[v_idx].loop_type == JT_F64) ? JT_F64 : JT_I64;
                I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                            cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                rhs = jit_ir_emit(fe->fn, bb_id,
                                  (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                  ut, rhs, JIT_VAL_NONE);
                if (rhs < 0) return FALSE;
                fe->fn->insns[rhs].snap_id = snap_id;
                rhs_t = ut;
            }
            if (rhs_t != JT_I64 && rhs_t != JT_F64) return FALSE;
            if (fe->fn->vars[v_idx].loop_type == JT_F64 && rhs_t == JT_I64) {
                rhs = fe_ensure_f64(fe, bb_id, rhs, &rhs_t);
            }
            else if (rhs_t == JT_F64 && fe->fn->vars[v_idx].loop_type != JT_F64) {
                fe->fn->vars[v_idx].loop_type = JT_F64;
            }
            cur_vals[v_idx] = rhs;
            sp -= 2;
            if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                stk[sp].val_id      = rhs;
                stk[sp].type        = rhs_t;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
            }
            op = op->op_next;
            break;
        }

        case OP_ADD:
        case OP_SUBTRACT:
        case OP_MULTIPLY:
        case OP_DIVIDE:
        case OP_I_ADD:
        case OP_I_SUBTRACT:
        case OP_I_MULTIPLY:
        case OP_I_DIVIDE:
        case OP_I_MODULO: {
            bool is_int_op = (t == OP_I_ADD || t == OP_I_SUBTRACT || t == OP_I_MULTIPLY
                              || t == OP_I_DIVIDE || t == OP_I_MODULO);
            bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
            bool is_targ_my = (op->op_private & OPpTARGET_MY) ? TRUE : FALSE;
            bool is_sv_lval_stacked = (is_stacked && sp >= 2 && stk[sp - 2].is_sv_lval);
            OpStackEntry lhs, rhs;
            JitType res_t;
            JitIrOp ir_op;
            I32 snap_id = -1, orig_lval_sv = JIT_VAL_NONE;
            I32 res_id;

            if (sp < 2) return FALSE;
            lhs = stk[sp - 2];
            rhs = stk[sp - 1];
            if ((lhs.type != JT_I64 && lhs.type != JT_F64 && lhs.type != JT_SV)
                || (rhs.type != JT_I64 && rhs.type != JT_F64 && rhs.type != JT_SV)) {
                return FALSE;
            }
            if (is_stacked && !lhs.is_pad_lval && !lhs.is_sv_lval) {
                return FALSE;
            }
            if (is_sv_lval_stacked) {
                orig_lval_sv = lhs.val_id;
            }
            if (lhs.type == JT_SV || rhs.type == JT_SV) {
                bool direct_f64 = (!is_int_op && (t == OP_DIVIDE
                                                  || lhs.type == JT_F64
                                                  || rhs.type == JT_F64));
                bool spec_f64 = (!is_int_op && !direct_f64 && fe_op_wants_f64(fe, op));
                JitType ut = (direct_f64 || spec_f64) ? JT_F64 : JT_I64;
                I32 u_snap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                           cur_vals, stk, sp, is_stacked ? (sp - 2) : -1);
                if (u_snap < 0) return FALSE;
                if (lhs.type == JT_SV) {
                    lhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                             (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                             ut, lhs.val_id, JIT_VAL_NONE);
                    if (lhs.val_id < 0) return FALSE;
                    fe->fn->insns[lhs.val_id].snap_id = u_snap;
                    if (spec_f64) fe->fn->insns[lhs.val_id].imm_u8 = 1;
                    lhs.type = ut;
                }
                if (rhs.type == JT_SV) {
                    rhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                             (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                             ut, rhs.val_id, JIT_VAL_NONE);
                    if (rhs.val_id < 0) return FALSE;
                    fe->fn->insns[rhs.val_id].snap_id = u_snap;
                    if (spec_f64) fe->fn->insns[rhs.val_id].imm_u8 = 1;
                    rhs.type = ut;
                }
            }
            if (is_int_op) {
                if (lhs.type != JT_I64 || rhs.type != JT_I64) {
                    return FALSE;
                }
                res_t = JT_I64;
                if (t == OP_I_ADD)      ir_op = JIR_ADD_I64_WRAP;
                else if (t == OP_I_SUBTRACT) ir_op = JIR_SUB_I64_WRAP;
                else if (t == OP_I_MULTIPLY) ir_op = JIR_MUL_I64_WRAP;
                else if (t == OP_I_DIVIDE)   ir_op = JIR_DIV_I64_GUARDED;
                else                         ir_op = JIR_MOD_I64_GUARDED;
            }
            else if (t == OP_DIVIDE || lhs.type == JT_F64 || rhs.type == JT_F64) {
                res_t = JT_F64;
                lhs.val_id = fe_ensure_f64(fe, bb_id, lhs.val_id, &lhs.type);
                rhs.val_id = fe_ensure_f64(fe, bb_id, rhs.val_id, &rhs.type);
                if (t == OP_ADD)           ir_op = JIR_ADD_F64;
                else if (t == OP_SUBTRACT) ir_op = JIR_SUB_F64;
                else if (t == OP_MULTIPLY) ir_op = JIR_MUL_F64;
                else                       ir_op = JIR_DIV_F64_GUARDED;
            }
            else {
                res_t = JT_I64;
                if (t == OP_ADD)           ir_op = JIR_ADD_I64_OVF;
                else if (t == OP_SUBTRACT) ir_op = JIR_SUB_I64_OVF;
                else                       ir_op = JIR_MUL_I64_OVF;
            }

            if (ir_op == JIR_ADD_I64_OVF || ir_op == JIR_SUB_I64_OVF
                || ir_op == JIR_MUL_I64_OVF || ir_op == JIR_DIV_I64_GUARDED
                || ir_op == JIR_MOD_I64_GUARDED || ir_op == JIR_DIV_F64_GUARDED) {
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, is_stacked ? (sp - 2) : -1);
                if (snap_id < 0) return FALSE;
                if (ir_op == JIR_ADD_I64_OVF || ir_op == JIR_SUB_I64_OVF
                    || ir_op == JIR_MUL_I64_OVF) {
                    fe->fn->snaps[snap_id].deopt_reason = JIT_DEOPT_ARITH_OVF;
                }
            }

            res_id = jit_ir_emit(fe->fn, bb_id, ir_op, res_t, lhs.val_id, rhs.val_id);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].snap_id = snap_id;

            sp -= 2;
            if (is_sv_lval_stacked) {
                I32 store_snap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                               cur_vals, stk, sp + 2, -1);
                I32 st_id;
                if (store_snap < 0) return FALSE;
                st_id = jit_ir_emit(fe->fn, bb_id,
                                    (res_t == JT_F64) ? JIR_SV_STORE_NV : JIR_SV_STORE_IV,
                                    JT_VOID, orig_lval_sv, res_id);
                if (st_id < 0) return FALSE;
                fe->fn->insns[st_id].snap_id = store_snap;
            }
            else if (is_stacked) {
                I32 v_idx = fe_find_var(fe, lhs.padix);
                if (v_idx < 0) return FALSE;
                if (res_t == JT_F64 && fe->fn->vars[v_idx].loop_type != JT_F64) {
                    fe->fn->vars[v_idx].loop_type = JT_F64;
                }
                cur_vals[v_idx] = res_id;
            }
            else if (is_targ_my) {
                I32 v_idx = fe_find_var(fe, op->op_targ);
                if (v_idx < 0) return FALSE;
                if (res_t == JT_F64 && fe->fn->vars[v_idx].loop_type != JT_F64) {
                    fe->fn->vars[v_idx].loop_type = JT_F64;
                }
                cur_vals[v_idx] = res_id;
            }

            if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                stk[sp].val_id      = res_id;
                stk[sp].type        = res_t;
                stk[sp].is_pad_lval = (is_stacked && !is_sv_lval_stacked) ? TRUE : FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = (is_stacked && !is_sv_lval_stacked) ? lhs.padix : 0;
                sp++;
            }
            op = op->op_next;
            break;
        }

        case OP_NEGATE:
        case OP_I_NEGATE: {
            OpStackEntry x;
            JitIrOp ir_op;
            I32 snap_id = -1;
            I32 res_id;
            if (sp < 1) return FALSE;
            x = stk[sp - 1];
            if (x.type == JT_SV) {
                JitType ut = (t != OP_I_NEGATE && fe_op_wants_f64(fe, op)) ? JT_F64 : JT_I64;
                I32 u_snap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                           cur_vals, stk, sp, -1);
                if (u_snap < 0) return FALSE;
                x.val_id = jit_ir_emit(fe->fn, bb_id,
                                       (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                       ut, x.val_id, JIT_VAL_NONE);
                if (x.val_id < 0) return FALSE;
                fe->fn->insns[x.val_id].snap_id = u_snap;
                x.type = ut;
            }
            if (t == OP_I_NEGATE) {
                if (x.type != JT_I64) return FALSE;
                ir_op = JIR_NEG_I64_WRAP;
            }
            else if (x.type == JT_I64) {
                ir_op = JIR_NEG_I64_OVF;
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                fe->fn->snaps[snap_id].deopt_reason = JIT_DEOPT_ARITH_OVF;
            }
            else if (x.type == JT_F64) {
                ir_op = JIR_NEG_F64;
            }
            else {
                return FALSE;
            }
            res_id = jit_ir_emit(fe->fn, bb_id, ir_op, x.type, x.val_id, JIT_VAL_NONE);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].snap_id = snap_id;
            stk[sp - 1].val_id      = res_id;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_PREINC:
        case OP_PREDEC:
        case OP_POSTINC:
        case OP_POSTDEC:
        case OP_I_PREINC:
        case OP_I_PREDEC:
        case OP_I_POSTINC:
        case OP_I_POSTDEC: {
            bool is_int = (t == OP_I_PREINC || t == OP_I_PREDEC
                           || t == OP_I_POSTINC || t == OP_I_POSTDEC);
            bool is_inc = (t == OP_PREINC || t == OP_POSTINC
                           || t == OP_I_PREINC || t == OP_I_POSTINC);
            OpStackEntry x;
            I32 v_idx = -1, one, res_id, snap_id = -1, orig_lval_sv = JIT_VAL_NONE;
            JitIrOp ir_op;
            bool is_sv_lv;
            if (sp < 1 || (!stk[sp - 1].is_pad_lval && !stk[sp - 1].is_sv_lval)) return FALSE;
            x = stk[sp - 1];
            is_sv_lv = x.is_sv_lval;
            if (is_sv_lv) {
                orig_lval_sv = x.val_id;
                if (x.type == JT_SV) {
                    JitType ut = (!is_int && fe_op_wants_f64(fe, op)) ? JT_F64 : JT_I64;
                    I32 u_snap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                               cur_vals, stk, sp, -1);
                    if (u_snap < 0) return FALSE;
                    x.val_id = jit_ir_emit(fe->fn, bb_id,
                                           (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                           ut, x.val_id, JIT_VAL_NONE);
                    if (x.val_id < 0) return FALSE;
                    fe->fn->insns[x.val_id].snap_id = u_snap;
                    x.type = ut;
                }
            }
            else {
                v_idx = fe_find_var(fe, x.padix);
                if (v_idx < 0) return FALSE;
            }
            if (is_int) {
                if (x.type != JT_I64) return FALSE;
                one   = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                ir_op = is_inc ? JIR_ADD_I64_WRAP : JIR_SUB_I64_WRAP;
            }
            else if (x.type == JT_I64) {
                one     = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                ir_op   = is_inc ? JIR_ADD_I64_OVF : JIR_SUB_I64_OVF;
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, is_sv_lv ? -1 : (sp - 1));
                if (snap_id < 0) return FALSE;
                fe->fn->snaps[snap_id].deopt_reason = JIT_DEOPT_ARITH_OVF;
            }
            else if (x.type == JT_F64) {
                one   = jit_ir_emit_const_f64(fe->fn, bb_id, 1.0);
                ir_op = is_inc ? JIR_ADD_F64 : JIR_SUB_F64;
            }
            else {
                return FALSE;
            }
            res_id = jit_ir_emit(fe->fn, bb_id, ir_op, x.type, x.val_id, one);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].snap_id = snap_id;
            if (is_sv_lv) {
                I32 store_snap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                               cur_vals, stk, sp, -1);
                I32 st_id;
                if (store_snap < 0) return FALSE;
                st_id = jit_ir_emit(fe->fn, bb_id,
                                    (x.type == JT_F64) ? JIR_SV_STORE_NV : JIR_SV_STORE_IV,
                                    JT_VOID, orig_lval_sv, res_id);
                if (st_id < 0) return FALSE;
                fe->fn->insns[st_id].snap_id = store_snap;
            }
            else {
                cur_vals[v_idx] = res_id;
            }
            sp--;
            op = op->op_next;
            break;
        }

        case OP_LT: case OP_LE: case OP_GT: case OP_GE: case OP_EQ: case OP_NE:
        case OP_I_LT: case OP_I_LE: case OP_I_GT: case OP_I_GE: case OP_I_EQ: case OP_I_NE: {
            OpStackEntry lhs, rhs;
            JitCmpOp cmp;
            JitIrOp ir_op;
            I32 res_id;
            bool is_int_cmp = (t == OP_I_LT || t == OP_I_LE || t == OP_I_GT
                               || t == OP_I_GE || t == OP_I_EQ || t == OP_I_NE);
            if (sp < 2) return FALSE;
            lhs = stk[sp - 2];
            rhs = stk[sp - 1];
            if ((lhs.type != JT_I64 && lhs.type != JT_F64 && lhs.type != JT_SV)
                || (rhs.type != JT_I64 && rhs.type != JT_F64 && rhs.type != JT_SV)) {
                return FALSE;
            }
            if (lhs.type == JT_SV || rhs.type == JT_SV) {
                JitType ut = JT_I64;
                I32 u_snap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                           cur_vals, stk, sp, -1);
                if (u_snap < 0) return FALSE;
                if (!is_int_cmp) {
                    bool small_const = FALSE;
                    if (lhs.val_id >= 0 && fe->fn->insns[lhs.val_id].op == JIR_CONST_I64) {
                        I64 c = fe->fn->insns[lhs.val_id].imm_i64;
                        if (c >= -(1LL << 50) && c <= (1LL << 50)) small_const = TRUE;
                    }
                    if (rhs.val_id >= 0 && fe->fn->insns[rhs.val_id].op == JIR_CONST_I64) {
                        I64 c = fe->fn->insns[rhs.val_id].imm_i64;
                        if (c >= -(1LL << 50) && c <= (1LL << 50)) small_const = TRUE;
                    }
                    if (lhs.type == JT_F64 || rhs.type == JT_F64
                        || fe_op_wants_f64(fe, op) || small_const) {
                        ut = JT_F64;
                    }
                }
                if (lhs.type == JT_SV) {
                    lhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                             (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                             ut, lhs.val_id, JIT_VAL_NONE);
                    if (lhs.val_id < 0) return FALSE;
                    fe->fn->insns[lhs.val_id].snap_id = u_snap;
                    lhs.type = ut;
                }
                if (rhs.type == JT_SV) {
                    rhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                             (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                             ut, rhs.val_id, JIT_VAL_NONE);
                    if (rhs.val_id < 0) return FALSE;
                    fe->fn->insns[rhs.val_id].snap_id = u_snap;
                    rhs.type = ut;
                }
            }
            switch (t) {
            case OP_LT: case OP_I_LT: cmp = JCMP_LT; break;
            case OP_LE: case OP_I_LE: cmp = JCMP_LE; break;
            case OP_GT: case OP_I_GT: cmp = JCMP_GT; break;
            case OP_GE: case OP_I_GE: cmp = JCMP_GE; break;
            case OP_EQ: case OP_I_EQ: cmp = JCMP_EQ; break;
            default:                  cmp = JCMP_NE; break;
            }
            if (lhs.type == JT_F64 || rhs.type == JT_F64) {
                lhs.val_id = fe_ensure_f64(fe, bb_id, lhs.val_id, &lhs.type);
                rhs.val_id = fe_ensure_f64(fe, bb_id, rhs.val_id, &rhs.type);
                ir_op = JIR_CMP_F64;
            }
            else {
                ir_op = JIR_CMP_I64;
            }
            res_id = jit_ir_emit_cmp(fe->fn, bb_id, ir_op, cmp, lhs.val_id, rhs.val_id);
            if (res_id < 0) return FALSE;
            sp -= 2;
            stk[sp].val_id      = res_id;
            stk[sp].type        = JT_BOOL;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_NOT: {
            I32 bval, res_id;
            if (sp < 1) return FALSE;
            if (stk[sp - 1].type == JT_SV) {
                I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                            cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                bval = jit_ir_emit(fe->fn, bb_id, JIR_SV_TRUTHY, JT_BOOL,
                                   stk[sp - 1].val_id, JIT_VAL_NONE);
                if (bval < 0) return FALSE;
                fe->fn->insns[bval].snap_id = snap_id;
            }
            else {
                bval = fe_to_bool(fe, bb_id, stk[sp - 1].val_id, stk[sp - 1].type);
            }
            if (bval < 0) return FALSE;
            res_id = jit_ir_emit(fe->fn, bb_id, JIR_NOT_BOOL, JT_BOOL, bval, JIT_VAL_NONE);
            if (res_id < 0) return FALSE;
            stk[sp - 1].val_id      = res_id;
            stk[sp - 1].type        = JT_BOOL;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_DEFINED: {
            I32 res_id;
            if (sp < 1) return FALSE;
            if (stk[sp - 1].type == JT_SV) {
                I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                            cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_DEFINED, JT_BOOL,
                                     stk[sp - 1].val_id, JIT_VAL_NONE);
                if (res_id < 0) return FALSE;
                fe->fn->insns[res_id].snap_id = snap_id;
            }
            else {
                res_id = jit_ir_emit_const_bool(fe->fn, bb_id, TRUE);
                if (res_id < 0) return FALSE;
            }
            stk[sp - 1].val_id      = res_id;
            stk[sp - 1].type        = JT_BOOL;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_LENGTH:
        case OP_ORD: {
            I32 snap_id, res_id;
            if (sp < 1 || stk[sp - 1].type != JT_SV) return FALSE;
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            res_id = jit_ir_emit(fe->fn, bb_id,
                                 (t == OP_LENGTH) ? JIR_SV_LENGTH : JIR_SV_ORD,
                                 JT_I64, stk[sp - 1].val_id, JIT_VAL_NONE);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].snap_id = snap_id;
            stk[sp - 1].val_id      = res_id;
            stk[sp - 1].type        = JT_I64;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_INDEX: {
            int argc = 0;
            OP *kid;
            I32 snap_id, res_id, off_id = JIT_VAL_NONE;
            for (kid = cLISTOPx(op)->op_first; kid; kid = OpSIBLING(kid)) {
                if (kid->op_type != OP_PUSHMARK && kid->op_type != OP_NULL) argc++;
            }
            if ((argc != 2 && argc != 3) || sp < argc) return FALSE;
            if (stk[sp - argc].type != JT_SV || stk[sp - argc + 1].type != JT_SV) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            if (argc == 3) {
                if (stk[sp - 1].type == JT_SV) {
                    off_id = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV, JT_I64,
                                         stk[sp - 1].val_id, JIT_VAL_NONE);
                    if (off_id < 0) return FALSE;
                    fe->fn->insns[off_id].snap_id = snap_id;
                }
                else if (stk[sp - 1].type == JT_I64) {
                    off_id = stk[sp - 1].val_id;
                }
                else {
                    return FALSE;
                }
            }
            res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_INDEX, JT_I64,
                                 stk[sp - argc].val_id, stk[sp - argc + 1].val_id);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].op3     = off_id;
            fe->fn->insns[res_id].snap_id = snap_id;
            sp -= argc;
            stk[sp].val_id      = res_id;
            stk[sp].type        = JT_I64;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_SEQ: case OP_SNE: case OP_SLT:
        case OP_SLE: case OP_SGT: case OP_SGE: {
            JitCmpOp cmp;
            I32 snap_id, res_id;
            if (sp < 2 || stk[sp - 2].type != JT_SV || stk[sp - 1].type != JT_SV) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            switch (t) {
            case OP_SEQ: cmp = JCMP_EQ; break;
            case OP_SNE: cmp = JCMP_NE; break;
            case OP_SLT: cmp = JCMP_LT; break;
            case OP_SLE: cmp = JCMP_LE; break;
            case OP_SGT: cmp = JCMP_GT; break;
            default:     cmp = JCMP_GE; break;
            }
            res_id = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_STR, cmp,
                                     stk[sp - 2].val_id, stk[sp - 1].val_id);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].snap_id = snap_id;
            sp -= 2;
            stk[sp].val_id      = res_id;
            stk[sp].type        = JT_BOOL;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_CONCAT: {
            I32 v_idx, snap_id, app_id;
            PADOFFSET dst_padix = 0;
            if (sp < 2 || stk[sp - 1].type != JT_SV) return FALSE;
            if (op->op_private & OPpTARGET_MY) {
                dst_padix = op->op_targ;
                if (stk[sp - 2].padix != dst_padix) return FALSE;
            }
            else if (op->op_flags & OPf_STACKED) {
                if (!stk[sp - 2].is_pad_lval) return FALSE;
                dst_padix = stk[sp - 2].padix;
            }
            else {
                return FALSE;
            }
            v_idx = fe_find_var(fe, dst_padix);
            if (v_idx < 0 || fe->fn->vars[v_idx].loop_type != JT_SV
                || (fe->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL)
                || cur_vals[v_idx] < 0) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            app_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_APPEND_SV, JT_VOID,
                                 cur_vals[v_idx], stk[sp - 1].val_id);
            if (app_id < 0) return FALSE;
            fe->fn->insns[app_id].snap_id = snap_id;
            sp -= 2;
            if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                stk[sp].val_id      = cur_vals[v_idx];
                stk[sp].type        = JT_SV;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
            }
            op = op->op_next;
            break;
        }

        case OP_MULTICONCAT: {
            UNOP_AUX_item *aux = cUNOP_AUXx(op)->op_aux;
            U8 nargs = aux ? (U8)aux[PERL_MULTICONCAT_IX_NARGS].ssize : 0;
            I32 v_idx = fe_find_var(fe, op->op_targ);
            I32 snap_id, mc_id;
            U8 a;
            if (v_idx < 0 || fe->fn->vars[v_idx].loop_type != JT_SV
                || (fe->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL)
                || cur_vals[v_idx] < 0 || nargs < 1 || nargs > 2 || sp < nargs) {
                return FALSE;
            }
            for (a = 0; a < nargs; a++) {
                if (stk[sp - nargs + a].type != JT_SV) return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            if (nargs == 1 && (op->op_private & OPpMULTICONCAT_APPEND)
                && aux[PERL_MULTICONCAT_IX_LENGTHS].ssize <= 0
                && aux[PERL_MULTICONCAT_IX_LENGTHS + 1].ssize <= 0) {
                mc_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_APPEND_SV, JT_VOID,
                                    cur_vals[v_idx], stk[sp - 1].val_id);
                if (mc_id < 0) return FALSE;
            }
            else {
                mc_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_MULTICONCAT, JT_VOID,
                                    cur_vals[v_idx], stk[sp - nargs].val_id);
                if (mc_id < 0) return FALSE;
                if (nargs == 2) {
                    fe->fn->insns[mc_id].op3 = stk[sp - 1].val_id;
                }
                fe->fn->insns[mc_id].imm_ptr = (void *)op;
                fe->fn->insns[mc_id].imm_u8  = nargs;
            }
            fe->fn->insns[mc_id].snap_id = snap_id;
            sp -= nargs;
            if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                stk[sp].val_id      = cur_vals[v_idx];
                stk[sp].type        = JT_SV;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
            }
            op = op->op_next;
            break;
        }

        case OP_PADAV: {
            I32 c_v = fe_find_var(fe, op->op_targ);
            if (sp >= JIT_MAX_STACK_LIVE || c_v < 0 || cur_vals[c_v] < 0) {
                return FALSE;
            }
            if (((op->op_flags & OPf_REF) && op->op_next && op->op_next->op_type == OP_AV2ARYLEN)
                || fe_find_push_site_by_padav(fe, op) != NULL) {
                stk[sp].val_id = cur_vals[c_v];
                stk[sp].type   = JT_AV;
            }
            else {
                I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                            cur_vals, stk, sp, -1);
                I32 len_id;
                if (snap_id < 0) return FALSE;
                len_id = jit_ir_emit(fe->fn, bb_id, JIR_AV_LEN, JT_I64,
                                     cur_vals[c_v], JIT_VAL_NONE);
                if (len_id < 0) return FALSE;
                fe->fn->insns[len_id].snap_id = snap_id;
                stk[sp].val_id = len_id;
                stk[sp].type   = JT_I64;
            }
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_RV2AV: {
            I32 snap_id, av_id, len_id;
            if (sp < 1 || stk[sp - 1].type != JT_SV) return FALSE;
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            av_id = jit_ir_emit(fe->fn, bb_id, JIR_RV_TO_AV, JT_AV,
                                stk[sp - 1].val_id, JIT_VAL_NONE);
            if (av_id < 0) return FALSE;
            fe->fn->insns[av_id].snap_id = snap_id;
            len_id = jit_ir_emit(fe->fn, bb_id, JIR_AV_LEN, JT_I64, av_id, JIT_VAL_NONE);
            if (len_id < 0) return FALSE;
            fe->fn->insns[len_id].snap_id = snap_id;
            stk[sp - 1].val_id      = len_id;
            stk[sp - 1].type        = JT_I64;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_AV2ARYLEN: {
            I32 snap_id, fill_id;
            if (sp < 1 || stk[sp - 1].type != JT_AV) return FALSE;
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            fill_id = jit_ir_emit(fe->fn, bb_id, JIR_AV_FILL, JT_I64,
                                  stk[sp - 1].val_id, JIT_VAL_NONE);
            if (fill_id < 0) return FALSE;
            fe->fn->insns[fill_id].snap_id = snap_id;
            stk[sp - 1].val_id      = fill_id;
            stk[sp - 1].type        = JT_I64;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_REF: {
            I32 res_id;
            if (sp < 1) return FALSE;
            if (stk[sp - 1].type == JT_SV) {
                I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                            cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_IS_REF, JT_BOOL,
                                     stk[sp - 1].val_id, JIT_VAL_NONE);
                if (res_id < 0) return FALSE;
                fe->fn->insns[res_id].snap_id = snap_id;
            }
            else {
                res_id = jit_ir_emit_const_bool(fe->fn, bb_id, FALSE);
                if (res_id < 0) return FALSE;
            }
            stk[sp - 1].val_id      = res_id;
            stk[sp - 1].type        = JT_BOOL;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_PADRANGE: {
            I32 v0 = fe_find_var(fe, op->op_targ);
            I32 v1 = fe_find_var(fe, op->op_targ + 1);
            I32 psnap;
            if (sp + 2 > JIT_MAX_STACK_LIVE || v0 < 0 || v1 < 0
                || cur_vals[v0] < 0 || cur_vals[v1] < 0
                || mark_sp >= JIT_MAX_MARK_DEPTH) {
                return FALSE;
            }
            psnap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                  cur_vals, stk, sp, -1);
            if (psnap < 0) return FALSE;
            marks[mark_sp].snap_id  = psnap;
            marks[mark_sp].stk_base = sp;
            marks[mark_sp].ic       = NULL;
            marks[mark_sp].push_op  = op->op_next;
            mark_sp++;
            stk[sp].val_id      = cur_vals[v0];
            stk[sp].type        = JT_AV;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = 0;
            stk[sp + 1].val_id      = cur_vals[v1];
            stk[sp + 1].type        = fe->fn->insns[cur_vals[v1]].type;
            stk[sp + 1].is_pad_lval = FALSE;
            stk[sp + 1].is_sv_lval  = FALSE;
            stk[sp + 1].padix       = 0;
            sp += 2;
            op = op->op_next;
            break;
        }

        case OP_PUSH: {
            FeMarkFrame mf;
            I32 push_id;
            JitType vt;
            JitIrOp pop_ir;
            if (mark_sp <= 0) return FALSE;
            mf = marks[--mark_sp];
            if (mf.push_op != op || mf.snap_id < 0 || sp != mf.stk_base + 2
                || stk[sp - 2].type != JT_AV) {
                return FALSE;
            }
            vt = stk[sp - 1].type;
            if (vt == JT_I64)      pop_ir = JIR_AV_PUSH_IV;
            else if (vt == JT_F64) pop_ir = JIR_AV_PUSH_NV;
            else if (vt == JT_SV)  pop_ir = JIR_AV_PUSH_SV;
            else return FALSE;
            push_id = jit_ir_emit(fe->fn, bb_id, pop_ir, JT_VOID,
                                  stk[sp - 2].val_id, stk[sp - 1].val_id);
            if (push_id < 0) return FALSE;
            fe->fn->insns[push_id].snap_id = mf.snap_id;
            sp -= 2;
            op = op->op_next;
            break;
        }

        case OP_AELEMFAST_LEX: {
            I32 c_v = fe_find_var(fe, op->op_targ);
            I32 snap_id, idx_val, res;
            bool is_mod = (op->op_flags & OPf_MOD) ? TRUE : FALSE;
            if (sp >= JIT_MAX_STACK_LIVE || c_v < 0 || cur_vals[c_v] < 0) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE, cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            idx_val = jit_ir_emit_const_i64(fe->fn, bb_id, (I64)(I8)op->op_private);
            if (idx_val < 0) return FALSE;
            res = jit_ir_emit(fe->fn, bb_id, JIR_AV_FETCH, JT_SV, cur_vals[c_v], idx_val);
            if (res < 0) return FALSE;
            fe->fn->insns[res].snap_id = snap_id;
            fe->fn->insns[res].imm_u8  = is_mod ? 3 : 0;
            stk[sp].val_id      = res;
            stk[sp].type        = JT_SV;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = is_mod;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_AELEMFASTLEX_STORE: {
            I32 c_v = fe_find_var(fe, op->op_targ);
            I32 snap_id, idx_val, rhs, st_id;
            JitType rhs_t;
            if (sp < 1 || c_v < 0 || cur_vals[c_v] < 0) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE, cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            rhs   = stk[sp - 1].val_id;
            rhs_t = stk[sp - 1].type;
            if (rhs_t == JT_SV) {
                JitType ut = fe_op_wants_f64(fe, op) ? JT_F64 : JT_I64;
                rhs = jit_ir_emit(fe->fn, bb_id,
                                  (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                  ut, rhs, JIT_VAL_NONE);
                if (rhs < 0) return FALSE;
                fe->fn->insns[rhs].snap_id = snap_id;
                rhs_t = ut;
            }
            if (rhs_t != JT_I64 && rhs_t != JT_F64) {
                return FALSE;
            }
            idx_val = jit_ir_emit_const_i64(fe->fn, bb_id, (I64)(I8)op->op_private);
            if (idx_val < 0) return FALSE;
            st_id = jit_ir_emit(fe->fn, bb_id,
                                (rhs_t == JT_F64) ? JIR_AV_STORE_NV : JIR_AV_STORE_IV,
                                JT_VOID, cur_vals[c_v], idx_val);
            if (st_id < 0) return FALSE;
            fe->fn->insns[st_id].op3     = rhs;
            fe->fn->insns[st_id].snap_id = snap_id;
            if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                stk[sp - 1].val_id      = rhs;
                stk[sp - 1].type        = rhs_t;
                stk[sp - 1].is_pad_lval = FALSE;
                stk[sp - 1].is_sv_lval  = FALSE;
                stk[sp - 1].padix       = 0;
            }
            else {
                sp--;
            }
            op = op->op_next;
            break;
        }

        case OP_MULTIDEREF: {
            MderefPlan plan;
            I32 snap_id, cur_sv = JIT_VAL_NONE;
            OP *sassign_op = NULL;
            bool is_direct_store = FALSE;
            U16 s, fetch_steps;
            if (sp >= JIT_MAX_STACK_LIVE || !fe_decode_multideref(aTHX_ op, &plan)) {
                return FALSE;
            }
            if (plan.is_mod && !plan.is_defer
                && op->op_next && op->op_next->op_type == OP_SASSIGN
                && !(op->op_next->op_private & OPpASSIGN_BACKWARDS)
                && fe_find_bmap(fe, op->op_next) < 0) {
                if (sp < 1) return FALSE;
                is_direct_store = TRUE;
                sassign_op      = op->op_next;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE, cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            fetch_steps = (is_direct_store || plan.is_exists)
                          ? (U16)(plan.num_steps - 1) : plan.num_steps;
            for (s = 0; s < fetch_steps; s++) {
                const MderefStep *st = &plan.steps[s];
                bool is_hv = (st->kind == MSTEP_RV_HV || st->kind == MSTEP_PAD_HV);
                U8 step_defer = (s + 1 < plan.num_steps || plan.is_defer || plan.is_mod) ? 1 : 0;
                U8 step_flags = step_defer | ((plan.is_mod && s + 1 == plan.num_steps) ? 2 : 0);
                I32 container_val = JIT_VAL_NONE;
                if (st->kind == MSTEP_RV_HV || st->kind == MSTEP_RV_AV) {
                    I32 rv_in;
                    if (st->root_is_defgv) {
                        if (fe->iter_elem_var < 0 || cur_vals[fe->iter_elem_var] < 0) return FALSE;
                        rv_in = cur_vals[fe->iter_elem_var];
                    }
                    else if (st->root_padix != 0) {
                        I32 rv_v = fe_find_var(fe, st->root_padix);
                        if (rv_v < 0 || cur_vals[rv_v] < 0) return FALSE;
                        rv_in = cur_vals[rv_v];
                    }
                    else {
                        rv_in = cur_sv;
                    }
                    container_val = jit_ir_emit(fe->fn, bb_id,
                                                is_hv ? JIR_RV_TO_HV : JIR_RV_TO_AV,
                                                is_hv ? JT_HV : JT_AV,
                                                rv_in, JIT_VAL_NONE);
                    if (container_val < 0) return FALSE;
                    fe->fn->insns[container_val].snap_id = snap_id;
                    fe->fn->insns[container_val].imm_u8  = (step_flags & 2);
                }
                else {
                    I32 c_v = fe_find_var(fe, st->root_padix);
                    if (c_v < 0 || cur_vals[c_v] < 0) return FALSE;
                    container_val = cur_vals[c_v];
                }
                if (is_hv) {
                    I32 res;
                    if (st->is_const_idx) {
                        res = jit_ir_emit(fe->fn, bb_id, JIR_HV_FETCH_CONST, JT_SV,
                                          container_val, JIT_VAL_NONE);
                        if (res < 0) return FALSE;
                        fe->fn->insns[res].imm_ptr = (void *)st->key_sv;
                        fe->fn->insns[res].imm_u8  = step_defer;
                    }
                    else {
                        I32 kv = fe_find_var(fe, st->idx_padix);
                        U32 dk_u32;
                        if (kv < 0 || cur_vals[kv] < 0) return FALSE;
                        if (fe->fn->vars[kv].flags & JIT_VAR_LOOP_ITER) {
                            dk_u32 = JIT_DYN_KEY_RUNTIME;
                        }
                        else {
                            I32 dk_slot = fe_add_dyn_key_var(fe, (U16)kv);
                            if (dk_slot < 0) return FALSE;
                            dk_u32 = (U32)dk_slot;
                        }
                        res = jit_ir_emit(fe->fn, bb_id, JIR_HV_FETCH_DYN, JT_SV,
                                          container_val, cur_vals[kv]);
                        if (res < 0) return FALSE;
                        fe->fn->insns[res].imm_u32 = dk_u32;
                        fe->fn->insns[res].imm_u8  = step_defer;
                    }
                    fe->fn->insns[res].snap_id = snap_id;
                    cur_sv = res;
                }
                else {
                    I32 idx_val = JIT_VAL_NONE;
                    I32 res;
                    if (st->is_const_idx) {
                        idx_val = jit_ir_emit_const_i64(fe->fn, bb_id, (I64)st->av_const_idx);
                        if (idx_val < 0) return FALSE;
                    }
                    else {
                        I32 iv = fe_find_var(fe, st->idx_padix);
                        if (iv < 0 || cur_vals[iv] < 0 || fe->fn->insns[cur_vals[iv]].type != JT_I64) {
                            return FALSE;
                        }
                        idx_val = cur_vals[iv];
                    }
                    res = jit_ir_emit(fe->fn, bb_id, JIR_AV_FETCH, JT_SV, container_val, idx_val);
                    if (res < 0) return FALSE;
                    fe->fn->insns[res].snap_id = snap_id;
                    fe->fn->insns[res].imm_u8  = step_flags;
                    cur_sv = res;
                }
            }
            if (plan.is_exists) {
                const MderefStep *st = &plan.steps[plan.num_steps - 1];
                I32 container_val = JIT_VAL_NONE;
                I32 ex_id;
                if (st->kind == MSTEP_RV_HV) {
                    I32 rv_in;
                    if (st->root_is_defgv) {
                        if (fe->iter_elem_var < 0 || cur_vals[fe->iter_elem_var] < 0) return FALSE;
                        rv_in = cur_vals[fe->iter_elem_var];
                    }
                    else if (st->root_padix != 0) {
                        I32 rv_v = fe_find_var(fe, st->root_padix);
                        if (rv_v < 0 || cur_vals[rv_v] < 0) return FALSE;
                        rv_in = cur_vals[rv_v];
                    }
                    else {
                        rv_in = cur_sv;
                    }
                    container_val = jit_ir_emit(fe->fn, bb_id, JIR_RV_TO_HV, JT_HV,
                                                rv_in, JIT_VAL_NONE);
                    if (container_val < 0) return FALSE;
                    fe->fn->insns[container_val].snap_id = snap_id;
                }
                else {
                    I32 c_v = fe_find_var(fe, st->root_padix);
                    if (c_v < 0 || cur_vals[c_v] < 0) return FALSE;
                    container_val = cur_vals[c_v];
                }
                if (st->is_const_idx) {
                    ex_id = jit_ir_emit(fe->fn, bb_id, JIR_HV_EXISTS_CONST, JT_BOOL,
                                        container_val, JIT_VAL_NONE);
                    if (ex_id < 0) return FALSE;
                    fe->fn->insns[ex_id].imm_ptr = (void *)st->key_sv;
                }
                else {
                    I32 kv = fe_find_var(fe, st->idx_padix);
                    U32 dk_u32;
                    if (kv < 0 || cur_vals[kv] < 0) return FALSE;
                    if (fe->fn->vars[kv].flags & JIT_VAR_LOOP_ITER) {
                        dk_u32 = JIT_DYN_KEY_RUNTIME;
                    }
                    else {
                        I32 dk_slot = fe_add_dyn_key_var(fe, (U16)kv);
                        if (dk_slot < 0) return FALSE;
                        dk_u32 = (U32)dk_slot;
                    }
                    ex_id = jit_ir_emit(fe->fn, bb_id, JIR_HV_EXISTS_DYN, JT_BOOL,
                                        container_val, cur_vals[kv]);
                    if (ex_id < 0) return FALSE;
                    fe->fn->insns[ex_id].imm_u32 = dk_u32;
                }
                fe->fn->insns[ex_id].snap_id = snap_id;
                stk[sp].val_id      = ex_id;
                stk[sp].type        = JT_BOOL;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
                op = op->op_next;
                break;
            }
            if (is_direct_store) {
                const MderefStep *st = &plan.steps[plan.num_steps - 1];
                bool is_hv = (st->kind == MSTEP_RV_HV || st->kind == MSTEP_PAD_HV);
                I32 container_val = JIT_VAL_NONE;
                I32 rhs = stk[sp - 1].val_id;
                JitType rhs_t = stk[sp - 1].type;
                I32 st_id;
                if (st->kind == MSTEP_RV_HV || st->kind == MSTEP_RV_AV) {
                    I32 rv_in;
                    if (st->root_is_defgv) {
                        if (fe->iter_elem_var < 0 || cur_vals[fe->iter_elem_var] < 0) return FALSE;
                        rv_in = cur_vals[fe->iter_elem_var];
                    }
                    else if (st->root_padix != 0) {
                        I32 rv_v = fe_find_var(fe, st->root_padix);
                        if (rv_v < 0 || cur_vals[rv_v] < 0) return FALSE;
                        rv_in = cur_vals[rv_v];
                    }
                    else {
                        rv_in = cur_sv;
                    }
                    container_val = jit_ir_emit(fe->fn, bb_id,
                                                is_hv ? JIR_RV_TO_HV : JIR_RV_TO_AV,
                                                is_hv ? JT_HV : JT_AV,
                                                rv_in, JIT_VAL_NONE);
                    if (container_val < 0) return FALSE;
                    fe->fn->insns[container_val].snap_id = snap_id;
                    fe->fn->insns[container_val].imm_u8  = is_hv ? 0 : 2;
                }
                else {
                    I32 c_v = fe_find_var(fe, st->root_padix);
                    if (c_v < 0 || cur_vals[c_v] < 0) return FALSE;
                    container_val = cur_vals[c_v];
                }
                if (rhs_t == JT_SV) {
                    JitType ut = fe_op_wants_f64(fe, sassign_op) ? JT_F64 : JT_I64;
                    rhs = jit_ir_emit(fe->fn, bb_id,
                                      (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                      ut, rhs, JIT_VAL_NONE);
                    if (rhs < 0) return FALSE;
                    fe->fn->insns[rhs].snap_id = snap_id;
                    rhs_t = ut;
                }
                if (rhs_t != JT_I64 && rhs_t != JT_F64) return FALSE;
                if (is_hv) {
                    if (st->is_const_idx) {
                        st_id = jit_ir_emit(fe->fn, bb_id,
                                            (rhs_t == JT_F64) ? JIR_HV_STORE_CONST_NV : JIR_HV_STORE_CONST_IV,
                                            JT_VOID, container_val, rhs);
                        if (st_id < 0) return FALSE;
                        fe->fn->insns[st_id].imm_ptr = (void *)st->key_sv;
                    }
                    else {
                        I32 kv = fe_find_var(fe, st->idx_padix);
                        I32 dk_slot;
                        if (kv < 0 || cur_vals[kv] < 0) return FALSE;
                        dk_slot = fe_add_dyn_key_var(fe, (U16)kv);
                        if (dk_slot < 0) return FALSE;
                        st_id = jit_ir_emit(fe->fn, bb_id,
                                            (rhs_t == JT_F64) ? JIR_HV_STORE_DYN_NV : JIR_HV_STORE_DYN_IV,
                                            JT_VOID, container_val, cur_vals[kv]);
                        if (st_id < 0) return FALSE;
                        fe->fn->insns[st_id].op3     = rhs;
                        fe->fn->insns[st_id].imm_u32 = (U32)dk_slot;
                    }
                }
                else {
                    I32 idx_val = JIT_VAL_NONE;
                    if (st->is_const_idx) {
                        idx_val = jit_ir_emit_const_i64(fe->fn, bb_id, (I64)st->av_const_idx);
                        if (idx_val < 0) return FALSE;
                    }
                    else {
                        I32 iv = fe_find_var(fe, st->idx_padix);
                        if (iv < 0 || cur_vals[iv] < 0 || fe->fn->insns[cur_vals[iv]].type != JT_I64) {
                            return FALSE;
                        }
                        idx_val = cur_vals[iv];
                    }
                    st_id = jit_ir_emit(fe->fn, bb_id,
                                        (rhs_t == JT_F64) ? JIR_AV_STORE_NV : JIR_AV_STORE_IV,
                                        JT_VOID, container_val, idx_val);
                    if (st_id < 0) return FALSE;
                    fe->fn->insns[st_id].op3 = rhs;
                }
                fe->fn->insns[st_id].snap_id = snap_id;
                if ((sassign_op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                    stk[sp - 1].val_id      = rhs;
                    stk[sp - 1].type        = rhs_t;
                    stk[sp - 1].is_pad_lval = FALSE;
                    stk[sp - 1].is_sv_lval  = FALSE;
                    stk[sp - 1].padix       = 0;
                }
                else {
                    sp--;
                }
                op = sassign_op->op_next;
                break;
            }
            stk[sp].val_id      = cur_sv;
            stk[sp].type        = JT_SV;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = plan.is_mod ? TRUE : FALSE;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_ITER: {
            I32 cond;
            OP *and_op = op->op_next;
            if (!and_op || and_op->op_type != OP_AND) {
                return FALSE;
            }
            if (fe->fn->kind == JIT_LOOP_PATTERN_A) {
                if (fe->iter_elem_var < 0 || cur_vals[fe->iter_elem_var] < 0) return FALSE;
                cond = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, JCMP_LE,
                                       cur_vals[fe->iter_elem_var], fe->hi_val);
            }
            else if (fe->fn->kind == JIT_LOOP_PATTERN_B) {
                if (cur_vals[fe->ary_ix_var] < 0) return FALSE;
                if (fe->fn->is_reversed) {
                    I32 z = jit_ir_emit_const_i64(fe->fn, bb_id, 0);
                    if (z < 0) return FALSE;
                    cond = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, JCMP_GE,
                                           cur_vals[fe->ary_ix_var], z);
                }
                else {
                    cond = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, JCMP_LE,
                                           cur_vals[fe->ary_ix_var], fe->ary_fill_val);
                }
            }
            else if (fe->fn->kind == JIT_LOOP_PATTERN_LIST) {
                if (cur_vals[fe->ary_ix_var] < 0) return FALSE;
                if (fe->fn->is_reversed) {
                    I32 z = jit_ir_emit_const_i64(fe->fn, bb_id, 0);
                    if (z < 0) return FALSE;
                    cond = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, JCMP_GE,
                                           cur_vals[fe->ary_ix_var], z);
                }
                else {
                    cond = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, JCMP_LT,
                                           cur_vals[fe->ary_ix_var], fe->ary_fill_val);
                }
            }
            else {
                return FALSE;
            }
            if (cond < 0) return FALSE;
            {
                I32 b_true  = fe_find_bmap(fe, cLOGOPx(and_op)->op_other);
                I32 b_false = fe_find_bmap(fe, and_op->op_next);
                U16 t_bb, f_bb;
                if (b_true < 0) return FALSE;
                t_bb = fe->bmap[b_true].bb_id;
                f_bb = (b_false >= 0) ? fe->bmap[b_false].bb_id : fe->exit_bb;
                fe->in_cop[t_bb]    = cur_cop;
                fe->in_bdepth[t_bb] = bdepth;
                if (f_bb == fe->exit_bb) {
                    if (fe->num_exit_preds >= JIT_MAX_PREDS) return FALSE;
                    fe->exit_preds[fe->num_exit_preds++] = bb_id;
                }
                if (!jit_ir_emit_br(fe->fn, bb_id, cond, t_bb, f_bb)) return FALSE;
            }
            terminated = TRUE;
            break;
        }

        case OP_AND:
        case OP_OR:
        case OP_COND_EXPR: {
            I32 bval;
            OP *oth = cLOGOPx(op)->op_other;
            OP *nxt = op->op_next;
            I32 b_oth = fe_find_bmap(fe, oth);
            I32 b_nxt = fe_find_bmap(fe, nxt);
            U16 oth_bb, nxt_bb, t_bb, f_bb;
            if (sp != 1 || b_oth < 0) return FALSE;
            if (stk[0].type == JT_SV) {
                I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                            cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                bval = jit_ir_emit(fe->fn, bb_id, JIR_SV_TRUTHY, JT_BOOL,
                                   stk[0].val_id, JIT_VAL_NONE);
                if (bval < 0) return FALSE;
                fe->fn->insns[bval].snap_id = snap_id;
            }
            else {
                bval = fe_to_bool(fe, bb_id, stk[0].val_id, stk[0].type);
            }
            if (bval < 0) return FALSE;
            sp = 0;

            oth_bb = fe->bmap[b_oth].bb_id;
            nxt_bb = (b_nxt >= 0) ? fe->bmap[b_nxt].bb_id : fe->exit_bb;

            if (t == OP_AND || t == OP_COND_EXPR) {
                t_bb = oth_bb;
                f_bb = nxt_bb;
            }
            else {
                t_bb = nxt_bb;
                f_bb = oth_bb;
            }

            if (oth_bb != fe->exit_bb) {
                fe->in_cop[oth_bb]    = cur_cop;
                fe->in_bdepth[oth_bb] = bdepth;
            }
            if (nxt_bb != fe->exit_bb) {
                fe->in_cop[nxt_bb]    = cur_cop;
                fe->in_bdepth[nxt_bb] = bdepth;
                if ((t == OP_AND || t == OP_OR) && nxt
                    && (nxt->op_type == OP_AND || nxt->op_type == OP_OR
                        || nxt->op_type == OP_COND_EXPR || nxt->op_type == OP_NOT)) {
                    U8 bval_out = (t == OP_OR) ? 1 : 0;
                    if (fe->has_in_stack_bool[nxt_bb]
                        && fe->in_stack_bool_val[nxt_bb] != bval_out) {
                        return FALSE;
                    }
                    fe->has_in_stack_bool[nxt_bb] = TRUE;
                    fe->in_stack_bool_val[nxt_bb] = bval_out;
                }
            }
            if (t_bb == fe->header_bb || f_bb == fe->header_bb) {
                if (fe->fn->kind != JIT_LOOP_PATTERN_C
                    || (t_bb == fe->header_bb && f_bb == fe->header_bb)
                    || fe->num_backedges >= JIT_MAX_PREDS) {
                    return FALSE;
                }
                fe->backedge_preds[fe->num_backedges++] = bb_id;
                if (t_bb == fe->header_bb) t_bb = fe->latch_bb;
                else                       f_bb = fe->latch_bb;
            }
            if (t_bb == fe->exit_bb || f_bb == fe->exit_bb) {
                if (fe->num_exit_preds >= JIT_MAX_PREDS) return FALSE;
                fe->exit_preds[fe->num_exit_preds++] = bb_id;
            }
            if (!jit_ir_emit_br(fe->fn, bb_id, bval, t_bb, f_bb)) return FALSE;
            terminated = TRUE;
            break;
        }

        case OP_NEXT: {
            I32 b_cont = fe_find_bmap(fe, fe->continue_op);
            U16 tgt;
            if (sp != 0 || b_cont < 0) return FALSE;
            tgt = fe->bmap[b_cont].bb_id;
            if (tgt == fe->header_bb) {
                if (fe->num_backedges >= JIT_MAX_PREDS) return FALSE;
                if (fe->fn->kind == JIT_LOOP_PATTERN_A) {
                    I32 one, i_next;
                    if (fe->iter_elem_var < 0 || cur_vals[fe->iter_elem_var] < 0) return FALSE;
                    one    = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                    i_next = jit_ir_emit(fe->fn, bb_id, JIR_ADD_I64_WRAP, JT_I64,
                                         cur_vals[fe->iter_elem_var], one);
                    if (one < 0 || i_next < 0) return FALSE;
                    cur_vals[fe->iter_elem_var] = i_next;
                }
                else if (fe->fn->kind == JIT_LOOP_PATTERN_B) {
                    I32 one, ix_next;
                    if (cur_vals[fe->ary_ix_var] < 0) return FALSE;
                    one     = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                    ix_next = jit_ir_emit(fe->fn, bb_id,
                                          fe->fn->is_reversed ? JIR_SUB_I64_WRAP : JIR_ADD_I64_WRAP,
                                          JT_I64, cur_vals[fe->ary_ix_var], one);
                    if (one < 0 || ix_next < 0) return FALSE;
                    cur_vals[fe->ary_ix_var] = ix_next;
                }
                else if (fe->fn->kind == JIT_LOOP_PATTERN_LIST) {
                    I32 one, ix_next;
                    if (cur_vals[fe->ary_ix_var] < 0) return FALSE;
                    one     = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                    ix_next = jit_ir_emit(fe->fn, bb_id,
                                          fe->fn->is_reversed ? JIR_SUB_I64_WRAP : JIR_ADD_I64_WRAP,
                                          JT_I64, cur_vals[fe->ary_ix_var], one);
                    if (one < 0 || ix_next < 0) return FALSE;
                    cur_vals[fe->ary_ix_var] = ix_next;
                }
                fe->backedge_preds[fe->num_backedges++] = bb_id;
                tgt = fe->latch_bb;
            }
            else {
                fe->in_cop[tgt]    = cur_cop;
                fe->in_bdepth[tgt] = 0;
            }
            if (!jit_ir_emit_jmp(fe->fn, bb_id, tgt)) return FALSE;
            terminated = TRUE;
            break;
        }

        case OP_LAST: {
            if (sp != 0 || fe->num_exit_preds >= JIT_MAX_PREDS) return FALSE;
            fe->exit_pred_is_last[fe->num_exit_preds] = TRUE;
            fe->exit_preds[fe->num_exit_preds++] = bb_id;
            if (!jit_ir_emit_jmp(fe->fn, bb_id, fe->exit_bb)) return FALSE;
            terminated = TRUE;
            break;
        }

        default:
            return FALSE;
        }
    }

    if (!terminated) {
        return FALSE;
    }

    for (v = 0; v < JIT_MAX_VARS; v++) {
        fe->out_vals[bb_id][v] = cur_vals[v];
    }
    fe->block_done[bb_id] = TRUE;
    return TRUE;
}

static bool
fe_dfs_rpo(FeCtx *fe, U16 bb_id, U8 *vis, U16 *rpo, U16 *rpo_pos)
{
    OP *op;
    I32 idx;
    if (bb_id == fe->exit_bb) {
        return TRUE;
    }
    if (vis[bb_id] == 2) {
        return TRUE;
    }
    if (vis[bb_id] == 1) {
        /* Only header_bb is allowed as a cycle target in M1 */
        return bb_id == fe->header_bb;
    }
    vis[bb_id] = 1;

    idx = -1;
    {
        U16 k;
        for (k = 0; k < fe->num_bmap; k++) {
            if (fe->bmap[k].bb_id == bb_id) {
                idx = (I32)k;
                break;
            }
        }
    }
    if (idx < 0) return FALSE;
    op = fe->bmap[idx].leader_op;

    while (op != NULL) {
        if (op != fe->bmap[idx].leader_op && fe_find_bmap(fe, op) >= 0) {
            I32 b = fe_find_bmap(fe, op);
            if (!fe_dfs_rpo(fe, fe->bmap[b].bb_id, vis, rpo, rpo_pos)) return FALSE;
            break;
        }
        if (op == fe->leaveloop || op == fe->exit_op || op->op_type == OP_LAST) {
            break;
        }
        if (op->op_type == OP_NEXT) {
            I32 b = fe_find_bmap(fe, fe->continue_op);
            if (b < 0 || !fe_dfs_rpo(fe, fe->bmap[b].bb_id, vis, rpo, rpo_pos)) return FALSE;
            break;
        }
        if (op->op_type == OP_ITER) {
            OP *and_op = op->op_next;
            I32 b_t = fe_find_bmap(fe, cLOGOPx(and_op)->op_other);
            if (b_t < 0 || !fe_dfs_rpo(fe, fe->bmap[b_t].bb_id, vis, rpo, rpo_pos)) return FALSE;
            break;
        }
        if (op->op_type == OP_AND || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
            I32 b_o = fe_find_bmap(fe, cLOGOPx(op)->op_other);
            I32 b_n = fe_find_bmap(fe, op->op_next);
            if (b_o >= 0 && !fe_dfs_rpo(fe, fe->bmap[b_o].bb_id, vis, rpo, rpo_pos)) return FALSE;
            if (b_n >= 0 && !fe_dfs_rpo(fe, fe->bmap[b_n].bb_id, vis, rpo, rpo_pos)) return FALSE;
            break;
        }
        op = op->op_next;
    }

    vis[bb_id] = 2;
    rpo[(*rpo_pos)++] = bb_id;
    return TRUE;
}

bool
jit_frontend_build_ir(pTHX_ OP *entry_op, JitFunc *fn, JitRejectInfo *rej)
{
    FeCtx fe;
    U16 i, v;
    I32 pre_bb, hdr_bb, exit_bb;
    U8 vis[JIT_MAX_BLOCKS];
    U16 rpo_rev[JIT_MAX_BLOCKS];
    U16 rpo_cnt = 0;

    if (!fn) {
        return FALSE;
    }
    jit_ir_init(fn);
    memset(&fe, 0, sizeof(fe));
#ifdef MULTIPLICITY
    fe.my_perl = aTHX;
#endif
    fe.fn      = fn;
    fe.rej     = rej;
    for (i = 0; i < JIT_MAX_BLOCKS; i++) {
        for (v = 0; v < JIT_MAX_VARS; v++) {
            fe.in_vals[i][v]  = JIT_VAL_NONE;
            fe.out_vals[i][v] = JIT_VAL_NONE;
        }
    }
    for (v = 0; v < JIT_MAX_VARS; v++) {
        fe.header_phis[v] = JIT_VAL_NONE;
    }

    if (!fe_recognize_loop_shape(&fe, entry_op)) {
        return fe_reject(&fe, "shape", "shape_failed", entry_op);
    }
    if (!fe_discover_ops(aTHX_ &fe)) {
        return fe_reject(&fe, "discover", "discover_failed", entry_op);
    }
    if (!fe_detect_class_fields(aTHX_ &fe)) {
        return fe_reject(&fe, "class_fields", "class_fields_failed", entry_op);
    }
    if (!fe_init_var_types(aTHX_ &fe)) {
        return fe_reject(&fe, "var_types", "var_types_failed", entry_op);
    }
    if (!fe_infer_types(aTHX_ &fe)) {
        return fe_reject(&fe, "infer", "infer_failed", fe.entry_op);
    }

    /* Create preheader_bb, header_bb, and other leader blocks */
    pre_bb = jit_ir_new_block(fn, FALSE);
    if (pre_bb < 0) return fe_reject(&fe, "cfg", "cfg_limit", entry_op);
    fe.preheader_bb = (U16)pre_bb;
    fn->entry_bb    = fe.preheader_bb;

    hdr_bb = fe_add_leader(&fe, fe.cond_start, TRUE);
    if (hdr_bb < 0) return fe_reject(&fe, "cfg", "cfg_limit", entry_op);
    fe.header_bb  = (U16)hdr_bb;
    fn->header_bb = fe.header_bb;

    {
        I32 body_bb = fe_add_leader(&fe, fe.body_start, FALSE);
        if (body_bb < 0) return fe_reject(&fe, "cfg", "cfg_limit", entry_op);
        fe.body_bb = (U16)body_bb;
    }
    if (fe_add_leader(&fe, fe.continue_op, FALSE) < 0) {
        return fe_reject(&fe, "cfg", "cfg_limit", entry_op);
    }

    for (i = 0; i < fe.num_ops; i++) {
        OP *op = fe.ops[i];
        if (op->op_type == OP_AND || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
            OP *oth = cLOGOPx(op)->op_other;
            OP *nxt = op->op_next;
            if (oth && oth != fe.leaveloop && oth != fe.exit_op) {
                if (fe_add_leader(&fe, oth, FALSE) < 0) return FALSE;
            }
            if (nxt && nxt != fe.leaveloop && nxt != fe.exit_op) {
                if (fe_add_leader(&fe, nxt, FALSE) < 0) return FALSE;
            }
        }
    }

    /* Any op reached from >= 2 predecessors (e.g. join after if/elsif/else) is a leader */
    {
        U16 indeg[JIT_FE_MAX_OPS];
        U16 j;
        memset(indeg, 0, sizeof(indeg));
        for (i = 0; i < fe.num_ops; i++) {
            OP *op = fe.ops[i];
            OP *t1 = NULL, *t2 = NULL;
            if (op->op_type == OP_LAST) continue;
            if (op->op_type == OP_NEXT) {
                t1 = fe.continue_op;
            }
            else {
                t1 = op->op_next;
                if (op->op_type == OP_AND || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
                    t2 = cLOGOPx(op)->op_other;
                }
            }
            for (j = 0; j < fe.num_ops; j++) {
                if (fe.ops[j] == t1 || fe.ops[j] == t2) {
                    indeg[j]++;
                }
            }
        }
        for (j = 0; j < fe.num_ops; j++) {
            if (indeg[j] >= 2 && fe.ops[j] != fe.leaveloop && fe.ops[j] != fe.exit_op) {
                if (fe_add_leader(&fe, fe.ops[j], FALSE) < 0) return FALSE;
            }
        }
    }

    exit_bb = jit_ir_new_block(fn, FALSE);
    if (exit_bb < 0) return FALSE;
    fe.exit_bb  = (U16)exit_bb;
    fn->exit_bb = fe.exit_bb;

    /* Emit preheader entry variables + Pattern A bounds / Pattern B array / Pattern L list */
    fe.const_true_val  = jit_ir_emit_const_bool(fn, fe.preheader_bb, TRUE);
    fe.const_false_val = jit_ir_emit_const_bool(fn, fe.preheader_bb, FALSE);
    if (fe.const_true_val < 0 || fe.const_false_val < 0) return FALSE;
    if (fn->kind == JIT_LOOP_PATTERN_B) {
        I32 av = jit_ir_emit(fn, fe.preheader_bb, JIR_ARY_AV, JT_AV, JIT_VAL_NONE, JIT_VAL_NONE);
        I32 ab = jit_ir_emit(fn, fe.preheader_bb, JIR_ARY_BASE, JT_VOID, JIT_VAL_NONE, JIT_VAL_NONE);
        I32 af = jit_ir_emit(fn, fe.preheader_bb, JIR_ARY_FILL, JT_I64, JIT_VAL_NONE, JIT_VAL_NONE);
        if (av < 0 || ab < 0 || af < 0) return FALSE;
        fe.ary_av_val   = av;
        fe.ary_base_val = ab;
        fe.ary_fill_val = af;
    }
    else if (fn->kind == JIT_LOOP_PATTERN_LIST) {
        I32 lb = jit_ir_emit(fn, fe.preheader_bb, JIR_LIST_BASE, JT_VOID, JIT_VAL_NONE, JIT_VAL_NONE);
        I32 lc = jit_ir_emit(fn, fe.preheader_bb, JIR_LIST_COUNT, JT_I64, JIT_VAL_NONE, JIT_VAL_NONE);
        if (lb < 0 || lc < 0) return FALSE;
        fe.ary_base_val = lb;
        fe.ary_fill_val = lc;
    }
    for (v = 0; v < fn->num_vars; v++) {
        JitVarInfo *vi = &fn->vars[v];
        if (vi->flags & JIT_VAR_LOOP_LOCAL) {
            continue;
        }
        if (vi->flags & JIT_VAR_LOOP_ITER) {
            if (fn->kind == JIT_LOOP_PATTERN_A) {
                I32 lo = jit_ir_emit(fn, fe.preheader_bb, JIR_BOUND_LO, JT_I64, JIT_VAL_NONE, JIT_VAL_NONE);
                I32 hi = jit_ir_emit(fn, fe.preheader_bb, JIR_BOUND_HI, JT_I64, JIT_VAL_NONE, JIT_VAL_NONE);
                if (lo < 0 || hi < 0) return FALSE;
                fe.lo_val = lo;
                fe.hi_val = hi;
                fe.out_vals[fe.preheader_bb][v] = lo;
            }
            else if (fn->kind == JIT_LOOP_PATTERN_B && (I32)v == fe.ary_ix_var) {
                I32 z = fn->is_reversed
                        ? fe.ary_fill_val
                        : jit_ir_emit_const_i64(fn, fe.preheader_bb, 0);
                if (z < 0) return FALSE;
                fe.out_vals[fe.preheader_bb][v] = z;
            }
            else if (fn->kind == JIT_LOOP_PATTERN_LIST && (I32)v == fe.ary_ix_var) {
                I32 init_ix;
                if (fn->is_reversed) {
                    I32 one = jit_ir_emit_const_i64(fn, fe.preheader_bb, 1);
                    if (one < 0) return FALSE;
                    init_ix = jit_ir_emit(fn, fe.preheader_bb, JIR_SUB_I64_WRAP, JT_I64,
                                          fe.ary_fill_val, one);
                }
                else {
                    init_ix = jit_ir_emit_const_i64(fn, fe.preheader_bb, 0);
                }
                if (init_ix < 0) return FALSE;
                fe.out_vals[fe.preheader_bb][v] = init_ix;
            }
        }
        else {
            I32 ev = jit_ir_emit(fn, fe.preheader_bb, JIR_ENTRY_VAR, vi->loop_type, JIT_VAL_NONE, JIT_VAL_NONE);
            if (ev < 0) return FALSE;
            fn->insns[ev].imm_i64 = (I64)v;
            fe.out_vals[fe.preheader_bb][v] = ev;
        }
    }

    if (fn->kind == JIT_LOOP_PATTERN_A) {
        I32 emp_bb = jit_ir_new_block(fn, FALSE);
        I32 cond_emp;
        if (emp_bb < 0) return FALSE;
        fe.empty_exit_bb = (U16)emp_bb;
        cond_emp = jit_ir_emit_cmp(fn, fe.preheader_bb, JIR_CMP_I64, JCMP_GT, fe.lo_val, fe.hi_val);
        if (cond_emp < 0) return FALSE;
        if (!jit_ir_emit_br(fn, fe.preheader_bb, cond_emp, fe.empty_exit_bb, fe.header_bb)) return FALSE;
        if (!jit_ir_emit_ret_exit(fn, fe.empty_exit_bb)) return FALSE;
    }
    else if (fn->kind == JIT_LOOP_PATTERN_B) {
        I32 emp_bb = jit_ir_new_block(fn, FALSE);
        I32 zero_c, cond_emp;
        if (emp_bb < 0) return FALSE;
        fe.empty_exit_bb = (U16)emp_bb;
        zero_c   = jit_ir_emit_const_i64(fn, fe.preheader_bb, 0);
        cond_emp = jit_ir_emit_cmp(fn, fe.preheader_bb, JIR_CMP_I64, JCMP_LT, fe.ary_fill_val, zero_c);
        if (zero_c < 0 || cond_emp < 0) return FALSE;
        if (!jit_ir_emit_br(fn, fe.preheader_bb, cond_emp, fe.empty_exit_bb, fe.header_bb)) return FALSE;
        if (!jit_ir_emit_ret_exit(fn, fe.empty_exit_bb)) return FALSE;
    }
    else if (fn->kind == JIT_LOOP_PATTERN_LIST) {
        I32 emp_bb = jit_ir_new_block(fn, FALSE);
        I32 zero_c, cond_emp;
        if (emp_bb < 0) return FALSE;
        fe.empty_exit_bb = (U16)emp_bb;
        zero_c   = jit_ir_emit_const_i64(fn, fe.preheader_bb, 0);
        cond_emp = jit_ir_emit_cmp(fn, fe.preheader_bb, JIR_CMP_I64, JCMP_LE, fe.ary_fill_val, zero_c);
        if (zero_c < 0 || cond_emp < 0) return FALSE;
        if (!jit_ir_emit_br(fn, fe.preheader_bb, cond_emp, fe.empty_exit_bb, fe.header_bb)) return FALSE;
        if (!jit_ir_emit_ret_exit(fn, fe.empty_exit_bb)) return FALSE;
    }
    else {
        if (!jit_ir_emit_jmp(fn, fe.preheader_bb, fe.header_bb)) return FALSE;
    }

    /* Compute RPO order of body blocks */
    memset(vis, 0, sizeof(vis));
    if (!fe_dfs_rpo(&fe, fe.header_bb, vis, rpo_rev, &rpo_cnt)) {
        return FALSE;
    }

    /* Emit header PHIs (num_preds will be 1 + num_backedges; allocate after counting or reserve) */
    for (v = 0; v < fn->num_vars; v++) {
        JitVarInfo *vi = &fn->vars[v];
        if (vi->flags & JIT_VAR_LOOP_LOCAL) {
            continue;
        }
        if ((vi->flags & (JIT_VAR_WRITTEN | JIT_VAR_LOOP_ITER))) {
            /* Exact pred count isn't known until backedges are lowered; reserve 1 + JIT_MAX_PREDS?
             * Better: emit placeholder phi_count=0 and patch after lowering, OR count backedges now! */
            fe.in_vals[fe.header_bb][v] = fe.out_vals[fe.preheader_bb][v];
        }
        else {
            fe.in_vals[fe.header_bb][v] = fe.out_vals[fe.preheader_bb][v];
        }
    }

    /* Pre-count backedges to header_bb from reachable blocks; allocate latch_bb if > 1 */
    {
        U16 b;
        U16 n_back = 0;
        for (b = 0; b < fe.num_bmap; b++) {
            OP *op;
            if (!vis[fe.bmap[b].bb_id]) continue;
            op = fe.bmap[b].leader_op;
            while (op) {
                if (op != fe.bmap[b].leader_op && fe_find_bmap(&fe, op) >= 0) {
                    if (op == fe.cond_start) n_back++;
                    break;
                }
                if (op == fe.leaveloop || op == fe.exit_op || op->op_type == OP_LAST) {
                    break;
                }
                if (op->op_type == OP_NEXT) {
                    if (fe.continue_op == fe.cond_start) n_back++;
                    break;
                }
                if (op->op_type == OP_ITER) {
                    break;
                }
                if (op->op_type == OP_AND || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
                    if (cLOGOPx(op)->op_other == fe.cond_start) n_back++;
                    if (op->op_next == fe.cond_start) n_back++;
                    break;
                }
                op = op->op_next;
            }
        }
        if (n_back > 1) {
            I32 lbb = jit_ir_new_block(fn, FALSE);
            if (lbb < 0) return fe_reject(&fe, "cfg", "cfg_limit", entry_op);
            fe.latch_bb = (U16)lbb;
        }
        else {
            fe.latch_bb = fe.header_bb;
        }
        for (v = 0; v < fn->num_vars; v++) {
            JitVarInfo *vi = &fn->vars[v];
            if (vi->flags & JIT_VAR_LOOP_LOCAL) continue;
            if ((fn->kind == JIT_LOOP_PATTERN_B || fn->kind == JIT_LOOP_PATTERN_LIST)
                && (I32)v == fe.iter_elem_var) continue;
            if (vi->flags & (JIT_VAR_WRITTEN | JIT_VAR_LOOP_ITER)) {
                I32 phi = jit_ir_emit_phi(fn, fe.header_bb, vi->loop_type, 2);
                if (phi < 0) return FALSE;
                jit_ir_phi_set_arg(fn, phi, 0, fe.preheader_bb, fe.out_vals[fe.preheader_bb][v]);
                fe.header_phis[v] = phi;
                fe.in_vals[fe.header_bb][v] = phi;
            }
        }
    }

    /* Lower each reachable block in RPO order */
    {
        I32 idx;
        for (idx = (I32)rpo_cnt - 1; idx >= 0; idx--) {
            U16 bb_id = rpo_rev[idx];
            I32 bmap_i = -1;
            U16 k;
            for (k = 0; k < fe.num_bmap; k++) {
                if (fe.bmap[k].bb_id == bb_id) {
                    bmap_i = (I32)k;
                    break;
                }
            }
            if (bmap_i < 0) return FALSE;

            if (bb_id != fe.header_bb) {
                JitBlock *bb = &fn->blocks[bb_id];
                if (bb->num_preds == 0) {
                    return FALSE;
                }
                if (bb->num_preds == 1) {
                    U16 p = bb->preds[0];
                    for (v = 0; v < fn->num_vars; v++) {
                        fe.in_vals[bb_id][v] = fe.out_vals[p][v];
                    }
                }
                else {
                    for (v = 0; v < fn->num_vars; v++) {
                        I32 first = fe.out_vals[bb->preds[0]][v];
                        bool same = TRUE;
                        U16 p;
                        for (p = 1; p < bb->num_preds; p++) {
                            if (fe.out_vals[bb->preds[p]][v] != first) {
                                same = FALSE;
                                break;
                            }
                        }
                        if (same) {
                            fe.in_vals[bb_id][v] = first;
                        }
                        else {
                            JitType pt = fn->vars[v].loop_type;
                            I32 phi;
                            bool any_undef = FALSE;
                            for (p = 0; p < bb->num_preds; p++) {
                                if (fe.out_vals[bb->preds[p]][v] < 0) {
                                    any_undef = TRUE;
                                    break;
                                }
                            }
                            if (any_undef) {
                                if (fn->vars[v].flags & JIT_VAR_LOOP_LOCAL) {
                                    fe.in_vals[bb_id][v] = JIT_VAL_NONE;
                                    continue;
                                }
                                return FALSE;
                            }
                            if (pt == JT_VOID) return FALSE;
                            phi = jit_ir_emit_phi(fn, bb_id, pt, bb->num_preds);
                            if (phi < 0) return FALSE;
                            for (p = 0; p < bb->num_preds; p++) {
                                jit_ir_phi_set_arg(fn, phi, p, bb->preds[p],
                                                   fe.out_vals[bb->preds[p]][v]);
                            }
                            fe.in_vals[bb_id][v] = phi;
                        }
                    }
                }
                if (fe.has_in_stack_bool[bb_id]) {
                    fe.in_stack_bool[bb_id] = jit_ir_emit_const_bool(
                        fn, bb_id, fe.in_stack_bool_val[bb_id] ? TRUE : FALSE);
                    if (fe.in_stack_bool[bb_id] < 0) return FALSE;
                }
            }

            if (!fe_lower_block(aTHX_ &fe, bb_id, fe.bmap[bmap_i].leader_op)) {
                return fe_reject(&fe, "lower", "lower_failed", fe.bmap[bmap_i].leader_op);
            }
        }
    }

    /* Patch header_bb backedge PHI inputs (via latch_bb when multi-backedge) */
    if (fe.num_backedges == 0) {
        return fe_reject(&fe, "lower", "no_backedge", entry_op);
    }
    if (fe.latch_bb != fe.header_bb) {
        for (v = 0; v < fn->num_vars; v++) {
            if (fe.header_phis[v] >= 0) {
                I32 first = fe.out_vals[fe.backedge_preds[0]][v];
                bool same = TRUE;
                U16 be;
                I32 latch_val;
                for (be = 1; be < fe.num_backedges; be++) {
                    if (fe.out_vals[fe.backedge_preds[be]][v] != first) {
                        same = FALSE;
                        break;
                    }
                }
                if (same) {
                    latch_val = first;
                }
                else {
                    latch_val = jit_ir_emit_phi(fn, fe.latch_bb, fn->vars[v].loop_type,
                                                fe.num_backedges);
                    if (latch_val < 0) return FALSE;
                    for (be = 0; be < fe.num_backedges; be++) {
                        U16 pbb = fe.backedge_preds[be];
                        jit_ir_phi_set_arg(fn, latch_val, be, pbb, fe.out_vals[pbb][v]);
                    }
                }
                jit_ir_phi_set_arg(fn, fe.header_phis[v], 1, fe.latch_bb, latch_val);
            }
        }
        if (!jit_ir_emit_jmp(fn, fe.latch_bb, fe.header_bb)) {
            return fe_reject(&fe, "lower", "latch_jmp_failed", entry_op);
        }
    }
    else {
        if (fe.num_backedges != 1) {
            return fe_reject(&fe, "lower", "backedge_count_mismatch", entry_op);
        }
        for (v = 0; v < fn->num_vars; v++) {
            if (fe.header_phis[v] >= 0) {
                U16 pbb = fe.backedge_preds[0];
                jit_ir_phi_set_arg(fn, fe.header_phis[v], 1, pbb, fe.out_vals[pbb][v]);
            }
        }
    }

    /* Populate exit_bb PHIs and fn->exit_vals */
    if (fe.num_exit_preds == 0) {
        return fe_reject(&fe, "lower", "phi_or_exit_failed", entry_op);
    }
    for (v = 0; v < fn->num_vars; v++) {
        JitVarInfo *vi = &fn->vars[v];
        if ((vi->flags & JIT_VAR_LOOP_LOCAL) || (vi->flags & JIT_VAR_LOOP_ITER)
            || !(vi->flags & JIT_VAR_WRITTEN)) {
            continue;
        }
        if (fe.num_exit_preds == 1) {
            fn->exit_vals[v] = fe.out_vals[fe.exit_preds[0]][v];
        }
        else {
            I32 first = fe.out_vals[fe.exit_preds[0]][v];
            bool same = TRUE;
            U16 e;
            for (e = 1; e < fe.num_exit_preds; e++) {
                if (fe.out_vals[fe.exit_preds[e]][v] != first) {
                    same = FALSE;
                    break;
                }
            }
            if (same) {
                fn->exit_vals[v] = first;
            }
            else {
                I32 phi = jit_ir_emit_phi(fn, fe.exit_bb, vi->loop_type, fe.num_exit_preds);
                if (phi < 0) return FALSE;
                for (e = 0; e < fe.num_exit_preds; e++) {
                    jit_ir_phi_set_arg(fn, phi, e, fe.exit_preds[e],
                                       fe.out_vals[fe.exit_preds[e]][v]);
                }
                fn->exit_vals[v] = phi;
            }
        }
    }
    {
        bool any_last = FALSE;
        bool all_last = TRUE;
        I32 is_last_phi = JIT_VAL_NONE;
        U16 e;
        for (e = 0; e < fe.num_exit_preds; e++) {
            if (fe.exit_pred_is_last[e]) any_last = TRUE;
            else all_last = FALSE;
        }
        if (any_last && !all_last) {
            is_last_phi = jit_ir_emit_phi(fn, fe.exit_bb, JT_BOOL, fe.num_exit_preds);
            if (is_last_phi < 0) return FALSE;
            for (e = 0; e < fe.num_exit_preds; e++) {
                jit_ir_phi_set_arg(fn, is_last_phi, e, fe.exit_preds[e],
                                   fe.exit_pred_is_last[e] ? fe.const_true_val : fe.const_false_val);
            }
        }
        if (!jit_ir_emit_ret_exit(fn, fe.exit_bb)) {
            return fe_reject(&fe, "lower", "phi_or_exit_failed", entry_op);
        }
        if (all_last) {
            fn->insns[fn->blocks[fe.exit_bb].last_ins].imm_u8 = 1;
        }
        else if (is_last_phi >= 0) {
            fn->insns[fn->blocks[fe.exit_bb].last_ins].op1 = is_last_phi;
        }
    }

    jit_ir_gvn(fn);
    if (!jit_ir_verify(fn)) {
        return fe_reject(&fe, "verify", "ir_verify_failed", fe.entry_op);
    }
    return TRUE;
}
