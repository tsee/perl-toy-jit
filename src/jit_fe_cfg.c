#include "jit_frontend_internal.h"

I32
fe_find_or_add_var(FeCtx *fe, PADOFFSET padix, U8 flags)
{
    U16 i;
    for (i = 0; i < fe->fn->num_vars; i++) {
        if (!(fe->fn->vars[i].flags & JIT_VAR_EXTERNAL_SV)
            && fe->fn->vars[i].padix == padix) {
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
    fe->fn->vars[i].ext_sv     = NULL;
    return (I32)i;
}

I32
fe_find_or_add_ext_var(pTHX_ FeCtx *fe, SV *target_sv, U8 flags, bool force_sv)
{
    U16 i;
    if (!target_sv) {
        return -1;
    }
    /* First check if target_sv matches an existing caller pad var or caller pad slot */
    for (i = 0; i < fe->fn->num_vars; i++) {
        JitVarInfo *vi = &fe->fn->vars[i];
        if (vi->flags & JIT_VAR_EXTERNAL_SV) {
            if (vi->ext_sv == target_sv) {
                vi->flags |= flags;
                if (force_sv) {
                    if (vi->entry_type != JT_VOID && vi->entry_type != JT_SV) return -1;
                    vi->entry_type = JT_SV;
                    vi->loop_type  = JT_SV;
                }
                return (I32)i;
            }
        }
        else if (!(vi->flags & (JIT_VAR_LOOP_ITER | JIT_VAR_LOOP_LOCAL))
                 && vi->padix != 0 && PL_curpad[vi->padix] == target_sv) {
            if (vi->ext_sv && vi->ext_sv != target_sv) {
                return -1;
            }
            vi->ext_sv = target_sv;
            vi->flags |= flags;
            if (force_sv) {
                if (vi->entry_type != JT_VOID && vi->entry_type != JT_SV) return -1;
                vi->entry_type = JT_SV;
                vi->loop_type  = JT_SV;
            }
            return (I32)i;
        }
    }
    if (PL_comppad && AvARRAY(PL_comppad) == PL_curpad && !SvPADTMP(target_sv)) {
        SSize_t pmax = AvFILLp(PL_comppad);
        SSize_t p;
        for (p = 1; p <= pmax; p++) {
            if (PL_curpad[p] == target_sv) {
                I32 v = fe_find_or_add_var(fe, (PADOFFSET)p, flags);
                if (v < 0) return -1;
                if (fe->fn->vars[v].ext_sv && fe->fn->vars[v].ext_sv != target_sv) {
                    return -1;
                }
                fe->fn->vars[v].ext_sv = target_sv;
                if (force_sv) {
                    if (fe->fn->vars[v].entry_type != JT_VOID
                        && fe->fn->vars[v].entry_type != JT_SV) {
                        return -1;
                    }
                    fe->fn->vars[v].entry_type = JT_SV;
                    fe->fn->vars[v].loop_type  = JT_SV;
                }
                return v;
            }
        }
    }
    if (fe->fn->num_vars >= JIT_MAX_VARS) {
        return -1;
    }
    i = fe->fn->num_vars++;
    fe->fn->vars[i].padix        = 0;
    fe->fn->vars[i].flags        = (U8)(flags | JIT_VAR_EXTERNAL_SV);
    fe->fn->vars[i].entry_type   = force_sv ? JT_SV : JT_VOID;
    fe->fn->vars[i].loop_type    = force_sv ? JT_SV : JT_VOID;
    fe->fn->vars[i].obj_field_ix = 0;
    fe->fn->vars[i].ext_sv       = target_sv;
    return (I32)i;
}

I32
fe_find_var(const FeCtx *fe, PADOFFSET padix)
{
    U16 i;
    if (padix == 0) {
        return -1;
    }
    for (i = 0; i < fe->fn->num_vars; i++) {
        if (!(fe->fn->vars[i].flags & JIT_VAR_EXTERNAL_SV)
            && fe->fn->vars[i].padix == padix) {
            return (I32)i;
        }
    }
    return -1;
}

I32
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

I32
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

I32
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

bool
fe_op_wants_f64(const FeCtx *fe, const OP *op)
{
    I32 idx = fe_op_index(fe, op);
    return (idx >= 0) ? fe->op_wants_f64[idx] : FALSE;
}

bool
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

bool
fe_is_cold_exit(const FeCtx *fe, const OP *op)
{
    U16 i;
    if (!op) return FALSE;
    for (i = 0; i < fe->num_cold_exits; i++) {
        if (fe->cold_exits[i] == op) {
            return TRUE;
        }
    }
    return FALSE;
}

bool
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
    if (SvIsBOOL(sv)) {
        if (out_type) *out_type = JT_SV;
        return TRUE;
    }
    if ((SvFLAGS(sv) & JIT_SV_READ_IV_MASK) == JIT_SV_READ_IV_EXPECT
        && !(SvFLAGS(sv) & (SVf_NOK | SVf_POK))) {
        if (out_type) *out_type = JT_I64;
        if (out_iv)   *out_iv   = (I64)SvIVX(sv);
        return TRUE;
    }
    if ((SvFLAGS(sv) & JIT_SV_READ_NV_MASK) == JIT_SV_READ_NV_EXPECT
        && !(SvFLAGS(sv) & SVf_POK)) {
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

bool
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

bool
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

bool
fe_decode_multideref(pTHX_ const OP *op, MderefPlan *plan)
{
    UNOP_AUX_item *items;
    UV actions;
    U8 want;
    bool is_delete;

    if (!op || op->op_type != OP_MULTIDEREF) {
        return FALSE;
    }
    want      = (op->op_flags & OPf_WANT);
    is_delete = (op->op_private & OPpMULTIDEREF_DELETE) ? TRUE : FALSE;
    if (is_delete) {
        if (want != OPf_WANT_VOID && want != OPf_WANT_SCALAR) {
            return FALSE;
        }
    }
    else if (want != OPf_WANT_SCALAR) {
        return FALSE;
    }
    if (op->op_private & OPpLVAL_INTRO) {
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
    plan->is_delete = is_delete;
    if ((plan->is_exists || plan->is_delete) && (plan->is_mod || plan->is_defer)) {
        return FALSE;
    }
    if (plan->is_exists && plan->is_delete) {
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
    if (plan->is_exists || plan->is_delete) {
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

bool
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

bool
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

FePushSite *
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

FePushSite *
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

FePushSite *
fe_find_push_site_by_rv2av(FeCtx *fe, const OP *op)
{
    U16 i;
    for (i = 0; i < fe->num_push_sites; i++) {
        if (fe->push_sites[i].rv2av_op == op) {
            return &fe->push_sites[i];
        }
    }
    return NULL;
}

FePushSite *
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

bool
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
        bool is_dref_arg;
        if ((op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO)) || op->op_targ == 0) {
            return FALSE;
        }
        is_dref_arg = (op->op_next != NULL
                       && ((op->op_next->op_type == OP_RV2AV
                            && (fe_find_push_site_by_rv2av(fe, op->op_next) != NULL
                                || ((op->op_next->op_flags & OPf_REF)
                                    && (!(op->op_next->op_flags & OPf_MOD)
                                        || (op->op_next->op_next
                                            && (op->op_next->op_next->op_type == OP_POP
                                                || op->op_next->op_next->op_type == OP_SHIFT))))))
                           || (op->op_next->op_type == OP_RV2HV
                               && (op->op_next->op_flags & OPf_REF)
                               && !(op->op_next->op_flags & OPf_MOD))
                           || op->op_next->op_type == OP_BLESSED
                           || op->op_next->op_type == OP_REFTYPE
                           || op->op_next->op_type == OP_POS));
        if (!is_dref_arg
            && (fe->fn->kind == JIT_LOOP_PATTERN_A || fe->fn->kind == JIT_LOOP_PATTERN_B
                || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
            && !fe->fn->iter_is_defgv
            && op->op_targ == fe->fn->iter_padix && (op->op_flags & OPf_MOD)) {
            return FALSE;
        }
        flags = ((op->op_flags & OPf_MOD) && !is_dref_arg)
                ? (JIT_VAR_READ | JIT_VAR_WRITTEN) : JIT_VAR_READ;
        {
            I32 v = fe_find_or_add_var(fe, op->op_targ, flags);
            if (v < 0) return FALSE;
            if (op->op_next && op->op_next->op_type == OP_POS
                && !(fe->fn->vars[v].flags & (JIT_VAR_LOOP_ITER | JIT_VAR_LOOP_LOCAL))) {
                if (fe->fn->vars[v].entry_type != JT_VOID
                    && fe->fn->vars[v].entry_type != JT_SV) {
                    return FALSE;
                }
                fe->fn->vars[v].entry_type = JT_SV;
                fe->fn->vars[v].loop_type  = JT_SV;
            }
            return TRUE;
        }
    }

    case OP_GVSV:
        if (op->op_flags & OPf_MOD) {
            return FALSE;
        }
        if (fe->fn->iter_is_defgv && fe->iter_elem_var >= 0
            && cGVOPx_gv(op) == PL_defgv) {
            return TRUE;
        }
        return jit_classify_capture_gv(aTHX_ cGVOPx_gv(op), NULL);

    case OP_POS:
        if (!(op->op_flags & OPf_KIDS)) {
            return FALSE;
        }
        if (op->op_flags & OPf_MOD) {
            return op->op_next != NULL
                && op->op_next->op_type == OP_SASSIGN
                && (op->op_next->op_flags & OPf_WANT) == OPf_WANT_VOID;
        }
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR;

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
                    I32 ex = fe_find_var(fe, st->root_padix);
                    U8 rf = ((st->root_padix == fe->fn->iter_padix
                              && (fe->fn->kind == JIT_LOOP_PATTERN_B
                                  || fe->fn->kind == JIT_LOOP_PATTERN_LIST))
                             || (ex >= 0 && (fe->fn->vars[ex].flags & JIT_VAR_LOOP_LOCAL)))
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
                I32 v = fe_find_or_add_var(fe, st->idx_padix, JIT_VAR_READ);
                if (v < 0) return FALSE;
                if (is_hv) {
                    if (fe->fn->vars[v].entry_type != JT_VOID
                        && fe->fn->vars[v].entry_type != JT_SV) {
                        return FALSE;
                    }
                    if (!(fe->fn->vars[v].flags & JIT_VAR_LOOP_LOCAL)) {
                        fe->fn->vars[v].entry_type = JT_SV;
                        fe->fn->vars[v].loop_type  = JT_SV;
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
        if (op->op_targ == 0 || (op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))) {
            return FALSE;
        }
        if ((op->op_flags & OPf_REF) && (op->op_flags & OPf_MOD)
            && op->op_next
            && (op->op_next->op_type == OP_POP || op->op_next->op_type == OP_SHIFT)) {
            /* pop @arr / shift @arr */
        }
        else if (op->op_flags & OPf_MOD) {
            return FALSE;
        }
        else if ((op->op_flags & OPf_REF)
                 && (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
            /* $#arr or $arr[$expr] */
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

    case OP_PADHV: {
        I32 v;
        if (op->op_targ == 0
            || (op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
            || !(op->op_flags & OPf_REF)
            || (op->op_flags & OPf_MOD)
            || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR) {
            return FALSE;
        }
        v = fe_find_or_add_var(fe, op->op_targ, JIT_VAR_READ | JIT_VAR_INVARIANT_SV);
        if (v < 0) return FALSE;
        if (fe->fn->vars[v].entry_type != JT_VOID && fe->fn->vars[v].entry_type != JT_HV) {
            return FALSE;
        }
        fe->fn->vars[v].entry_type = JT_HV;
        fe->fn->vars[v].loop_type  = JT_HV;
        return TRUE;
    }

    case OP_POP:
    case OP_SHIFT: {
        U8 want = (op->op_flags & OPf_WANT);
        OP *first = (op->op_flags & OPf_KIDS) ? cUNOPx(op)->op_first : NULL;
        return (want == OPf_WANT_VOID || want == OPf_WANT_SCALAR)
            && !(op->op_flags & OPf_MOD)
            && first != NULL
            && (first->op_type == OP_PADAV || first->op_type == OP_RV2AV);
    }

    case OP_UC:
    case OP_LC:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && (op->op_flags & OPf_KIDS)
            && !(op->op_flags & OPf_MOD)
            && !(op->op_private & OPpTARGET_MY)
            && op->op_targ != 0;

    case OP_SUBSTR:
    case OP_SUBSTR_LEFT: {
        int argc;
        U8 priv_argc = (U8)(op->op_private & OPpARG4_MASK);
        if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
            || !(op->op_flags & OPf_KIDS)
            || (op->op_flags & OPf_MOD)
            || (op->op_private & (OPpSUBSTR_REPL_FIRST | OPpTARGET_MY))
            || op->op_targ == 0) {
            return FALSE;
        }
        argc = fe_listop_argc(op);
        return (t == OP_SUBSTR_LEFT)
            ? ((argc == 2 && priv_argc == 3) ? TRUE : FALSE)
            : (((argc == 2 && priv_argc == 2) || (argc == 3 && priv_argc == 3))
               ? TRUE : FALSE);
    }

    case OP_RV2AV:
        if (fe_find_push_site_by_rv2av(fe, op) != NULL) {
            return TRUE;
        }
        if (!(op->op_flags & OPf_KIDS)
            || (op->op_private & (OPpLVAL_INTRO | OPpOUR_INTRO | OPpSLICE))) {
            return FALSE;
        }
        if ((op->op_flags & OPf_REF) && (op->op_flags & OPf_MOD)
            && op->op_next
            && (op->op_next->op_type == OP_POP || op->op_next->op_type == OP_SHIFT)) {
            return TRUE;
        }
        if (op->op_flags & OPf_MOD) {
            return FALSE;
        }
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR;

    case OP_RV2HV:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && (op->op_flags & OPf_REF)
            && !(op->op_flags & OPf_MOD)
            && (op->op_flags & OPf_KIDS)
            && !(op->op_private & (OPpLVAL_INTRO | OPpOUR_INTRO | OPpSLICE | OPpMAYBE_LVSUB));

    case OP_AELEM:
    case OP_HELEM:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && (op->op_flags & OPf_KIDS)
            && !(op->op_flags & OPf_MOD)
            && !(op->op_private & (OPpLVAL_DEFER | OPpLVAL_INTRO | OPpDEREF));

    case OP_EXISTS:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && (op->op_flags & OPf_KIDS)
            && !(op->op_flags & (OPf_MOD | OPf_SPECIAL))
            && !(op->op_private & OPpEXISTS_SUB)
            && cUNOPx(op)->op_first
            && cUNOPx(op)->op_first->op_type == OP_NULL
            && cUNOPx(op)->op_first->op_targ == OP_HELEM;

    case OP_AV2ARYLEN:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && !(op->op_flags & OPf_MOD)
            && (op->op_flags & OPf_KIDS);

    case OP_REF:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && (op->op_flags & OPf_KIDS)
            && !(op->op_flags & OPf_MOD)
            && ((op->op_private & OPpTRUEBOOL) || op->op_targ != 0);

    case OP_ISA:
    case OP_BLESSED:
    case OP_REFTYPE:
        return (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
            && (op->op_flags & OPf_KIDS)
            && !(op->op_flags & OPf_MOD);

    case OP_DOR: {
        OP *rhs = cLOGOPx(op)->op_other;
        U8 want = (op->op_flags & OPf_WANT);
        if ((want != OPf_WANT_SCALAR && want != OPf_WANT_LIST)
            || (op->op_flags & OPf_MOD)
            || !rhs || rhs->op_next != op->op_next) {
            return FALSE;
        }
        if (rhs->op_type != OP_CONST && rhs->op_type != OP_PADSV
            && rhs->op_type != OP_GVSV) {
            return FALSE;
        }
        if (rhs->op_flags & OPf_MOD) {
            return FALSE;
        }
        return fe_is_whitelisted_op(aTHX_ fe, rhs);
    }

    case OP_PADRANGE: {
        U8 cnt = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
        if ((op->op_private & OPpLVAL_INTRO) || op->op_targ == 0) {
            return FALSE;
        }
        if (cnt == 2 && op->op_next && op->op_next->op_type == OP_PUSH) {
            I32 v0 = fe_find_or_add_var(fe, op->op_targ, JIT_VAR_READ | JIT_VAR_INVARIANT_SV);
            if (v0 < 0) return FALSE;
            if (fe->fn->vars[v0].entry_type != JT_VOID && fe->fn->vars[v0].entry_type != JT_AV) {
                return FALSE;
            }
            fe->fn->vars[v0].entry_type = JT_AV;
            fe->fn->vars[v0].loop_type  = JT_AV;
            return fe_find_or_add_var(fe, op->op_targ + 1, JIT_VAR_READ) >= 0;
        }
        return FALSE;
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
            && (op->op_flags & OPf_KIDS) && !(op->op_flags & OPf_MOD)
            && !(op->op_private & OPpTARGET_MY);

    case OP_INDEX: {
        int argc;
        if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
            || !(op->op_flags & OPf_KIDS) || (op->op_flags & OPf_MOD)
            || (op->op_private & OPpTARGET_MY)) {
            return FALSE;
        }
        argc = fe_listop_argc(op);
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
        bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
        if ((op->op_private & OPpMULTICONCAT_FAKE)
            || (op->op_flags & OPf_WANT) == OPf_WANT_LIST) {
            return FALSE;
        }
        aux = cUNOP_AUXx(op)->op_aux;
        if (!aux) return FALSE;
        nargs = aux[PERL_MULTICONCAT_IX_NARGS].ssize;
        if (nargs < 0 || nargs > JIT_MC_MAX_ARGS) return FALSE;
        if (op->op_private & OPpTARGET_MY) {
            U8 vflags;
            if (is_stacked || op->op_targ == 0) return FALSE;
            if ((op->op_private & OPpLVAL_INTRO) && (op->op_private & OPpMULTICONCAT_APPEND)) {
                return FALSE;
            }
            if ((fe->fn->kind == JIT_LOOP_PATTERN_A || fe->fn->kind == JIT_LOOP_PATTERN_B
                 || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
                && !fe->fn->iter_is_defgv
                && op->op_targ == fe->fn->iter_padix) {
                return FALSE;
            }
            vflags = (op->op_private & OPpLVAL_INTRO)
                     ? (JIT_VAR_WRITTEN | JIT_VAR_LOOP_LOCAL)
                     : (JIT_VAR_READ | JIT_VAR_WRITTEN);
            return fe_find_or_add_var(fe, op->op_targ, vflags) >= 0;
        }
        if (is_stacked) {
            if (op->op_private & OPpLVAL_INTRO) return FALSE;
            return TRUE;
        }
        /* Expression-result multiconcat writing into its PADTMP */
        if (op->op_targ == 0
            || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
            || (op->op_private & (OPpLVAL_INTRO | OPpMULTICONCAT_APPEND))) {
            return FALSE;
        }
        return TRUE;
    }

    case OP_ANONHASH:
    case OP_ANONLIST:
    case OP_JOIN:
    case OP_SPRINTF: {
        int argc;
        if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
            || (op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)) {
            return FALSE;
        }
        if ((t == OP_JOIN || t == OP_SPRINTF) && (op->op_private & OPpTARGET_MY)) {
            return FALSE;
        }
        argc = fe_listop_argc(op);
        if (argc < 0 || argc > JIT_ANON_MAX_ITEMS) {
            return FALSE;
        }
        if (t == OP_ANONHASH && (argc & 1)) {
            return FALSE;
        }
        if ((t == OP_JOIN || t == OP_SPRINTF) && argc < 1) {
            return FALSE;
        }
        return TRUE;
    }

    case OP_BLESS:
        return (op->op_flags & OPf_WANT) != OPf_WANT_LIST
            && !(op->op_flags & OPf_MOD)
            && (op->op_flags & OPf_KIDS)
            && fe_listop_argc(op) == 2;

    case OP_SASSIGN:
        return !(op->op_private & OPpASSIGN_BACKWARDS);

    case OP_ADD:
    case OP_SUBTRACT:
    case OP_MULTIPLY:
    case OP_DIVIDE:
    case OP_MODULO:
    case OP_I_ADD:
    case OP_I_SUBTRACT:
    case OP_I_MULTIPLY:
    case OP_I_DIVIDE:
    case OP_I_MODULO:
    case OP_BIT_AND:
    case OP_BIT_OR:
    case OP_BIT_XOR:
    case OP_NBIT_AND:
    case OP_NBIT_OR:
    case OP_NBIT_XOR:
    case OP_LEFT_SHIFT:
    case OP_RIGHT_SHIFT:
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

    case OP_COMPLEMENT:
    case OP_NCOMPLEMENT:
        return (op->op_private & OPpUSEINT)
            && !(op->op_private & OPpTARGET_MY)
            && !(op->op_flags & OPf_MOD);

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
    case OP_I_POSTDEC: {
        U8 want = (op->op_flags & OPf_WANT);
        return (want == OPf_WANT_VOID || want == OPf_WANT_SCALAR)
            && !(op->op_flags & OPf_MOD);
    }

    case OP_UNDEF: {
        U8 want = (op->op_flags & OPf_WANT);
        I32 v;
        if (!(op->op_flags & OPf_KIDS) && !(op->op_private & OPpTARGET_MY)
            && !(op->op_flags & OPf_MOD) && want == OPf_WANT_SCALAR) {
            return TRUE;
        }
        if (!(op->op_private & OPpTARGET_MY)
            || (op->op_private & OPpLVAL_INTRO)
            || op->op_targ == 0
            || (want != OPf_WANT_VOID && want != OPf_WANT_SCALAR)) {
            return FALSE;
        }
        if ((fe->fn->kind == JIT_LOOP_PATTERN_A || fe->fn->kind == JIT_LOOP_PATTERN_B
             || fe->fn->kind == JIT_LOOP_PATTERN_LIST)
            && !fe->fn->iter_is_defgv
            && op->op_targ == fe->fn->iter_padix) {
            return FALSE;
        }
        v = fe_find_or_add_var(fe, op->op_targ, JIT_VAR_READ | JIT_VAR_WRITTEN);
        if (v < 0) return FALSE;
        if (fe->fn->vars[v].entry_type != JT_VOID && fe->fn->vars[v].entry_type != JT_SV) {
            return FALSE;
        }
        fe->fn->vars[v].entry_type = JT_SV;
        fe->fn->vars[v].loop_type  = JT_SV;
        return TRUE;
    }

    case OP_REGCOMP: {
        OP *match_op = op->op_next;
        OP *re_op;
        if (!(op->op_flags & OPf_KIDS)
            || (op->op_flags & OPf_MOD)
            || !match_op || match_op->op_type != OP_MATCH
            || cLOGOPx(op)->op_other != match_op) {
            return FALSE;
        }
        re_op = cUNOPx(op)->op_first;
        if (!re_op || OpSIBLING(re_op) != NULL) {
            return FALSE;
        }
        if (re_op->op_type == OP_PADSV && re_op->op_targ != 0) {
            SV *re_sv = PL_curpad[re_op->op_targ];
            if (re_sv && SvOK(re_sv)) {
                REGEXP *rx;
                if (!SvROK(re_sv) || SvGMAGICAL(re_sv)) {
                    return FALSE;
                }
                rx = SvRX(re_sv);
                if (!rx || (SV *)rx != SvRV(re_sv)
                    || (RX_EXTFLAGS(rx) & RXf_EVAL_SEEN)) {
                    return FALSE;
                }
            }
        }
        return TRUE;
    }

    case OP_MATCH: {
        PMOP *pm = cPMOPx(op);
        U8 want = (op->op_flags & OPf_WANT);
        bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
        if ((want != OPf_WANT_SCALAR && want != OPf_WANT_VOID)
            || (op->op_flags & OPf_MOD)
            || (pm->op_pmflags & PMf_ONCE)) {
            return FALSE;
        }
        if (!is_stacked) {
            if (op->op_targ == 0) {
                if (!fe->fn->iter_is_defgv || fe->iter_elem_var < 0) {
                    return FALSE;
                }
            }
            else {
                I32 v = fe_find_or_add_var(fe, op->op_targ, JIT_VAR_READ);
                if (v < 0) {
                    return FALSE;
                }
                if (!(fe->fn->vars[v].flags & (JIT_VAR_LOOP_ITER | JIT_VAR_LOOP_LOCAL))) {
                    if (fe->fn->vars[v].entry_type != JT_VOID
                        && fe->fn->vars[v].entry_type != JT_SV) {
                        return FALSE;
                    }
                    fe->fn->vars[v].entry_type = JT_SV;
                    fe->fn->vars[v].loop_type  = JT_SV;
                }
            }
        }
        if (op->op_flags & OPf_KIDS) {
            OP *rc = NULL;
            OP *kid;
            for (kid = cPMOPx(op)->op_first; kid; kid = OpSIBLING(kid)) {
                if (kid->op_type == OP_REGCOMP) {
                    rc = kid;
                    break;
                }
            }
            if (rc) {
                return fe_is_whitelisted_op(aTHX_ fe, rc);
            }
            if (!is_stacked) {
                return FALSE;
            }
        }
        {
            REGEXP *rx = PM_GETRE(pm);
            if (!rx || (RX_EXTFLAGS(rx) & RXf_EVAL_SEEN)) {
                return FALSE;
            }
            return TRUE;
        }
    }

    case OP_TRANS:
    case OP_TRANSR: {
        U8 want = (op->op_flags & OPf_WANT);
        bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
        bool is_r = (op->op_type == OP_TRANSR) ? TRUE : FALSE;
        bool is_mut;
        JitTransSpec spec;
        if (op->op_flags & OPf_MOD) {
            return FALSE;
        }
        if (is_r) {
            if (want != OPf_WANT_SCALAR) {
                return FALSE;
            }
        }
        else if (want != OPf_WANT_VOID && want != OPf_WANT_SCALAR) {
            return FALSE;
        }
        if (!jit_analyze_trans_op(aTHX_ op, &spec)) {
            return FALSE;
        }
        is_mut = (!is_r && (!(spec.flags & JIT_TRANS_IDENTICAL)
                            || !(spec.flags & JIT_TRANS_SIMPLE_LUT))) ? TRUE : FALSE;
        if (!is_stacked) {
            if (op->op_targ == 0) {
                if (!fe->fn->iter_is_defgv
                    || fe->fn->kind == JIT_LOOP_PATTERN_A) {
                    return FALSE;
                }
            }
            else {
                I32 v = fe_find_or_add_var(fe, op->op_targ,
                                           is_mut ? (JIT_VAR_READ | JIT_VAR_WRITTEN) : JIT_VAR_READ);
                if (v < 0) {
                    return FALSE;
                }
                if (fe->fn->vars[v].flags & JIT_VAR_LOOP_ITER) {
                    if (fe->fn->kind == JIT_LOOP_PATTERN_A) {
                        return FALSE;
                    }
                }
                else if (!(fe->fn->vars[v].flags & JIT_VAR_LOOP_LOCAL)) {
                    if (fe->fn->vars[v].entry_type != JT_VOID
                        && fe->fn->vars[v].entry_type != JT_SV) {
                        return FALSE;
                    }
                    fe->fn->vars[v].entry_type = JT_SV;
                    fe->fn->vars[v].loop_type  = JT_SV;
                }
            }
        }
        return TRUE;
    }

    case OP_SUBST: {
        JitSubstSpec spec;
        bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
        bool is_mut;
        if (!jit_analyze_subst_op(aTHX_ op, &spec)) {
            return FALSE;
        }
        is_mut = !(spec.flags & JIT_SUBST_NONDESTRUCT);
        if (!is_stacked) {
            if (op->op_targ == 0) {
                if (!fe->fn->iter_is_defgv
                    || fe->fn->kind == JIT_LOOP_PATTERN_A) {
                    return FALSE;
                }
            }
            else {
                I32 v = fe_find_or_add_var(fe, op->op_targ,
                                           is_mut ? (JIT_VAR_READ | JIT_VAR_WRITTEN) : JIT_VAR_READ);
                if (v < 0) {
                    return FALSE;
                }
                if (fe->fn->vars[v].flags & JIT_VAR_LOOP_ITER) {
                    if (fe->fn->kind == JIT_LOOP_PATTERN_A) {
                        return FALSE;
                    }
                }
                else if (!(fe->fn->vars[v].flags & JIT_VAR_LOOP_LOCAL)) {
                    if (fe->fn->vars[v].entry_type != JT_VOID
                        && fe->fn->vars[v].entry_type != JT_SV) {
                        return FALSE;
                    }
                    fe->fn->vars[v].entry_type = JT_SV;
                    fe->fn->vars[v].loop_type  = JT_SV;
                }
            }
        }
        return TRUE;
    }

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

    case OP_RETURN:
        return (op->op_flags & OPf_WANT) != OPf_WANT_VOID
            && !(op->op_flags & OPf_MOD);

    default:
        return fe_reject(fe, "discover", "unsupported_op", op);
    }
}

int
fe_listop_argc(const OP *op)
{
    int argc = 0;
    OP *kid;
    for (kid = cLISTOPx((OP *)op)->op_first; kid; kid = OpSIBLING(kid)) {
        if (kid->op_type == OP_PUSHMARK) continue;
        if (kid->op_type == OP_NULL && !(kid->op_flags & OPf_KIDS)) continue;
        argc++;
    }
    return argc;
}

static bool
fe_is_pure_leaf_op(const FeCtx *fe, const OP *op)
{
#ifdef MULTIPLICITY
    pTHX = fe ? fe->my_perl : NULL;
#endif
    if (!op) {
        return FALSE;
    }
    if (op->op_type == OP_CONST) {
        /* Call arguments inherit OPf_MOD from OP_ENTERSUB even on immutable constants. */
        return TRUE;
    }
    if (op->op_flags & OPf_MOD) {
        return FALSE;
    }
    if (op->op_type == OP_PADSV) {
        return !(op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
               && op->op_targ != 0;
    }
    if (op->op_type == OP_GVSV) {
        return fe && fe->fn->iter_is_defgv && fe->iter_elem_var >= 0
               && cGVOPx_gv(op) == PL_defgv;
    }
    return FALSE;
}

bool
fe_is_leaf_select_cond(const FeCtx *fe, const OP *op, OP **out_join)
{
    OP *oth, *nxt;
    if (!op || op->op_type != OP_COND_EXPR) {
        return FALSE;
    }
    oth = cLOGOPx((OP *)op)->op_other;
    nxt = op->op_next;
    if (!oth || !nxt || !oth->op_next || oth->op_next != nxt->op_next) {
        return FALSE;
    }
    if (!fe_is_pure_leaf_op(fe, oth) || !fe_is_pure_leaf_op(fe, nxt)) {
        return FALSE;
    }
    if (out_join) {
        *out_join = oth->op_next;
    }
    return TRUE;
}

OP *
fe_find_mark_consumer(OP *pushmark_op)
{
    OP *scan;
    int depth = 0;
    U16 steps = 0;
    if (!pushmark_op
        || (pushmark_op->op_type != OP_PUSHMARK && pushmark_op->op_type != OP_PADRANGE)) {
        return NULL;
    }
    scan = pushmark_op->op_next;
    while (scan && steps < 96) {
        OPCODE t = scan->op_type;
        if (t == OP_PUSHMARK) {
            depth++;
        }
        else if (t == OP_PADRANGE && !(scan->op_private & OPpLVAL_INTRO)) {
            depth++;
        }
        else if (t == OP_PUSH || t == OP_ENTERSUB || t == OP_RETURN
                 || t == OP_ANONHASH || t == OP_ANONLIST
                 || t == OP_JOIN || t == OP_SPRINTF) {
            if (depth == 0) {
                return scan;
            }
            depth--;
        }
        else if (t == OP_COND_EXPR) {
            OP *oth = cLOGOPx(scan)->op_other;
            OP *nxt = scan->op_next;
            if (oth && nxt && oth->op_next && oth->op_next == nxt->op_next
                && (oth->op_type == OP_CONST || oth->op_type == OP_PADSV || oth->op_type == OP_GVSV)
                && (nxt->op_type == OP_CONST || nxt->op_type == OP_PADSV || nxt->op_type == OP_GVSV)) {
                scan = oth->op_next;
                steps++;
                continue;
            }
            return NULL;
        }
        else if (t == OP_AND || t == OP_OR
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
    if (!k1) {
        return FALSE;
    }
    k2 = OpSIBLING(k1);
    if (!k2 || OpSIBLING(k2) != NULL) {
        return FALSE;
    }
    memset(&ps, 0, sizeof(ps));
    if (k1->op_type == OP_PADAV) {
        if (k1->op_targ == 0 || (k1->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))) {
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
        ps.padav_op = k1;
    }
    else if (k1->op_type == OP_RV2AV && (k1->op_flags & OPf_KIDS)) {
        OP *ref_op = cUNOPx(k1)->op_first;
        if (!ref_op || ref_op->op_type != OP_PADSV || OpSIBLING(ref_op) != NULL
            || ref_op->op_targ == 0
            || (ref_op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))) {
            return FALSE;
        }
        v0 = fe_find_or_add_var(fe, ref_op->op_targ, JIT_VAR_READ);
        if (v0 < 0) {
            return FALSE;
        }
        if (fe->fn->vars[v0].entry_type != JT_VOID && fe->fn->vars[v0].entry_type != JT_SV) {
            return FALSE;
        }
        fe->fn->vars[v0].entry_type = JT_SV;
        fe->fn->vars[v0].loop_type  = JT_SV;
        ps.rv2av_op = k1;
    }
    else {
        return FALSE;
    }
    ps.pushmark_op = pushmark_op;
    ps.push_op     = push_op;
    fe->push_sites[fe->num_push_sites++] = ps;
    return TRUE;
}

static bool
fe_validate_padrange_call_args(FeCtx *fe, OP *op)
{
    U8 cnt = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
    OP *sib;
    U8 k;
    if ((op->op_private & OPpLVAL_INTRO) || (op->op_flags & OPf_MOD)
        || op->op_targ == 0 || cnt < 1 || cnt > JIT_MAX_INLINE_ARGS) {
        return FALSE;
    }
    sib = OpSIBLING(op);
    for (k = 0; k < cnt; k++) {
        if (!sib || sib->op_type != OP_PADSV
            || (sib->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
            || sib->op_targ != op->op_targ + k) {
            return FALSE;
        }
        if (fe_find_or_add_var(fe, op->op_targ + k, JIT_VAR_READ) < 0) {
            return FALSE;
        }
        sib = OpSIBLING(sib);
    }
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
        if (c->op_type == OP_PUSHMARK
            || (c->op_type == OP_PADRANGE && !(c->op_next && c->op_next->op_type == OP_PUSH))) {
            OP *sub_cons = fe_find_mark_consumer(c);
            if (c->op_type == OP_PUSHMARK && sub_cons
                && (sub_cons->op_type == OP_ANONHASH || sub_cons->op_type == OP_ANONLIST
                    || sub_cons->op_type == OP_JOIN || sub_cons->op_type == OP_SPRINTF)
                && fe_is_whitelisted_op(aTHX_ fe, sub_cons)) {
                if (!fe_discover_call_span(aTHX_ fe, c, sub_cons, depth + 1)) {
                    return FALSE;
                }
                c = sub_cons->op_next;
                continue;
            }
            if ((c->op_type == OP_PADRANGE && !fe_validate_padrange_call_args(fe, c))
                || !sub_cons || sub_cons->op_type != OP_ENTERSUB
                || !fe_try_recognize_inline_call(aTHX_ fe, c, sub_cons)) {
                return fe_reject(fe, "discover", "unsupported_op", c);
            }
            if (!fe_discover_call_span(aTHX_ fe, c, sub_cons, depth + 1)) {
                return FALSE;
            }
            c = sub_cons->op_next;
            continue;
        }
        if (c->op_type == OP_COND_EXPR) {
            OP *join = NULL;
            OP *oth, *nxt;
            if (!fe_is_leaf_select_cond(fe, c, &join)) {
                return fe_reject(fe, "discover", "unsupported_op", c);
            }
            oth = cLOGOPx(c)->op_other;
            nxt = c->op_next;
            if (oth->op_type == OP_PADSV && fe_find_or_add_var(fe, oth->op_targ, JIT_VAR_READ) < 0) {
                return fe_reject(fe, "discover", "var_limit", oth);
            }
            if (nxt->op_type == OP_PADSV && fe_find_or_add_var(fe, nxt->op_targ, JIT_VAR_READ) < 0) {
                return fe_reject(fe, "discover", "var_limit", nxt);
            }
            fe->ops[fe->num_ops++] = c;
            c = join;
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
            I32 v;
            if ((c->op_private & (OPpPAD_STATE | OPpLVAL_INTRO)) || c->op_targ == 0) {
                return fe_reject(fe, "discover", "whitelist_failed", c);
            }
            v = fe_find_or_add_var(fe, c->op_targ, JIT_VAR_READ);
            if (v < 0) {
                return fe_reject(fe, "discover", "var_limit", c);
            }
            if (c->op_next && c->op_next->op_type == OP_POS
                && !(fe->fn->vars[v].flags & (JIT_VAR_LOOP_ITER | JIT_VAR_LOOP_LOCAL))) {
                if (fe->fn->vars[v].entry_type != JT_VOID
                    && fe->fn->vars[v].entry_type != JT_SV) {
                    return fe_reject(fe, "discover", "whitelist_failed", c);
                }
                fe->fn->vars[v].entry_type = JT_SV;
                fe->fn->vars[v].loop_type  = JT_SV;
            }
            fe->ops[fe->num_ops++] = c;
            c = c->op_next;
            continue;
        }
        if (c->op_type == OP_RV2AV && entersub_op->op_type == OP_JOIN
            && (c->op_flags & OPf_WANT) == OPf_WANT_LIST) {
            if (!(c->op_flags & OPf_KIDS)
                || (c->op_flags & (OPf_MOD | OPf_REF))
                || (c->op_private & (OPpLVAL_INTRO | OPpOUR_INTRO | OPpSLICE))) {
                return fe_reject(fe, "discover", "whitelist_failed", c);
            }
            fe->ops[fe->num_ops++] = c;
            c = c->op_next;
            continue;
        }
        if (c->op_type == OP_PADAV && entersub_op->op_type == OP_JOIN
            && (c->op_flags & OPf_WANT) == OPf_WANT_LIST) {
            I32 v;
            if (c->op_targ == 0 || (c->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
                || (c->op_flags & (OPf_MOD | OPf_REF))) {
                return fe_reject(fe, "discover", "whitelist_failed", c);
            }
            v = fe_find_or_add_var(fe, c->op_targ, JIT_VAR_READ | JIT_VAR_INVARIANT_SV);
            if (v < 0) {
                return fe_reject(fe, "discover", "var_limit", c);
            }
            if (fe->fn->vars[v].entry_type != JT_VOID
                && fe->fn->vars[v].entry_type != JT_AV) {
                return fe_reject(fe, "discover", "whitelist_failed", c);
            }
            fe->fn->vars[v].entry_type = JT_AV;
            fe->fn->vars[v].loop_type  = JT_AV;
            fe->ops[fe->num_ops++] = c;
            c = c->op_next;
            continue;
        }
        if (c->op_type == OP_ADD || c->op_type == OP_SUBTRACT || c->op_type == OP_MULTIPLY
            || c->op_type == OP_DIVIDE || c->op_type == OP_MODULO
            || c->op_type == OP_I_ADD || c->op_type == OP_I_SUBTRACT
            || c->op_type == OP_I_MULTIPLY || c->op_type == OP_I_DIVIDE || c->op_type == OP_I_MODULO
            || c->op_type == OP_BIT_AND || c->op_type == OP_BIT_OR || c->op_type == OP_BIT_XOR
            || c->op_type == OP_NBIT_AND || c->op_type == OP_NBIT_OR || c->op_type == OP_NBIT_XOR
            || c->op_type == OP_LEFT_SHIFT || c->op_type == OP_RIGHT_SHIFT) {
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
                || (c->op_type == OP_REF
                    && (!(c->op_flags & OPf_KIDS)
                        || (!(c->op_private & OPpTRUEBOOL) && c->op_targ == 0)))) {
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

typedef struct {
    U16           num_ops;
    U16           num_inline_calls;
    U16           num_push_sites;
    U16           num_cold_exits;
    U16           num_vars;
    JitVarInfo    vars[JIT_MAX_VARS];
    U16           num_call_guards;
    U16           num_dyn_keys;
    JitRejectInfo rej;
    bool          has_rej;
} FeDiscoverSnap;

static void
fe_discover_save(const FeCtx *fe, FeDiscoverSnap *snap)
{
    snap->num_ops          = fe->num_ops;
    snap->num_inline_calls = fe->num_inline_calls;
    snap->num_push_sites   = fe->num_push_sites;
    snap->num_cold_exits   = fe->num_cold_exits;
    snap->num_vars         = fe->fn->num_vars;
    memcpy(snap->vars, fe->fn->vars, (size_t)fe->fn->num_vars * sizeof(JitVarInfo));
    snap->num_call_guards  = fe->fn->num_call_guards;
    snap->num_dyn_keys     = fe->fn->num_dyn_keys;
    snap->has_rej          = (fe->rej != NULL) ? TRUE : FALSE;
    if (fe->rej) {
        snap->rej = *fe->rej;
    }
}

static void
fe_discover_restore(FeCtx *fe, const FeDiscoverSnap *snap, bool restore_rej)
{
    fe->num_ops             = snap->num_ops;
    fe->num_inline_calls    = snap->num_inline_calls;
    fe->num_push_sites      = snap->num_push_sites;
    fe->num_cold_exits      = snap->num_cold_exits;
    fe->fn->num_vars        = snap->num_vars;
    memcpy(fe->fn->vars, snap->vars, (size_t)snap->num_vars * sizeof(JitVarInfo));
    fe->fn->num_call_guards = snap->num_call_guards;
    fe->fn->num_dyn_keys    = snap->num_dyn_keys;
    if (restore_rej && snap->has_rej && fe->rej) {
        *fe->rej = snap->rej;
    }
}

static bool
fe_can_be_cold_exit(const FeCtx *fe, const OP *tgt)
{
    if (!tgt || tgt == fe->cond_start || tgt == fe->body_start
        || tgt == fe->continue_op || tgt == fe->leaveloop || tgt == fe->exit_op
        || fe_has_op(fe, tgt)) {
        return FALSE;
    }
    return TRUE;
}

static bool
fe_add_cold_exit(FeCtx *fe, OP *tgt)
{
    if (fe_is_cold_exit(fe, tgt)) {
        return TRUE;
    }
    if (fe->num_cold_exits >= JIT_MAX_COLD_EXITS) {
        return FALSE;
    }
    fe->cold_exits[fe->num_cold_exits++] = tgt;
    return TRUE;
}

static bool
fe_discover_from(pTHX_ FeCtx *fe, OP *op, U16 branch_depth)
{
    while (op && op != fe->leaveloop && op != fe->exit_op) {
        if (fe_has_op(fe, op) || fe_is_cold_exit(fe, op)) {
            return TRUE;
        }
        if (fe->num_ops >= JIT_FE_MAX_OPS) {
            return fe_reject(fe, "discover", "max_ops", op);
        }
        if (op->op_type == OP_PADRANGE
            && !(op->op_next && op->op_next->op_type == OP_PUSH)) {
            OP *cons = fe_find_mark_consumer(op);
            if (cons && cons->op_type == OP_ENTERSUB
                && fe_validate_padrange_call_args(fe, op)
                && fe_try_recognize_inline_call(aTHX_ fe, op, cons)) {
                if (!fe_discover_call_span(aTHX_ fe, op, cons, 0)) {
                    return FALSE;
                }
                op = cons->op_next;
                continue;
            }
        }
        if (op->op_type == OP_PUSHMARK) {
            OP *cons = fe_find_mark_consumer(op);
            if (cons && cons->op_type == OP_ENTERSUB
                && fe_try_recognize_inline_call(aTHX_ fe, op, cons)) {
                if (!fe_discover_call_span(aTHX_ fe, op, cons, 0)) {
                    return FALSE;
                }
                op = cons->op_next;
                continue;
            }
            if (cons && (cons->op_type == OP_ANONHASH || cons->op_type == OP_ANONLIST
                         || cons->op_type == OP_JOIN || cons->op_type == OP_SPRINTF)
                && fe_is_whitelisted_op(aTHX_ fe, cons)) {
                if (!fe_discover_call_span(aTHX_ fe, op, cons, 0)) {
                    return FALSE;
                }
                op = cons->op_next;
                continue;
            }
            if (cons && cons->op_type == OP_PUSH
                && fe_try_recognize_push_av(aTHX_ fe, op, cons)) {
                fe->ops[fe->num_ops++] = op;
                op = op->op_next;
                continue;
            }
            if (cons && cons->op_type == OP_RETURN
                && (cons->op_flags & OPf_WANT) != OPf_WANT_VOID
                && !(cons->op_flags & OPf_MOD)
                && (cons->op_flags & OPf_KIDS)
                && cLISTOPx(cons)->op_first == op) {
                OP *arg = OpSIBLING(op);
                if (arg && OpSIBLING(arg) == NULL) {
                    fe->ops[fe->num_ops++] = op;
                    op = op->op_next;
                    continue;
                }
            }
            return fe_reject(fe, "discover", "unsupported_op", op);
        }
        if (!fe_is_whitelisted_op(aTHX_ fe, op)) {
            return fe_reject(fe, "discover", "whitelist_failed", op);
        }
        fe->ops[fe->num_ops++] = op;

        if (op->op_type == OP_NEXT) {
            op = fe->continue_op;
            continue;
        }
        if (op->op_type == OP_LAST || op->op_type == OP_RETURN) {
            return TRUE;
        }
        if (op->op_type == OP_AND || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
            OP *oth = cLOGOPx(op)->op_other;
            OP *nxt = op->op_next;
            bool is_stmt_branch = ((op->op_flags & OPf_WANT) == OPf_WANT_VOID);
            bool nxt_allow_cold = is_stmt_branch
                                  || ((op->op_type == OP_AND || op->op_type == OP_OR)
                                      && nxt
                                      && ((nxt->op_type == OP_ENTER
                                           && (nxt->op_flags & OPf_WANT) == OPf_WANT_VOID)
                                          || nxt->op_type == OP_NEXTSTATE));
            bool oth_allow_cold = is_stmt_branch;
            if (branch_depth >= 16) {
                return fe_reject(fe, "discover", "branch_depth", op);
            }
            if (!nxt_allow_cold && !oth_allow_cold) {
                if (!fe_discover_from(aTHX_ fe, nxt, (U16)(branch_depth + 1))) {
                    return FALSE;
                }
                if (!fe_discover_from(aTHX_ fe, oth, (U16)(branch_depth + 1))) {
                    return FALSE;
                }
                return TRUE;
            }
            {
                FeDiscoverSnap snap;
                bool ok_nxt, ok_oth;
                bool nxt_cold = FALSE;

                fe_discover_save(fe, &snap);
                ok_nxt = fe_discover_from(aTHX_ fe, nxt, (U16)(branch_depth + 1));
                if (!ok_nxt) {
                    JitRejectInfo saved_fail_rej;
                    bool have_fail_rej = (fe->rej != NULL) ? TRUE : FALSE;
                    if (have_fail_rej) saved_fail_rej = *fe->rej;
                    fe_discover_restore(fe, &snap, TRUE);
                    if (nxt_allow_cold && fe_can_be_cold_exit(fe, nxt)
                        && fe_add_cold_exit(fe, nxt)) {
                        nxt_cold = TRUE;
                    }
                    else {
                        if (have_fail_rej && fe->rej) *fe->rej = saved_fail_rej;
                        return FALSE;
                    }
                }

                fe_discover_save(fe, &snap);
                ok_oth = fe_discover_from(aTHX_ fe, oth, (U16)(branch_depth + 1));
                if (!ok_oth) {
                    JitRejectInfo saved_fail_rej;
                    bool have_fail_rej = (fe->rej != NULL) ? TRUE : FALSE;
                    if (have_fail_rej) saved_fail_rej = *fe->rej;
                    fe_discover_restore(fe, &snap, TRUE);
                    if (oth_allow_cold && !nxt_cold && fe_can_be_cold_exit(fe, oth)
                        && fe_add_cold_exit(fe, oth)) {
                        /* marked oth as cold exit */
                    }
                    else {
                        if (have_fail_rej && fe->rej) *fe->rej = saved_fail_rej;
                        return FALSE;
                    }
                }
                return TRUE;
            }
        }
        op = op->op_next;
    }
    return TRUE;
}

bool
fe_discover_ops(pTHX_ FeCtx *fe)
{
    if (PL_curcop
        && (CopHINTS_get(PL_curcop) & (HINT_BYTES | HINT_LOCALE))) {
        return fe_reject(fe, "discover", "bytes_or_locale_pragma", fe->entry_op);
    }
    if (!fe_discover_from(aTHX_ fe, fe->cond_start, 0)) {
        return FALSE;
    }
    return fe->num_ops > 0;
}

bool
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
        sv = (vi->flags & JIT_VAR_EXTERNAL_SV) ? vi->ext_sv : PL_curpad[vi->padix];
        if (!sv) {
            return FALSE;
        }
        if (vi->entry_type == JT_SV) {
            if (SvGMAGICAL(sv)
                || ((vi->flags & JIT_VAR_WRITTEN)
                    && (SvMAGICAL(sv) || SvREADONLY(sv)
                        || (SvFLAGS(sv) & SVf_PROTECT)
                        || SvTYPE(sv) > SVt_PVMG))) {
                return fe_reject(fe, "var_types", "var_type_unsupported", fe->entry_op);
            }
            vi->loop_type = JT_SV;
        }
        else if ((SvFLAGS(sv) & (JIT_SV_READ_IV_MASK | SVf_NOK | SVf_POK)) == JIT_SV_READ_IV_EXPECT) {
            vi->entry_type = JT_I64;
            vi->loop_type  = JT_I64;
        }
        else if ((SvFLAGS(sv) & (JIT_SV_READ_NV_MASK | SVf_POK)) == JIT_SV_READ_NV_EXPECT) {
            vi->entry_type = JT_F64;
            vi->loop_type  = JT_F64;
        }
        else if (!SvGMAGICAL(sv)
                 && (!(vi->flags & JIT_VAR_WRITTEN)
                     || (!SvMAGICAL(sv) && !SvREADONLY(sv)
                         && !(SvFLAGS(sv) & SVf_PROTECT)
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
    case OP_SASSIGN:
    case OP_PADSV_STORE:
    case OP_AELEMFASTLEX_STORE:
    case OP_COND_EXPR:
    case OP_DOR:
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
        else if (op->op_type == OP_DOR) {
            OP *rhs = cLOGOPx(op)->op_other;
            if (rhs && rhs->op_type == OP_CONST
                && fe_const_type(aTHX_ rhs, &ct, NULL, NULL) && ct == JT_F64) {
                fe->op_wants_f64[i] = TRUE;
            }
            else if (rhs && rhs->op_type == OP_PADSV) {
                I32 v_idx = fe_find_var(fe, rhs->op_targ);
                if (v_idx >= 0 && fe->fn->vars[v_idx].loop_type == JT_F64) {
                    fe->op_wants_f64[i] = TRUE;
                }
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

bool
fe_infer_types(pTHX_ FeCtx *fe, const U16 *rpo_rev, U16 rpo_cnt)
{
    U16 iter;
    bool changed = TRUE;
    JitType blk_in_val[JIT_MAX_BLOCKS];

    memset(blk_in_val, 0, sizeof(blk_in_val));

    /* Per-expression stack-type propagation over RPO CFG basic blocks */
    for (iter = 0; iter < 8 && changed; iter++) {
        I32 r_idx;
        changed = FALSE;

        for (r_idx = (I32)rpo_cnt - 1; r_idx >= 0; r_idx--) {
            U16 bb_id = rpo_rev[r_idx];
            OP *start_op = NULL;
            OP *op;
            U16 k;
            JitType tstk[JIT_MAX_STACK_LIVE];
            PADOFFSET lval_pad[JIT_MAX_STACK_LIVE];
            int tsp = 0;

            for (k = 0; k < fe->num_bmap; k++) {
                if (fe->bmap[k].bb_id == bb_id) {
                    start_op = fe->bmap[k].leader_op;
                    break;
                }
            }
            if (blk_in_val[bb_id] != JT_VOID) {
                tstk[0]     = blk_in_val[bb_id];
                lval_pad[0] = 0;
                tsp         = 1;
            }
            for (op = start_op; op && op != fe->leaveloop && op != fe->exit_op; ) {
                OPCODE t;
                if (op != start_op) {
                    I32 tb = fe_find_bmap(fe, op);
                    if (tb >= 0) {
                        U16 tgt = fe->bmap[tb].bb_id;
                        if (tsp == 1
                            && op->op_type != OP_AND && op->op_type != OP_OR
                            && op->op_type != OP_COND_EXPR && op->op_type != OP_NOT
                            && op->op_type != OP_UNSTACK && op->op_type != OP_NEXTSTATE) {
                            JitType vt = tstk[0];
                            if (vt != JT_VOID) {
                                if (blk_in_val[tgt] == JT_VOID) {
                                    blk_in_val[tgt] = vt;
                                    changed = TRUE;
                                }
                                else if (vt == JT_F64 && blk_in_val[tgt] == JT_I64) {
                                    blk_in_val[tgt] = JT_F64;
                                    changed = TRUE;
                                }
                                else if (vt == JT_SV && blk_in_val[tgt] != JT_SV) {
                                    blk_in_val[tgt] = JT_SV;
                                    changed = TRUE;
                                }
                            }
                        }
                        break;
                    }
                }
                t = op->op_type;
                switch (t) {
            case OP_COND_EXPR: {
                OP *join = NULL;
                if (fe_is_leaf_select_cond(fe, op, &join)
                    && fe_find_bmap(fe, cLOGOPx(op)->op_other) < 0) {
                    OP *arms[2];
                    JitType at[2];
                    int a;
                    arms[0] = cLOGOPx(op)->op_other;
                    arms[1] = op->op_next;
                    for (a = 0; a < 2; a++) {
                        at[a] = JT_I64;
                        if (arms[a]->op_type == OP_CONST) {
                            (void)fe_const_type(aTHX_ arms[a], &at[a], NULL, NULL);
                        }
                        else if (arms[a]->op_type == OP_PADSV) {
                            I32 v = fe_find_var(fe, arms[a]->op_targ);
                            if (v >= 0 && fe->fn->vars[v].loop_type != JT_VOID) {
                                at[a] = fe->fn->vars[v].loop_type;
                            }
                        }
                        else if (arms[a]->op_type == OP_GVSV && fe->iter_elem_var >= 0) {
                            at[a] = fe->fn->vars[fe->iter_elem_var].loop_type;
                        }
                    }
                    if (tsp >= 1) {
                        JitType mt = (at[0] == JT_SV || at[1] == JT_SV) ? JT_SV
                                   : ((at[0] == JT_F64 || at[1] == JT_F64) ? JT_F64 : JT_I64);
                        tstk[tsp - 1]     = mt;
                        lval_pad[tsp - 1] = 0;
                    }
                    op = join;
                    goto next_infer_op;
                }
                tsp = 0;
                break;
            }
            case OP_NEXTSTATE:
            case OP_UNSTACK:
            case OP_ENTER:
            case OP_LEAVE:
            case OP_AND:
            case OP_OR:
            case OP_ITER:
            case OP_NEXT:
            case OP_LAST:
            case OP_RETURN:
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
                if (tsp < JIT_MAX_STACK_LIVE) {
                    if (fe->fn->iter_is_defgv && fe->iter_elem_var >= 0
                        && cGVOPx_gv(op) == PL_defgv) {
                        tstk[tsp] = fe->fn->vars[fe->iter_elem_var].loop_type;
                    }
                    else {
                        tstk[tsp] = JT_SV;
                    }
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;

            case OP_POS:
                if (tsp >= 1) {
                    tstk[tsp - 1] = JT_SV;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_MULTIDEREF: {
                MderefPlan mp;
                if (fe_decode_multideref(aTHX_ op, &mp)) {
                    if (!(mp.is_delete && (op->op_flags & OPf_WANT) == OPf_WANT_VOID)
                        && tsp < JIT_MAX_STACK_LIVE) {
                        tstk[tsp] = mp.is_exists ? JT_BOOL : JT_SV;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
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
                    bool is_av_ref = ((op->op_flags & OPf_REF) != 0
                                      || (op->op_flags & OPf_WANT) == OPf_WANT_LIST
                                      || fe_find_push_site_by_padav(fe, op) != NULL);
                    tstk[tsp] = is_av_ref ? JT_AV : JT_I64;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;

            case OP_PADHV:
                if (tsp < JIT_MAX_STACK_LIVE) {
                    tstk[tsp] = JT_HV;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;

            case OP_POP:
            case OP_SHIFT:
                if (tsp >= 1) {
                    if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                        tstk[tsp - 1] = JT_SV;
                        lval_pad[tsp - 1] = 0;
                    }
                    else {
                        tsp--;
                    }
                }
                break;

            case OP_UC:
            case OP_LC:
                if (tsp >= 1) {
                    tstk[tsp - 1] = JT_SV;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_SUBSTR:
            case OP_SUBSTR_LEFT: {
                int argc = fe_listop_argc(op);
                if (tsp >= argc && (argc == 2 || argc == 3)) {
                    tsp -= argc;
                    tstk[tsp] = JT_SV;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;
            }

            case OP_RV2AV:
                if (tsp >= 1) {
                    bool is_av_ref = ((op->op_flags & OPf_REF) != 0
                                      || (op->op_flags & OPf_WANT) == OPf_WANT_LIST
                                      || fe_find_push_site_by_rv2av(fe, op) != NULL);
                    tstk[tsp - 1] = is_av_ref ? JT_AV : JT_I64;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_RV2HV:
                if (tsp >= 1) {
                    tstk[tsp - 1] = JT_HV;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_AELEM:
                if (tsp >= 2) {
                    if (tstk[tsp - 2] != JT_AV || tstk[tsp - 1] == JT_F64) {
                        return FALSE;
                    }
                    tsp--;
                    tstk[tsp - 1] = JT_SV;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_HELEM:
                if (tsp >= 2) {
                    if (tstk[tsp - 2] != JT_HV || tstk[tsp - 1] != JT_SV) {
                        return FALSE;
                    }
                    tsp--;
                    tstk[tsp - 1] = JT_SV;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_EXISTS:
                if (tsp >= 2) {
                    if (tstk[tsp - 2] != JT_HV || tstk[tsp - 1] != JT_SV) {
                        return FALSE;
                    }
                    tsp--;
                    tstk[tsp - 1] = JT_BOOL;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_AV2ARYLEN:
                if (tsp >= 1) {
                    tstk[tsp - 1] = JT_I64;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_REF:
                if (tsp >= 1) {
                    tstk[tsp - 1] = (op->op_private & OPpTRUEBOOL) ? JT_BOOL : JT_SV;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_ISA:
                if (tsp >= 2) {
                    tsp -= 2;
                    tstk[tsp] = JT_BOOL;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;

            case OP_BLESSED:
            case OP_REFTYPE:
                if (tsp >= 1) {
                    tstk[tsp - 1] = JT_SV;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_DOR:
                if (tsp >= 1) {
                    OP *rhs = cLOGOPx(op)->op_other;
                    if (tstk[tsp - 1] == JT_SV && rhs && rhs->op_type == OP_PADSV) {
                        I32 rv = fe_find_var(fe, rhs->op_targ);
                        if (rv >= 0) {
                            JitType rt = fe->fn->vars[rv].loop_type;
                            if (rt == JT_I64 || rt == JT_F64) {
                                tstk[tsp - 1] = rt;
                            }
                        }
                    }
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_PADRANGE: {
                U8 cnt = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
                if (cnt == 2 && op->op_next && op->op_next->op_type == OP_PUSH) {
                    I32 v1 = fe_find_var(fe, op->op_targ + 1);
                    if (tsp + 2 <= JIT_MAX_STACK_LIVE && v1 >= 0) {
                        JitType vt = fe->fn->vars[v1].loop_type;
                        tstk[tsp]         = JT_AV;
                        lval_pad[tsp]     = 0;
                        tstk[tsp + 1]     = (vt == JT_VOID) ? JT_I64 : vt;
                        lval_pad[tsp + 1] = 0;
                        tsp += 2;
                    }
                }
                else if (tsp + (int)cnt <= JIT_MAX_STACK_LIVE) {
                    U8 k;
                    for (k = 0; k < cnt; k++) {
                        I32 vk = fe_find_var(fe, op->op_targ + k);
                        JitType vt = (vk >= 0 && fe->fn->vars[vk].loop_type != JT_VOID)
                                     ? fe->fn->vars[vk].loop_type : JT_I64;
                        tstk[tsp]     = vt;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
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
                    tstk[tsp - 1] = (t == OP_LENGTH && (op->op_private & OPpTRUEBOOL))
                                    ? JT_BOOL : JT_I64;
                    lval_pad[tsp - 1] = 0;
                }
                break;

            case OP_INDEX: {
                int argc = fe_listop_argc(op);
                if (tsp >= argc && argc >= 2) {
                    tsp -= argc;
                    tstk[tsp] = (op->op_private & OPpTRUEBOOL) ? JT_BOOL : JT_I64;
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
                int npop  = nargs + ((op->op_flags & OPf_STACKED) ? 1 : 0);
                if (op->op_private & OPpTARGET_MY) {
                    I32 v = fe_find_var(fe, op->op_targ);
                    if (v >= 0 && fe->fn->vars[v].loop_type == JT_VOID) {
                        fe->fn->vars[v].loop_type = JT_SV;
                        changed = TRUE;
                    }
                }
                if (tsp >= npop) {
                    tsp -= npop;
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
                    JitType param_arg_t = JT_VOID;
                    U8 ai;
                    for (ai = 0; ai < ic->argc; ai++) {
                        if (tstk[tsp - ic->argc + ai] == JT_F64) {
                            any_arg_f64 = TRUE;
                        }
                    }
                    if (ic->plan.ret_param_idx >= 0 && ic->plan.ret_param_idx < (I8)ic->argc) {
                        param_arg_t = tstk[tsp - ic->argc + ic->plan.ret_param_idx];
                    }
                    tsp -= ic->argc;
                    if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                        JitType rt = ic->plan.ret_type;
                        if (ic->plan.ret_is_arith && (ic->plan.wants_f64 || any_arg_f64)) {
                            rt = JT_F64;
                        }
                        else if (rt == JT_SV && param_arg_t != JT_VOID) {
                            rt = param_arg_t;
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

            case OP_ANONHASH:
            case OP_ANONLIST:
            case OP_JOIN:
            case OP_SPRINTF: {
                int argc = fe_listop_argc(op);
                if (tsp >= argc) {
                    tsp -= argc;
                    if (tsp < JIT_MAX_STACK_LIVE) {
                        tstk[tsp]     = JT_SV;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
                }
                break;
            }

            case OP_BLESS:
                if (tsp >= 2) {
                    tsp -= 2;
                    if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID
                        && tsp < JIT_MAX_STACK_LIVE) {
                        tstk[tsp]     = JT_SV;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
                }
                break;

            case OP_MODULO:
            case OP_I_ADD:
            case OP_I_SUBTRACT:
            case OP_I_MULTIPLY:
            case OP_I_DIVIDE:
            case OP_I_MODULO:
            case OP_BIT_AND:
            case OP_BIT_OR:
            case OP_BIT_XOR:
            case OP_NBIT_AND:
            case OP_NBIT_OR:
            case OP_NBIT_XOR:
            case OP_LEFT_SHIFT:
            case OP_RIGHT_SHIFT:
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

            case OP_COMPLEMENT:
            case OP_NCOMPLEMENT:
                if (tsp >= 1) {
                    if (tstk[tsp - 1] == JT_F64) {
                        return FALSE;
                    }
                    if ((op->op_flags & OPf_WANT) == OPf_WANT_VOID) {
                        tsp--;
                    }
                    else {
                        tstk[tsp - 1] = JT_I64;
                        lval_pad[tsp - 1] = 0;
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
                    if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                        bool is_int = (t == OP_I_PREINC || t == OP_I_PREDEC
                                       || t == OP_I_POSTINC || t == OP_I_POSTDEC);
                        if (is_int) {
                            if (tstk[tsp - 1] == JT_F64) return FALSE;
                            tstk[tsp - 1] = JT_I64;
                        }
                        else if (tstk[tsp - 1] == JT_SV) {
                            tstk[tsp - 1] = JT_I64;
                        }
                        lval_pad[tsp - 1] = 0;
                    }
                    else {
                        tsp--;
                    }
                }
                break;

            case OP_UNDEF:
                if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR && tsp < JIT_MAX_STACK_LIVE) {
                    tstk[tsp] = JT_SV;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;

            case OP_REGCOMP:
                break;

            case OP_MATCH: {
                bool has_rc = FALSE;
                if (op->op_flags & OPf_KIDS) {
                    OP *kid;
                    for (kid = cPMOPx(op)->op_first; kid; kid = OpSIBLING(kid)) {
                        if (kid->op_type == OP_REGCOMP) {
                            has_rc = TRUE;
                            break;
                        }
                    }
                }
                if (has_rc && tsp >= 1) {
                    tsp--;
                }
                if ((op->op_flags & OPf_STACKED) && tsp >= 1) {
                    tsp--;
                }
                if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR
                    && tsp < JIT_MAX_STACK_LIVE) {
                    tstk[tsp] = JT_BOOL;
                    lval_pad[tsp] = 0;
                    tsp++;
                }
                break;
            }

            case OP_TRANS:
            case OP_TRANSR: {
                if ((op->op_flags & OPf_STACKED) && tsp >= 1) {
                    tsp--;
                }
                if (t == OP_TRANSR) {
                    if (tsp < JIT_MAX_STACK_LIVE) {
                        tstk[tsp] = JT_SV;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
                }
                else if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                    if (tsp < JIT_MAX_STACK_LIVE) {
                        tstk[tsp] = JT_I64;
                        lval_pad[tsp] = 0;
                        tsp++;
                    }
                }
                break;
            }

            case OP_SUBST: {
                JitSubstSpec spec;
                /* Replacement SV is always on top of stack; target SV below it if stacked. */
                if (tsp >= 1) tsp--;
                if ((op->op_flags & OPf_STACKED) && tsp >= 1) tsp--;
                if (jit_analyze_subst_op(aTHX_ op, &spec)) {
                    if (spec.ret_mode == JIT_SUBST_RET_BOOL) {
                        if (tsp < JIT_MAX_STACK_LIVE) {
                            tstk[tsp] = JT_BOOL;
                            lval_pad[tsp] = 0;
                            tsp++;
                        }
                    }
                    else if (spec.ret_mode == JIT_SUBST_RET_SV_COUNT
                             || spec.ret_mode == JIT_SUBST_RET_SV_R) {
                        if (tsp < JIT_MAX_STACK_LIVE) {
                            tstk[tsp] = JT_SV;
                            lval_pad[tsp] = 0;
                            tsp++;
                        }
                    }
                }
                break;
            }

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
            if (t == OP_AND || t == OP_OR || t == OP_COND_EXPR
                || t == OP_ITER || t == OP_NEXT || t == OP_LAST) {
                break;
            }
            op = op->op_next;
            next_infer_op: ;
            }
        }
    }
    fe_compute_expr_f64(aTHX_ fe);
    return TRUE;
}

