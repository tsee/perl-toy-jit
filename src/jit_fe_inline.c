#include "jit_frontend_internal.h"

FeInlineCall *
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

FeInlineCall *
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

static I32
fe_callee_lex_index(const FeCalleePlan *plan, PADOFFSET padix)
{
    U16 i;
    for (i = 0; i < plan->n_lex; i++) {
        if (plan->lex[i].callee_padix == padix) {
            return (I32)i;
        }
    }
    return -1;
}

static I32
fe_callee_find_or_add_lex(pTHX_ FeCalleePlan *plan, CV *cv, PADOFFSET padix,
                          U8 flags, bool force_sv)
{
    I32 idx = fe_callee_lex_index(plan, padix);
    PADNAMELIST *pnl;
    PADNAME *pn;
    SV *sv;
    if (idx >= 0) {
        plan->lex[idx].flags |= flags;
        if (force_sv) plan->lex[idx].force_sv = TRUE;
        return idx;
    }
    if (padix == 0 || plan->n_lex >= JIT_MAX_CALLEE_LEX || !cv || !CvPADLIST(cv)) {
        return -1;
    }
    pnl = PadlistNAMES(CvPADLIST(cv));
    if (!pnl || padix > (PADOFFSET)PadnamelistMAX(pnl)) {
        return -1;
    }
    pn = PadnamelistARRAY(pnl)[padix];
    if (!pn || !PadnamePV(pn) || PadnamePV(pn)[0] != '$'
        || PadnameIsSTATE(pn) || !PadnameOUTER(pn)) {
        return -1;
    }
    sv = PL_curpad[padix];
    if (!sv || SvPADTMP(sv)) {
        return -1;
    }
    idx = (I32)plan->n_lex++;
    plan->lex[idx].callee_padix   = padix;
    plan->lex[idx].sv             = sv;
    plan->lex[idx].caller_var_idx = 0;
    plan->lex[idx].flags          = flags;
    plan->lex[idx].force_sv       = force_sv;
    return idx;
}

static bool
fe_validate_callee_linear(pTHX_ CV *cv, FeCalleePlan *plan, OP *start_op,
                          OP **out_ops, U16 *out_num_ops, int *out_csp,
                          OP **out_branch_op)
{
    OP *op = start_op;
    int csp = 0;
    int mem_writes = 0;
    bool saw_end = FALSE;
    *out_num_ops = 0;
    if (out_branch_op) *out_branch_op = NULL;

    while (op) {
        OPCODE t = op->op_type;
        if (*out_num_ops >= JIT_MAX_CALLEE_OPS) {
            return FALSE;
        }
        if (t == OP_NEXTSTATE) {
            if (CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE)) {
                return FALSE;
            }
            op = op->op_next;
            continue;
        }
        if (t == OP_NULL || t == OP_ENTER || t == OP_LEAVE || t == OP_UNSTACK) {
            op = op->op_next;
            continue;
        }
        if (out_branch_op && (t == OP_COND_EXPR || t == OP_AND || t == OP_OR)) {
            if (csp != 1 || mem_writes > 0) return FALSE;
            *out_branch_op = op;
            *out_csp = csp;
            return TRUE;
        }
        if (t == OP_PUSHMARK && op->op_next) {
            /* Allowed only for early `return <expr>;` */
            op = op->op_next;
            continue;
        }
        if (t == OP_LEAVESUB || (t == OP_RETURN && (op->op_flags & OPf_WANT) != OPf_WANT_LIST)) {
            out_ops[(*out_num_ops)++] = op;
            saw_end = TRUE;
            break;
        }
        /* Keep stateful callees atomic: no fallible op after a memory write in the same branch */
        if (mem_writes > 0) {
            return FALSE;
        }
        switch (t) {
        case OP_CONST: {
            JitType ct = JT_VOID;
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !fe_const_type(aTHX_ op, &ct, NULL, NULL)) {
                return FALSE;
            }
            if (ct == JT_F64) plan->wants_f64 = TRUE;
            csp++;
            break;
        }
        case OP_PADSV:
            if ((op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO)) || op->op_targ == 0) {
                return FALSE;
            }
            if (op->op_flags & OPf_MOD) {
                OPCODE nxt_t = op->op_next ? op->op_next->op_type : OP_NULL;
                if (fe_callee_param_index(plan, op->op_targ) >= 0
                    || fe_callee_field_index(plan, op->op_targ) >= 0) {
                    return FALSE;
                }
                if (nxt_t != OP_SASSIGN
                    && nxt_t != OP_PREINC && nxt_t != OP_PREDEC
                    && nxt_t != OP_POSTINC && nxt_t != OP_POSTDEC
                    && nxt_t != OP_I_PREINC && nxt_t != OP_I_PREDEC
                    && nxt_t != OP_I_POSTINC && nxt_t != OP_I_POSTDEC) {
                    return FALSE;
                }
                if (fe_callee_find_or_add_lex(aTHX_ plan, cv, op->op_targ,
                                              JIT_VAR_READ | JIT_VAR_WRITTEN, FALSE) < 0) {
                    return FALSE;
                }
            }
            else if (fe_callee_param_index(plan, op->op_targ) < 0
                     && fe_callee_field_index(plan, op->op_targ) < 0) {
                if (fe_callee_find_or_add_lex(aTHX_ plan, cv, op->op_targ,
                                              JIT_VAR_READ, FALSE) < 0) {
                    return FALSE;
                }
            }
            csp++;
            break;
        case OP_UNDEF:
            if (!(op->op_private & OPpTARGET_MY)
                || (op->op_private & OPpLVAL_INTRO)
                || op->op_targ == 0
                || fe_callee_param_index(plan, op->op_targ) >= 0
                || fe_callee_field_index(plan, op->op_targ) >= 0) {
                return FALSE;
            }
            if (fe_callee_find_or_add_lex(aTHX_ plan, cv, op->op_targ,
                                          JIT_VAR_READ | JIT_VAR_WRITTEN, TRUE) < 0) {
                return FALSE;
            }
            plan->has_sv_mem_write = TRUE;
            mem_writes++;
            if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                csp++;
            }
            break;
        case OP_PREINC: case OP_PREDEC:
        case OP_POSTINC: case OP_POSTDEC:
        case OP_I_PREINC: case OP_I_PREDEC:
        case OP_I_POSTINC: case OP_I_POSTDEC:
            if ((op->op_flags & OPf_MOD) || csp < 1) {
                return FALSE;
            }
            if ((op->op_flags & OPf_WANT) == OPf_WANT_VOID) {
                csp--;
            }
            break;
        case OP_SUBSTR:
        case OP_SUBSTR_LEFT: {
            int argc = fe_listop_argc(op);
            U8 priv_argc = (U8)(op->op_private & OPpARG4_MASK);
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)
                || (op->op_private & (OPpSUBSTR_REPL_FIRST | OPpTARGET_MY))
                || op->op_targ == 0 || !PL_curpad[op->op_targ]) {
                return FALSE;
            }
            if (t == OP_SUBSTR_LEFT
                ? (argc != 2 || priv_argc != 3)
                : !((argc == 2 && priv_argc == 2) || (argc == 3 && priv_argc == 3))) {
                return FALSE;
            }
            if (csp < argc) {
                return FALSE;
            }
            csp = csp - argc + 1;
            break;
        }
        case OP_SASSIGN:
            if ((op->op_private & OPpASSIGN_BACKWARDS) || csp < 2) {
                return FALSE;
            }
            plan->has_sv_mem_write = TRUE;
            mem_writes++;
            csp -= 2;
            if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                csp++;
            }
            break;
        case OP_MULTIDEREF: {
            MderefPlan mp;
            U16 s;
            if (!fe_decode_multideref(aTHX_ op, &mp) || mp.is_mod || mp.is_defer || mp.is_delete) {
                return FALSE;
            }
            for (s = 0; s < mp.num_steps; s++) {
                const MderefStep *st = &mp.steps[s];
                bool is_hv = (st->kind == MSTEP_RV_HV || st->kind == MSTEP_PAD_HV);
                if (st->kind == MSTEP_PAD_AV || st->kind == MSTEP_PAD_HV) {
                    return FALSE;
                }
                if (st->root_padix != 0
                    && fe_callee_param_index(plan, st->root_padix) < 0) {
                    return FALSE;
                }
                if (!st->is_const_idx) {
                    if (is_hv || fe_callee_param_index(plan, st->idx_padix) < 0) {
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
            if (csp < 1 || (op->op_private & OPpTARGET_MY)) {
                return FALSE;
            }
            break;
        case OP_DOR: {
            OP *rhs = cLOGOPx(op)->op_other;
            if (csp < 1 || (op->op_flags & OPf_WANT) == OPf_WANT_VOID
                || (op->op_flags & OPf_MOD)
                || !rhs || rhs->op_next != op->op_next) {
                return FALSE;
            }
            if (rhs->op_type == OP_CONST) {
                JitType ct = JT_VOID;
                if (!fe_const_type(aTHX_ rhs, &ct, NULL, NULL)) return FALSE;
                if (ct == JT_F64) plan->wants_f64 = TRUE;
            }
            else if (rhs->op_type == OP_PADSV) {
                if ((rhs->op_flags & OPf_MOD)
                    || (rhs->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
                    || fe_callee_param_index(plan, rhs->op_targ) < 0) {
                    return FALSE;
                }
            }
            else {
                return FALSE;
            }
            break;
        }
        case OP_LT: case OP_LE: case OP_GT: case OP_GE: case OP_EQ: case OP_NE:
        case OP_I_LT: case OP_I_LE: case OP_I_GT: case OP_I_GE: case OP_I_EQ: case OP_I_NE:
        case OP_SEQ: case OP_SNE: case OP_SLT: case OP_SLE: case OP_SGT: case OP_SGE:
            if (csp < 2) {
                return FALSE;
            }
            csp--;
            break;
        default:
            return FALSE;
        }
        out_ops[(*out_num_ops)++] = op;
        op = op->op_next;
    }

    if (!saw_end) return FALSE;
    *out_csp = csp;
    return TRUE;
}

static JitType
fe_callee_span_ret_type(pTHX_ const FeCalleePlan *plan, OP *const *ops, U16 num_ops,
                        bool *out_is_arith, I8 *out_param_idx)
{
    if (out_is_arith) *out_is_arith = FALSE;
    if (out_param_idx) *out_param_idx = -1;
    if (num_ops >= 2) {
        OP *last = ops[num_ops - 2];
        OPCODE last_op = last->op_type;
        if (last_op == OP_DIVIDE) {
            if (out_is_arith) *out_is_arith = TRUE;
            return JT_F64;
        }
        if (last_op == OP_ADD || last_op == OP_SUBTRACT
            || last_op == OP_MULTIPLY || last_op == OP_NEGATE) {
            if (out_is_arith) *out_is_arith = TRUE;
            return plan->wants_f64 ? JT_F64 : JT_I64;
        }
        if (last_op == OP_CONST) {
            JitType ct = JT_VOID;
            if (fe_const_type(aTHX_ last, &ct, NULL, NULL)) {
                return ct;
            }
            return JT_SV;
        }
        if (last_op == OP_PADSV) {
            I32 pi = fe_callee_param_index(plan, last->op_targ);
            if (pi >= 0 && out_param_idx) {
                *out_param_idx = (I8)pi;
            }
            return JT_SV;
        }
        if (last_op == OP_LT || last_op == OP_LE || last_op == OP_GT || last_op == OP_GE
            || last_op == OP_EQ || last_op == OP_NE
            || last_op == OP_I_LT || last_op == OP_I_LE || last_op == OP_I_GT
            || last_op == OP_I_GE || last_op == OP_I_EQ || last_op == OP_I_NE
            || last_op == OP_SEQ || last_op == OP_SNE || last_op == OP_SLT
            || last_op == OP_SLE || last_op == OP_SGT || last_op == OP_SGE
            || last_op == OP_NOT || last_op == OP_DEFINED) {
            return JT_BOOL;
        }
        if (last_op == OP_LENGTH || last_op == OP_ORD
            || last_op == OP_I_ADD || last_op == OP_I_SUBTRACT
            || last_op == OP_I_MULTIPLY || last_op == OP_I_DIVIDE
            || last_op == OP_I_MODULO || last_op == OP_I_NEGATE) {
            return JT_I64;
        }
    }
    return JT_SV;
}

static bool
fe_validate_pure_leaf_callee(pTHX_ CV *cv, U8 argc, bool is_method, bool is_class_method,
                             FeCalleePlan *plan)
{
    OP *op;
    OP *br_op = NULL;
    SV **saved_curpad = PL_curpad;
    bool has_multiparam = FALSE;
    int  csp = 0;

    memset(plan, 0, sizeof(*plan));
    plan->argc          = argc;
    plan->ret_type      = JT_SV;
    plan->ret_param_idx = -1;

    if (!cv || SvTYPE((SV *)cv) != SVt_PVCV || CvISXSUB(cv)
        || !CvSTART(cv) || !CvROOT(cv) || CvCLONE(cv) || CvLVALUE(cv) || CvCONST(cv)) {
        return FALSE;
    }
    if (CvPADLIST(cv) && PadlistMAX(CvPADLIST(cv)) >= 1) {
        PL_curpad = PadARRAY(PadlistARRAY(CvPADLIST(cv))[1]);
    }

    op = CvSTART(cv);
    if (argc == 0 && !is_method) {
        while (op && (op->op_type == OP_NEXTSTATE || op->op_type == OP_NULL)) {
            if (op->op_type == OP_NEXTSTATE
                && (CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE))) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            op = op->op_next;
        }
        if (op && op->op_type == OP_MULTIPARAM) {
            struct op_multiparam_aux *aux =
                (struct op_multiparam_aux *)cUNOP_AUXx(op)->op_aux;
            if (!aux || aux->n_named != 0 || aux->slurpy != 0
                || aux->min_args != 0 || aux->n_positional != 0) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            op = op->op_next;
        }
        has_multiparam = TRUE;
    }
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
    if (is_method && !is_class_method && op && op->op_type == OP_METHSTART) {
        U32 max_fix = 0;
        if (!jit_extract_methstart_fields(op, plan->fields, JIT_MAX_VARS,
                                          &plan->n_fields, &max_fix)) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        op = op->op_next;
    }
    else if (is_class_method && op && op->op_type == OP_METHSTART) {
        PL_curpad = saved_curpad;
        return FALSE;
    }
#else
    PERL_UNUSED_ARG(is_method);
    PERL_UNUSED_ARG(is_class_method);
#endif

    if (!fe_validate_callee_linear(aTHX_ cv, plan, op, plan->ops, &plan->num_ops, &csp, &br_op)) {
        PL_curpad = saved_curpad;
        return FALSE;
    }

    if (br_op) {
        int csp_t = 0, csp_e = 0;
        OP *oth = cLOGOPx(br_op)->op_other;
        OP *nxt = br_op->op_next;
        if (!oth || !nxt || plan->num_ops == 0) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        memcpy(plan->cond_ops, plan->ops, (size_t)plan->num_ops * sizeof(OP *));
        plan->num_cond_ops = plan->num_ops;
        plan->is_branching = TRUE;
        plan->invert_cond  = (br_op->op_type == OP_OR) ? TRUE : FALSE;

        if (!fe_validate_callee_linear(aTHX_ cv, plan, oth, plan->then_ops, &plan->num_then_ops, &csp_t, NULL)
            || !fe_validate_callee_linear(aTHX_ cv, plan, nxt, plan->else_ops, &plan->num_else_ops, &csp_e, NULL)
            || csp_t != 1 || csp_e != 1) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        PL_curpad = saved_curpad;
        plan->returns_val = TRUE;
        {
            bool a1 = FALSE, a2 = FALSE;
            I8 p1 = -1, p2 = -1;
            JitType rt1 = fe_callee_span_ret_type(aTHX_ plan, plan->then_ops, plan->num_then_ops, &a1, &p1);
            JitType rt2 = fe_callee_span_ret_type(aTHX_ plan, plan->else_ops, plan->num_else_ops, &a2, &p2);
            plan->ret_is_arith = (a1 || a2) ? TRUE : FALSE;
            if (p1 >= 0 && p1 == p2) plan->ret_param_idx = p1;
            if (rt1 == rt2) {
                plan->ret_type = rt1;
            }
            else if ((rt1 == JT_F64 && rt2 == JT_I64) || (rt1 == JT_I64 && rt2 == JT_F64)) {
                plan->ret_type = JT_F64;
            }
            else {
                plan->ret_type = JT_SV;
            }
        }
        return TRUE;
    }

    PL_curpad = saved_curpad;
    if (csp > 1) {
        return FALSE;
    }
    plan->returns_val = (csp == 1) ? TRUE : FALSE;
    plan->ret_type    = (csp == 1)
                        ? fe_callee_span_ret_type(aTHX_ plan, plan->ops, plan->num_ops,
                                                  &plan->ret_is_arith, &plan->ret_param_idx)
                        : JT_SV;
    return TRUE;
}

static bool
fe_validate_ctor_callee(pTHX_ CV *cv, U8 argc, bool is_class_method,
                        bool have_const_kv_args, SV *const *call_keys, U8 n_call_pairs,
                        FeCtorPlan *ctor)
{
    OP *op;
    SV **saved_curpad = PL_curpad;
    PADOFFSET param_padix[JIT_PERL_CALL_MAX_ARGS];
    U8 n_pos = 0;
    PADOFFSET slurpy_hv_padix = 0;
    bool has_prologue = FALSE;

    memset(ctor, 0, sizeof(*ctor));
    memset(param_padix, 0, sizeof(param_padix));

    if (!cv || SvTYPE((SV *)cv) != SVt_PVCV || CvISXSUB(cv)
        || !CvSTART(cv) || !CvROOT(cv) || CvCLONE(cv) || CvLVALUE(cv) || CvCONST(cv)) {
        return FALSE;
    }
    if (CvPADLIST(cv) && PadlistMAX(CvPADLIST(cv)) >= 1) {
        PL_curpad = PadARRAY(PadlistARRAY(CvPADLIST(cv))[1]);
    }

    op = CvSTART(cv);
    while (op && (op->op_type == OP_NEXTSTATE || op->op_type == OP_NULL)) {
        if (op->op_type == OP_NEXTSTATE
            && (CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE))) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        op = op->op_next;
    }
    if (!op) {
        PL_curpad = saved_curpad;
        return FALSE;
    }

    if (op->op_type == OP_MULTIPARAM) {
        struct op_multiparam_aux *aux =
            (struct op_multiparam_aux *)cUNOP_AUXx(op)->op_aux;
        U8 i;
        if (!aux || aux->n_named != 0 || aux->min_args != aux->n_positional
            || aux->n_positional > JIT_PERL_CALL_MAX_ARGS) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        if (aux->slurpy == '%') {
            if (!have_const_kv_args || aux->n_positional != 1
                || aux->slurpy_padix == 0 || aux->param_padix[0] == 0
                || argc != (U8)(1 + n_call_pairs * 2)) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            param_padix[0]  = aux->param_padix[0];
            n_pos           = 1;
            slurpy_hv_padix = aux->slurpy_padix;
        }
        else if (aux->slurpy == 0) {
            if (aux->n_positional != (size_t)argc) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            for (i = 0; i < argc; i++) {
                if (aux->param_padix[i] == 0) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                param_padix[i] = aux->param_padix[i];
            }
            n_pos = argc;
        }
        else {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        has_prologue = TRUE;
        op = op->op_next;
    }
    else if (op->op_type == OP_PADRANGE) {
        U8 cnt = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
        U8 i;
        OP *aassign = op->op_next;
        PADNAMELIST *pnl = CvPADLIST(cv) ? PadlistNAMES(CvPADLIST(cv)) : NULL;
        if (!(op->op_private & OPpLVAL_INTRO) || !(op->op_flags & OPf_SPECIAL)
            || !pnl || cnt < 1 || cnt > JIT_PERL_CALL_MAX_ARGS || op->op_targ == 0
            || !aassign || aassign->op_type != OP_AASSIGN
            || (aassign->op_flags & OPf_MOD)
            || (aassign->op_flags & OPf_WANT) != OPf_WANT_VOID) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        if (cnt == 2) {
            PADNAME *pn0 = (op->op_targ <= (PADOFFSET)PadnamelistMAX(pnl))
                           ? PadnamelistARRAY(pnl)[op->op_targ] : NULL;
            PADNAME *pn1 = (op->op_targ + 1 <= (PADOFFSET)PadnamelistMAX(pnl))
                           ? PadnamelistARRAY(pnl)[op->op_targ + 1] : NULL;
            if (pn0 && PadnamePV(pn0) && PadnamePV(pn0)[0] == '$'
                && pn1 && PadnamePV(pn1) && PadnamePV(pn1)[0] == '%') {
                if (!have_const_kv_args || argc != (U8)(1 + n_call_pairs * 2)) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                param_padix[0]  = op->op_targ;
                n_pos           = 1;
                slurpy_hv_padix = op->op_targ + 1;
                has_prologue    = TRUE;
                op              = aassign->op_next;
            }
        }
        if (!has_prologue) {
            if (cnt > argc || (aassign->op_private & OPpASSIGN_COMMON_AGG)) {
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
                param_padix[i] = pix;
            }
            n_pos        = cnt;
            has_prologue = TRUE;
            op           = aassign->op_next;
        }
    }
    else if (op->op_type == OP_SHIFT) {
        U8 next_p = 0;
        while (op && op->op_type == OP_SHIFT) {
            OP *st = op->op_next;
            if ((op->op_flags & OPf_KIDS) || !st || st->op_type != OP_PADSV_STORE
                || !(st->op_private & OPpLVAL_INTRO) || st->op_targ == 0
                || next_p >= argc || next_p >= JIT_PERL_CALL_MAX_ARGS) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            param_padix[next_p++] = st->op_targ;
            op = st->op_next;
            while (op && (op->op_type == OP_NEXTSTATE || op->op_type == OP_NULL)) {
                if (op->op_type == OP_NEXTSTATE
                    && (CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE))) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                op = op->op_next;
            }
        }
        if (next_p == 0) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        n_pos        = next_p;
        has_prologue = TRUE;
    }

    if (!has_prologue) {
        PL_curpad = saved_curpad;
        return FALSE;
    }

    while (op && (op->op_type == OP_NEXTSTATE || op->op_type == OP_NULL
                  || op->op_type == OP_ENTER || op->op_type == OP_LEAVE
                  || op->op_type == OP_UNSTACK)) {
        if (op->op_type == OP_NEXTSTATE
            && (CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE))) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        op = op->op_next;
    }
    /* Optional pushmark for explicit `return bless { ... }, $class;` */
    if (op && op->op_type == OP_PUSHMARK && op->op_next
        && op->op_next->op_type == OP_PUSHMARK) {
        op = op->op_next;
    }
    if (!op || op->op_type != OP_PUSHMARK) {
        PL_curpad = saved_curpad;
        return FALSE;
    }
    op = op->op_next;

    /* Parse key => val pairs until OP_ANONHASH */
    while (op && op->op_type != OP_ANONHASH) {
        FeCtorField *f;
        SV *out_ksv;
        U8 pi;
        if (ctor->nfields >= (JIT_ANON_MAX_ITEMS / 2)) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        /* Key must be a plain PV constant */
        if (op->op_type != OP_CONST) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        out_ksv = cSVOPx_sv(op);
        if (!out_ksv || !SvPOK(out_ksv) || SvGMAGICAL(out_ksv)) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        f = &ctor->fields[ctor->nfields++];
        memset(f, 0, sizeof(*f));
        f->out_key       = out_ksv;
        f->arg_idx       = -1;
        f->dor_param_idx = -1;
        op = op->op_next;
        if (!op) {
            PL_curpad = saved_curpad;
            return FALSE;
        }

        /* Value: $args{const_key}, positional $param, or OP_CONST */
        if (op->op_type == OP_MULTIDEREF && slurpy_hv_padix != 0) {
            MderefPlan mp;
            I32 match_arg = -1;
            int p_i;
            if (!fe_decode_multideref(aTHX_ op, &mp)
                || mp.num_steps != 1 || mp.is_mod || mp.is_defer
                || mp.is_exists || mp.is_delete
                || mp.steps[0].kind != MSTEP_PAD_HV
                || mp.steps[0].root_padix != slurpy_hv_padix
                || !mp.steps[0].is_const_idx
                || !mp.steps[0].key_sv || !SvPOK(mp.steps[0].key_sv)
                || SvGMAGICAL(mp.steps[0].key_sv)) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            /* Scan last-to-first for Perl's last-wins hash assignment semantics */
            for (p_i = (int)n_call_pairs - 1; p_i >= 0; p_i--) {
                if (sv_eq(call_keys[p_i], mp.steps[0].key_sv)) {
                    match_arg = 1 + p_i * 2 + 1;
                    break;
                }
            }
            f->kind    = CTOR_VAL_ARG_HASH;
            f->arg_idx = (I8)match_arg;
            op = op->op_next;
        }
        else if (op->op_type == OP_PADSV) {
            I8 pidx = -1;
            if ((op->op_flags & OPf_MOD)
                || (op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
                || op->op_targ == 0) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            for (pi = 0; pi < n_pos; pi++) {
                if (param_padix[pi] == op->op_targ) {
                    pidx = (I8)pi;
                    break;
                }
            }
            if (pidx < 0) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            f->kind    = CTOR_VAL_PARAM;
            f->arg_idx = pidx;
            op = op->op_next;
        }
        else if (op->op_type == OP_CONST) {
            JitType ct = JT_VOID;
            if (!fe_const_type(aTHX_ op, &ct, NULL, NULL)) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            f->kind     = CTOR_VAL_CONST;
            f->const_op = op;
            op = op->op_next;
        }
        else {
            PL_curpad = saved_curpad;
            return FALSE;
        }

        /* Optional // default */
        if (op && op->op_type == OP_DOR && f->kind != CTOR_VAL_CONST) {
            OP *rhs = cLOGOPx(op)->op_other;
            U8 want = (op->op_flags & OPf_WANT);
            if ((want != OPf_WANT_SCALAR && want != OPf_WANT_LIST)
                || (op->op_flags & OPf_MOD)
                || !rhs || rhs->op_next != op->op_next) {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            if (rhs->op_type == OP_CONST) {
                JitType ct = JT_VOID;
                if (!fe_const_type(aTHX_ rhs, &ct, NULL, NULL)) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                f->has_dor    = TRUE;
                f->dor_rhs_op = rhs;
            }
            else if (rhs->op_type == OP_PADSV) {
                I8 dpidx = -1;
                if ((rhs->op_flags & OPf_MOD)
                    || (rhs->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
                    || rhs->op_targ == 0) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                for (pi = 0; pi < n_pos; pi++) {
                    if (param_padix[pi] == rhs->op_targ) {
                        dpidx = (I8)pi;
                        break;
                    }
                }
                if (dpidx < 0) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                f->has_dor       = TRUE;
                f->dor_rhs_op    = rhs;
                f->dor_param_idx = dpidx;
            }
            else {
                PL_curpad = saved_curpad;
                return FALSE;
            }
            op = op->op_next;
        }
    }

    if (!op || op->op_type != OP_ANONHASH
        || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
        || (op->op_flags & OPf_MOD)) {
        PL_curpad = saved_curpad;
        return FALSE;
    }
    op = op->op_next;

    /* Optional `bless { ... }, $class` */
    if (op && op->op_type == OP_PADSV
        && !(op->op_flags & OPf_MOD)
        && !(op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
        && n_pos >= 1 && op->op_targ == param_padix[0]
        && op->op_next && op->op_next->op_type == OP_BLESS) {
        OP *bless_op = op->op_next;
        if (!is_class_method
            || (bless_op->op_flags & OPf_MOD)
            || !(bless_op->op_flags & OPf_KIDS)
            || fe_listop_argc(bless_op) != 2) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        ctor->bless_with_class = TRUE;
        op = bless_op->op_next;
    }

    while (op && (op->op_type == OP_NULL || op->op_type == OP_LEAVE)) {
        op = op->op_next;
    }
    if (!op || (op->op_type != OP_LEAVESUB
                && !(op->op_type == OP_RETURN
                     && (op->op_flags & OPf_WANT) != OPf_WANT_LIST))) {
        PL_curpad = saved_curpad;
        return FALSE;
    }

    PL_curpad = saved_curpad;
    ctor->is_ctor = TRUE;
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

static HV *
fe_sample_monomorphic_stash(pTHX_ FeCtx *fe, PADOFFSET padix)
{
    if (fe->fn->kind == JIT_LOOP_PATTERN_B
        && ((padix != 0 && padix == fe->fn->iter_padix)
            || (padix == 0 && fe->fn->iter_is_defgv))) {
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
            SSize_t fill = AvFILLp((AV *)ary_sv);
            SSize_t lim  = (fill < 7) ? fill : 7;
            HV *first_st = NULL;
            SSize_t idx;
            for (idx = 0; idx <= lim; idx++) {
                SV **elem = av_fetch((AV *)ary_sv, idx, 0);
                SV *sv = elem ? *elem : NULL;
                HV *st;
                if (!sv || !SvROK(sv) || !SvOBJECT(SvRV(sv))) {
                    return NULL;
                }
                st = SvSTASH(SvRV(sv));
                if (!st) return NULL;
                if (!first_st) {
                    first_st = st;
                }
                else if (st != first_st) {
                    /* Polymorphic array: skip monomorphic speculation -> use M18a Method PIC */
                    return NULL;
                }
            }
            return first_st;
        }
        return NULL;
    }
    {
        SV *sample = (padix != 0) ? PL_curpad[padix] : NULL;
        if (sample && SvROK(sample) && SvOBJECT(SvRV(sample))) {
            return SvSTASH(SvRV(sample));
        }
    }
    return NULL;
}

bool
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
    bool is_class_method = FALSE;
    bool have_cv = FALSE;
    bool have_const_kv_args = FALSE;
    SV *call_keys[JIT_ANON_MAX_ITEMS / 2];
    U8 n_call_pairs = 0;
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
    if (arg_cnt > JIT_PERL_CALL_MAX_ARGS) {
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

    memset(&cg, 0, sizeof(cg));
    memset(&ic, 0, sizeof(ic));
    memset(call_keys, 0, sizeof(call_keys));

    /* Resolve direct sub or method target CV (including class-method OP_CONST invocant) */
    if (dispatch_op->op_type == OP_GV) {
        SV *gv_sv = (SV *)cGVOPx_gv(dispatch_op);
        if (gv_sv) {
            if (isGV(gv_sv)) {
                if (GvGP((GV *)gv_sv)) {
                    cv = GvCVu((GV *)gv_sv);
                    cg.gv = (GV *)gv_sv;
                }
            }
            else if (SvROK(gv_sv) && SvTYPE(SvRV(gv_sv)) == SVt_PVCV) {
                cv = (CV *)SvRV(gv_sv);
                cg.gv = NULL;
            }
            if (cv) {
                cg.kind    = JIT_CGUARD_DIRECT;
                cg.cv      = cv;
                cg.cv_root = CvROOT(cv);
                cg.sub_gen = PL_sub_generation;
                have_cv    = TRUE;
            }
        }
    }
    else {
        OP *a0 = arg0;
        bool ok_inv = FALSE;
        SV *class_sv = NULL;
        while (a0 && a0->op_type == OP_NULL && (a0->op_flags & OPf_KIDS)) {
            a0 = cUNOPx(a0)->op_first;
        }
        if (arg_cnt >= 1 && a0) {
            if (a0->op_type == OP_CONST) {
                SV *csv = cSVOPx_sv(a0);
                if (csv && SvPOK(csv) && !SvGMAGICAL(csv) && SvCUR(csv) > 0) {
                    class_sv        = csv;
                    is_class_method = TRUE;
                    ok_inv          = TRUE;
                }
            }
            else if (a0->op_type == OP_PADSV
                     && !(a0->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
                     && a0->op_targ != 0) {
                invocant_padix = a0->op_targ;
                ok_inv = TRUE;
            }
            else if (a0->op_type == OP_GVSV
                     && fe->fn->iter_is_defgv && fe->iter_elem_var >= 0
                     && cGVOPx_gv(a0) == PL_defgv) {
                invocant_padix = 0;
                ok_inv = TRUE;
            }
        }
        if (ok_inv) {
            SV *meth_sv = cMETHOPx_meth(dispatch_op);
            if (is_class_method) {
                stash = meth_sv ? gv_stashsv(class_sv, 0) : NULL;
            }
            else {
                stash = meth_sv ? fe_sample_monomorphic_stash(aTHX_ fe, invocant_padix) : NULL;
            }
            if (stash && meth_sv) {
                const char *pname = HvNAME(stash);
                STRLEN plen       = pname ? HvNAMELEN(stash) : 0;
                struct mro_meta *meta = HvMROMETA(stash);
                if (pname && plen > 0 && plen < sizeof(cg.pkg_name) && meta) {
                    GV *mgv = gv_fetchmethod_sv_flags(stash, meth_sv, 0);
                    if (mgv && isGV(mgv) && GvCV(mgv)) {
                        cv = GvCV(mgv);
                        is_method = TRUE;
                        cg.kind      = JIT_CGUARD_METHOD;
                        cg.cv        = cv;
                        cg.cv_root   = CvROOT(cv);
                        cg.stash     = stash;
                        memcpy(cg.pkg_name, pname, plen);
                        cg.pkg_name[plen] = '\0';
                        cg.pkg_len   = plen;
                        cg.pkg_utf8  = HvNAMEUTF8(stash) ? 1 : 0;
                        cg.pkg_gen   = meta->pkg_gen;
                        cg.cache_gen = meta->cache_gen;
                        cg.sub_gen   = PL_sub_generation;
                        have_cv      = TRUE;
                    }
                }
            }
        }
    }

    /* Extract compile-time const PV keys for `%args`-style calls: Class->new(k1 => v1, ...) */
    if (have_cv && arg_cnt >= 1 && ((arg_cnt - 1) & 1) == 0
        && (arg_cnt - 1) <= JIT_ANON_MAX_ITEMS) {
        int idx = 0;
        bool all_const_keys = TRUE;
        for (k = OpSIBLING(arg0); k && k != last_k; k = OpSIBLING(k), idx++) {
            if ((idx & 1) == 0) {
                OP *kop = k;
                SV *ksv;
                while (kop && kop->op_type == OP_NULL && (kop->op_flags & OPf_KIDS)) {
                    kop = cUNOPx(kop)->op_first;
                }
                if (!kop || kop->op_type != OP_CONST) {
                    all_const_keys = FALSE;
                    break;
                }
                ksv = cSVOPx_sv(kop);
                if (!ksv || !SvPOK(ksv) || SvGMAGICAL(ksv)) {
                    all_const_keys = FALSE;
                    break;
                }
                call_keys[idx / 2] = ksv;
            }
            else {
                /* Reject list-producing / empty-list value siblings (e.g. `a => ()`, `b => (1, 2)`) */
                OPCODE vt = k->op_type;
                if (vt == OP_STUB || vt == OP_LIST || vt == OP_PUSHMARK
                    || vt == OP_PADAV || vt == OP_RV2AV || vt == OP_PADHV || vt == OP_RV2HV
                    || (vt == OP_NULL
                        && (k->op_targ == OP_LIST || k->op_targ == OP_PUSHMARK
                            || k->op_targ == OP_STUB))) {
                    all_const_keys = FALSE;
                    break;
                }
            }
        }
        if (all_const_keys) {
            have_const_kv_args = TRUE;
            n_call_pairs       = (U8)((arg_cnt - 1) / 2);
        }
    }

    /* Tier 1a: pure hash-object constructor inlining (elides %args HV + call frame) */
    if (have_cv && !(entersub_op->op_flags & OPf_MOD)
        && fe_validate_ctor_callee(aTHX_ cv, (U8)arg_cnt, is_class_method,
                                   have_const_kv_args, call_keys, n_call_pairs, &ic.ctor)) {
        gidx = fe_add_call_guard(fe, &cg);
        if (gidx >= 0) {
            ic.pushmark_op           = pushmark_op;
            ic.dispatch_op           = dispatch_op;
            ic.entersub_op           = entersub_op;
            ic.is_method             = is_method;
            ic.is_class_method       = is_class_method;
            ic.argc                  = (U8)arg_cnt;
            ic.callee_cv             = cv;
            ic.expected_stash        = stash;
            ic.guard_idx             = (U16)gidx;
            ic.plan.returns_val      = TRUE;
            ic.plan.ret_type         = JT_SV;
            ic.plan.ret_param_idx    = -1;
            fe->inline_calls[fe->num_inline_calls++] = ic;
            return TRUE;
        }
    }

    /* Tier 1b (inline leaf) and Tier 2 (direct sub-JIT) when arg_cnt <= JIT_MAX_INLINE_ARGS */
    if (have_cv && arg_cnt <= JIT_MAX_INLINE_ARGS) {
        if (fe_validate_pure_leaf_callee(aTHX_ cv, (U8)arg_cnt, is_method, is_class_method, &ic.plan)) {
            if ((entersub_op->op_flags & OPf_WANT) == OPf_WANT_VOID || ic.plan.returns_val) {
                U16 li;
                bool lex_ok = TRUE;
                for (li = 0; li < ic.plan.n_lex; li++) {
                    I32 v_idx = fe_find_or_add_ext_var(aTHX_ fe, ic.plan.lex[li].sv,
                                                       ic.plan.lex[li].flags,
                                                       ic.plan.lex[li].force_sv);
                    if (v_idx < 0) {
                        lex_ok = FALSE;
                        break;
                    }
                    ic.plan.lex[li].caller_var_idx = (U16)v_idx;
                }
                if (lex_ok) {
                    gidx = fe_add_call_guard(fe, &cg);
                    if (gidx >= 0) {
                        ic.pushmark_op     = pushmark_op;
                        ic.dispatch_op     = dispatch_op;
                        ic.entersub_op     = entersub_op;
                        ic.is_method       = is_method;
                        ic.is_class_method = is_class_method;
                        ic.argc            = (U8)arg_cnt;
                        ic.callee_cv       = cv;
                        ic.expected_stash  = stash;
                        ic.guard_idx       = (U16)gidx;
                        fe->inline_calls[fe->num_inline_calls++] = ic;
                        return TRUE;
                    }
                }
            }
        }

        if (!is_class_method) {
            /* Tier 2: direct loop-to-sub-JIT call if callee is already sub-JIT compiled */
            JitRegion *sub_reg = jit_runtime_lookup_sub_region(aTHX_ cv);
            if (sub_reg && sub_reg->sub_inner_fn && sub_reg->sub_alive
                && sub_reg->sub_argc <= JIT_SUB_CALL_MAX_ARGS
                && (sub_reg->sub_ret_type == JT_I64
                    || sub_reg->sub_ret_type == JT_F64
                    || sub_reg->sub_ret_type == JT_SV
                    || sub_reg->sub_ret_type == JT_BOOL)) {
                bool argc_ok = (sub_reg->sub_flags & JIT_SUB_VARIADIC)
                               ? (arg_cnt >= (int)sub_reg->sub_min_argc && arg_cnt <= (int)sub_reg->sub_argc)
                               : (arg_cnt == (int)sub_reg->sub_argc);
                if (argc_ok) {
                    gidx = fe_add_call_guard(fe, &cg);
                    if (gidx >= 0) {
                        memset(&ic, 0, sizeof(ic));
                        ic.pushmark_op           = pushmark_op;
                        ic.dispatch_op           = dispatch_op;
                        ic.entersub_op           = entersub_op;
                        ic.is_method             = is_method;
                        ic.is_sub_jit            = TRUE;
                        ic.argc                  = (U8)arg_cnt;
                        ic.callee_cv             = cv;
                        ic.expected_stash        = stash;
                        ic.guard_idx             = (U16)gidx;
                        ic.sub_reg               = sub_reg;
                        ic.plan.returns_val      = TRUE;
                        ic.plan.ret_type         = (JitType)sub_reg->sub_ret_type;
                        ic.plan.ret_param_idx    = -1;
                        ic.plan.has_sv_mem_write = (sub_reg->sub_flags & JIT_SUB_HAS_MEM_WRITE) ? TRUE : FALSE;
                        fe->inline_calls[fe->num_inline_calls++] = ic;
                        return TRUE;
                    }
                }
            }
        }
    }

    /* Tier 3: general Perl call-out (JIR_CALL_PERL) for Pattern A/B/C loops */
    {
        U8 want = (entersub_op->op_flags & OPf_WANT);
        SV *disp_sv = NULL;
        bool meth_flag = (dispatch_op->op_type == OP_METHOD_NAMED) ? TRUE : FALSE;
        bool is_push_list = (want == OPf_WANT_LIST
                             && entersub_op->op_next
                             && entersub_op->op_next->op_type == OP_PUSH
                             && fe_find_push_site_by_push(fe, entersub_op->op_next) != NULL);
        if (fe->fn->kind == JIT_LOOP_PATTERN_LIST
            || (entersub_op->op_flags & OPf_MOD)
            || (want != OPf_WANT_VOID && want != OPf_WANT_SCALAR && !is_push_list)) {
            return FALSE;
        }
        if (meth_flag) {
            if (arg_cnt < 1) return FALSE;
            disp_sv = cMETHOPx_meth(dispatch_op);
            if (!disp_sv || !SvPOK(disp_sv)) return FALSE;
        }
        else {
            disp_sv = (SV *)cGVOPx_gv(dispatch_op);
            if (!disp_sv
                || (!isGV(disp_sv) && !(SvROK(disp_sv) && SvTYPE(SvRV(disp_sv)) == SVt_PVCV))) {
                return FALSE;
            }
        }
        memset(&ic, 0, sizeof(ic));
        ic.pushmark_op           = pushmark_op;
        ic.dispatch_op           = dispatch_op;
        ic.entersub_op           = entersub_op;
        ic.is_method             = meth_flag;
        ic.is_perl_call          = TRUE;
        ic.argc                  = (U8)arg_cnt;
        ic.perl_dispatch_sv      = disp_sv;
        if (!meth_flag && arg_cnt <= JIT_STATEFUL_MAX_ARGS && have_cv && cv) {
            OP *fop = jit_cv_first_op(cv);
            if (fop) {
                ic.perl_callee_first_op = fop;
                ic.perl_callee_cv       = cv;
            }
        }
        ic.plan.returns_val      = TRUE;
        ic.plan.ret_type         = JT_SV;
        ic.plan.ret_param_idx    = -1;
        ic.plan.has_sv_mem_write = TRUE;
        fe->inline_calls[fe->num_inline_calls++] = ic;
        return TRUE;
    }
}


static bool
fe_lower_callee_span(pTHX_ FeCtx *fe, U16 bb_id, const FeInlineCall *ic,
                     const OpStackEntry *args, I32 *cur_vals,
                     I32 cur_call_snap, bool callee_f64,
                     OP *const *ops, U16 num_ops,
                     OpStackEntry *out_res, bool *out_has_res)
{
    OpStackEntry cstk[16];
    int csp = 0;
    U16 ci;
    bool callee_ok = TRUE;

    memset(cstk, 0, sizeof(cstk));

    for (ci = 0; ci < num_ops && callee_ok; ci++) {
        OP *cop_op = ops[ci];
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
            cstk[csp].val_id      = cid;
            cstk[csp].type        = ctype;
            cstk[csp].is_pad_lval = FALSE;
            cstk[csp].is_sv_lval  = FALSE;
            cstk[csp].padix       = 0;
            csp++;
            break;
        }
        case OP_PADSV: {
            I32 pidx = fe_callee_param_index(&ic->plan, cop_op->op_targ);
            if (csp >= 16) { callee_ok = FALSE; break; }
            if (pidx >= 0) {
                cstk[csp] = args[pidx];
                cstk[csp].is_pad_lval = FALSE;
                cstk[csp].is_sv_lval  = FALSE;
                cstk[csp].padix       = 0;
                csp++;
            }
            else {
                I32 fix = fe_callee_field_index(&ic->plan, cop_op->op_targ);
                if (fix >= 0) {
                    I32 fld;
                    if (!ic->is_method || args[0].type != JT_SV) {
                        callee_ok = FALSE;
                        break;
                    }
                    fld = jit_ir_emit(fe->fn, bb_id, JIR_OBJ_FIELD, JT_SV,
                                      args[0].val_id, JIT_VAL_NONE);
                    if (fld < 0) { callee_ok = FALSE; break; }
                    fe->fn->insns[fld].imm_ptr = (void *)ic->expected_stash;
                    fe->fn->insns[fld].imm_u32 = (U32)fix;
                    fe->fn->insns[fld].snap_id = cur_call_snap;
                    cstk[csp].val_id      = fld;
                    cstk[csp].type        = JT_SV;
                    cstk[csp].is_pad_lval = FALSE;
                    cstk[csp].is_sv_lval  = FALSE;
                    cstk[csp].padix       = 0;
                    csp++;
                }
                else {
                    I32 lidx = fe_callee_lex_index(&ic->plan, cop_op->op_targ);
                    U16 v_idx;
                    if (lidx < 0) { callee_ok = FALSE; break; }
                    v_idx = ic->plan.lex[lidx].caller_var_idx;
                    if (v_idx >= fe->fn->num_vars || cur_vals[v_idx] < 0) {
                        callee_ok = FALSE;
                        break;
                    }
                    cstk[csp].val_id      = cur_vals[v_idx];
                    cstk[csp].type        = fe->fn->vars[v_idx].loop_type;
                    cstk[csp].is_pad_lval = (cop_op->op_flags & OPf_MOD) ? TRUE : FALSE;
                    cstk[csp].is_sv_lval  = FALSE;
                    cstk[csp].padix       = (PADOFFSET)v_idx;
                    csp++;
                }
            }
            break;
        }
        case OP_UNDEF: {
            I32 lidx = fe_callee_lex_index(&ic->plan, cop_op->op_targ);
            U16 v_idx;
            I32 st_id;
            if (lidx < 0) { callee_ok = FALSE; break; }
            v_idx = ic->plan.lex[lidx].caller_var_idx;
            if (v_idx >= fe->fn->num_vars || cur_vals[v_idx] < 0
                || fe->fn->vars[v_idx].loop_type != JT_SV) {
                callee_ok = FALSE;
                break;
            }
            st_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SET_UNDEF, JT_VOID,
                                cur_vals[v_idx], JIT_VAL_NONE);
            if (st_id < 0) { callee_ok = FALSE; break; }
            fe->fn->insns[st_id].snap_id = cur_call_snap;
            if ((cop_op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                if (csp >= 16) { callee_ok = FALSE; break; }
                cstk[csp].val_id      = cur_vals[v_idx];
                cstk[csp].type        = JT_SV;
                cstk[csp].is_pad_lval = FALSE;
                cstk[csp].is_sv_lval  = FALSE;
                cstk[csp].padix       = 0;
                csp++;
            }
            break;
        }
        case OP_PREINC: case OP_PREDEC:
        case OP_POSTINC: case OP_POSTDEC:
        case OP_I_PREINC: case OP_I_PREDEC:
        case OP_I_POSTINC: case OP_I_POSTDEC: {
            bool is_int  = (ct_op == OP_I_PREINC || ct_op == OP_I_PREDEC
                            || ct_op == OP_I_POSTINC || ct_op == OP_I_POSTDEC);
            bool is_inc  = (ct_op == OP_PREINC || ct_op == OP_POSTINC
                            || ct_op == OP_I_PREINC || ct_op == OP_I_POSTINC);
            bool is_post = (ct_op == OP_POSTINC || ct_op == OP_POSTDEC
                            || ct_op == OP_I_POSTINC || ct_op == OP_I_POSTDEC);
            OpStackEntry x;
            U16 v_idx;
            I32 one, res_id;
            JitIrOp ir_op;
            if (csp < 1 || !cstk[csp - 1].is_pad_lval) { callee_ok = FALSE; break; }
            x     = cstk[csp - 1];
            v_idx = (U16)x.padix;
            if (v_idx >= fe->fn->num_vars) { callee_ok = FALSE; break; }
            if (is_int) {
                if (x.type != JT_I64) { callee_ok = FALSE; break; }
                one   = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                ir_op = is_inc ? JIR_ADD_I64_WRAP : JIR_SUB_I64_WRAP;
            }
            else if (x.type == JT_I64) {
                one   = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                ir_op = is_inc ? JIR_ADD_I64_OVF : JIR_SUB_I64_OVF;
            }
            else if (x.type == JT_F64) {
                one   = jit_ir_emit_const_f64(fe->fn, bb_id, 1.0);
                ir_op = is_inc ? JIR_ADD_F64 : JIR_SUB_F64;
            }
            else {
                callee_ok = FALSE;
                break;
            }
            res_id = jit_ir_emit(fe->fn, bb_id, ir_op, x.type, x.val_id, one);
            if (one < 0 || res_id < 0) { callee_ok = FALSE; break; }
            if (ir_op == JIR_ADD_I64_OVF || ir_op == JIR_SUB_I64_OVF) {
                fe->fn->insns[res_id].snap_id = cur_call_snap;
            }
            cur_vals[v_idx] = res_id;
            if ((cop_op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                cstk[csp - 1].val_id      = is_post ? x.val_id : res_id;
                cstk[csp - 1].type        = x.type;
                cstk[csp - 1].is_pad_lval = FALSE;
                cstk[csp - 1].is_sv_lval  = FALSE;
                cstk[csp - 1].padix       = 0;
            }
            else {
                csp--;
            }
            break;
        }
        case OP_SUBSTR:
        case OP_SUBSTR_LEFT: {
            int argc = fe_listop_argc(cop_op);
            I32 off_id, len_id = JIT_VAL_NONE, res_id;
            SV *targ_sv = PL_curpad[cop_op->op_targ];
            if (!targ_sv || csp < argc || (argc != 2 && argc != 3)
                || cstk[csp - argc].type != JT_SV) {
                callee_ok = FALSE;
                break;
            }
            if (ct_op == OP_SUBSTR_LEFT) {
                off_id = jit_ir_emit_const_i64(fe->fn, bb_id, 0);
                if (off_id < 0) { callee_ok = FALSE; break; }
                if (cstk[csp - 1].type == JT_I64) {
                    len_id = cstk[csp - 1].val_id;
                }
                else if (cstk[csp - 1].type == JT_SV) {
                    len_id = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV, JT_I64,
                                         cstk[csp - 1].val_id, JIT_VAL_NONE);
                    if (len_id < 0) { callee_ok = FALSE; break; }
                    fe->fn->insns[len_id].snap_id = cur_call_snap;
                }
                else {
                    callee_ok = FALSE;
                    break;
                }
            }
            else {
                if (cstk[csp - argc + 1].type == JT_I64) {
                    off_id = cstk[csp - argc + 1].val_id;
                }
                else if (cstk[csp - argc + 1].type == JT_SV) {
                    off_id = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV, JT_I64,
                                         cstk[csp - argc + 1].val_id, JIT_VAL_NONE);
                    if (off_id < 0) { callee_ok = FALSE; break; }
                    fe->fn->insns[off_id].snap_id = cur_call_snap;
                }
                else {
                    callee_ok = FALSE;
                    break;
                }
                if (argc == 3) {
                    if (cstk[csp - 1].type == JT_I64) {
                        len_id = cstk[csp - 1].val_id;
                    }
                    else if (cstk[csp - 1].type == JT_SV) {
                        len_id = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV, JT_I64,
                                             cstk[csp - 1].val_id, JIT_VAL_NONE);
                        if (len_id < 0) { callee_ok = FALSE; break; }
                        fe->fn->insns[len_id].snap_id = cur_call_snap;
                    }
                    else {
                        callee_ok = FALSE;
                        break;
                    }
                }
            }
            res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SUBSTR, JT_SV,
                                 cstk[csp - argc].val_id, off_id);
            if (res_id < 0) { callee_ok = FALSE; break; }
            fe->fn->insns[res_id].op3     = len_id;
            fe->fn->insns[res_id].imm_u32 = 0;
            fe->fn->insns[res_id].imm_ptr = (void *)targ_sv;
            fe->fn->insns[res_id].imm_u8  = 1; /* allocate dedicated per-site scratch SV (P0-5) */
            fe->fn->insns[res_id].snap_id = cur_call_snap;
            csp -= argc;
            cstk[csp].val_id      = res_id;
            cstk[csp].type        = JT_SV;
            cstk[csp].is_pad_lval = FALSE;
            cstk[csp].is_sv_lval  = FALSE;
            cstk[csp].padix       = 0;
            csp++;
            break;
        }
        case OP_SASSIGN: {
            OpStackEntry rhs, lhs;
            U16 v_idx;
            JitType vt;
            I32 out_val = JIT_VAL_NONE;
            if (csp < 2 || !cstk[csp - 1].is_pad_lval) { callee_ok = FALSE; break; }
            rhs   = cstk[csp - 2];
            lhs   = cstk[csp - 1];
            v_idx = (U16)lhs.padix;
            if (v_idx >= fe->fn->num_vars) { callee_ok = FALSE; break; }
            vt = fe->fn->vars[v_idx].loop_type;
            if (vt == JT_SV) {
                bool can_fuse_sub = FALSE;
                if (rhs.type != JT_SV || cur_vals[v_idx] < 0) { callee_ok = FALSE; break; }
                if (rhs.val_id >= 0
                    && rhs.val_id == (I32)fe->fn->num_insns - 1
                    && fe->fn->insns[rhs.val_id].op == JIR_SV_SUBSTR
                    && fe->fn->insns[rhs.val_id].imm_u8 == 1
                    && fe->fn->insns[rhs.val_id].bb_id == bb_id
                    && !(fe->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL)) {
                    int ci;
                    can_fuse_sub = TRUE;
                    for (ci = 0; ci < csp - 2; ci++) {
                        if (cstk[ci].val_id == rhs.val_id) {
                            can_fuse_sub = FALSE;
                            break;
                        }
                    }
                }
                if (can_fuse_sub) {
                    JitIns *sub_ins = &fe->fn->insns[rhs.val_id];
                    sub_ins->imm_u8  = 2;
                    sub_ins->imm_ptr = (fe->fn->vars[v_idx].flags & JIT_VAR_EXTERNAL_SV)
                                       ? (void *)fe->fn->vars[v_idx].ext_sv : NULL;
                    sub_ins->imm_u32 = (fe->fn->vars[v_idx].flags & JIT_VAR_EXTERNAL_SV)
                                       ? 0 : (U32)fe->fn->vars[v_idx].padix;
                    out_val = cur_vals[v_idx];
                }
                else {
                    I32 st_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_STORE_SV, JT_VOID,
                                            cur_vals[v_idx], rhs.val_id);
                    if (st_id < 0) { callee_ok = FALSE; break; }
                    fe->fn->insns[st_id].snap_id = cur_call_snap;
                    out_val = cur_vals[v_idx];
                }
            }
            else if (vt == JT_F64) {
                I32 rv = rhs.val_id;
                JitType rt = rhs.type;
                if (rt == JT_SV) {
                    rv = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_NV, JT_F64, rv, JIT_VAL_NONE);
                    if (rv < 0) { callee_ok = FALSE; break; }
                    fe->fn->insns[rv].snap_id = cur_call_snap;
                    rt = JT_F64;
                }
                else if (rt == JT_I64) {
                    rv = fe_ensure_f64(fe, bb_id, rv, &rt);
                    if (rv < 0) { callee_ok = FALSE; break; }
                }
                else if (rt != JT_F64) {
                    callee_ok = FALSE;
                    break;
                }
                cur_vals[v_idx] = rv;
                out_val = rv;
            }
            else if (vt == JT_I64) {
                I32 rv = rhs.val_id;
                if (rhs.type == JT_SV) {
                    rv = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV, JT_I64, rv, JIT_VAL_NONE);
                    if (rv < 0) { callee_ok = FALSE; break; }
                    fe->fn->insns[rv].snap_id = cur_call_snap;
                }
                else if (rhs.type != JT_I64) {
                    callee_ok = FALSE;
                    break;
                }
                cur_vals[v_idx] = rv;
                out_val = rv;
            }
            else {
                callee_ok = FALSE;
                break;
            }
            csp -= 2;
            if ((cop_op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                cstk[csp].val_id      = out_val;
                cstk[csp].type        = vt;
                cstk[csp].is_pad_lval = FALSE;
                cstk[csp].is_sv_lval  = FALSE;
                cstk[csp].padix       = 0;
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
            bool is_ic = (ct_op == OP_I_LT || ct_op == OP_I_LE || ct_op == OP_I_GT
                          || ct_op == OP_I_GE || ct_op == OP_I_EQ || ct_op == OP_I_NE);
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
            if (ct_op == OP_LENGTH && (cop_op->op_private & OPpTRUEBOOL)) {
                I32 z = jit_ir_emit_const_i64(fe->fn, bb_id, 0);
                if (z < 0) { callee_ok = FALSE; break; }
                res_id = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, JCMP_NE, res_id, z);
                if (res_id < 0) { callee_ok = FALSE; break; }
                cstk[csp - 1].val_id = res_id;
                cstk[csp - 1].type   = JT_BOOL;
            }
            else {
                cstk[csp - 1].val_id = res_id;
                cstk[csp - 1].type   = JT_I64;
            }
            break;
        }
        case OP_DOR: {
            OP *rhs = cLOGOPx(cop_op)->op_other;
            if (csp < 1 || !rhs) { callee_ok = FALSE; break; }
            if (cstk[csp - 1].type == JT_SV) {
                I32 res_id = JIT_VAL_NONE;
                JitType res_t = JT_SV;
                if (rhs->op_type == OP_CONST) {
                    SV *csv = cSVOPx_sv(rhs);
                    I32 csv_id = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV,
                                             JIT_VAL_NONE, JIT_VAL_NONE);
                    if (!csv || csv_id < 0) { callee_ok = FALSE; break; }
                    fe->fn->insns[csv_id].imm_ptr = (void *)csv;
                    res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SELECT_DEFINED, JT_SV,
                                         cstk[csp - 1].val_id, csv_id);
                    res_t = JT_SV;
                }
                else if (rhs->op_type == OP_PADSV) {
                    I32 pidx = fe_callee_param_index(&ic->plan, rhs->op_targ);
                    if (pidx < 0) { callee_ok = FALSE; break; }
                    if (args[pidx].type == JT_SV) {
                        res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SELECT_DEFINED, JT_SV,
                                             cstk[csp - 1].val_id, args[pidx].val_id);
                        res_t = JT_SV;
                    }
                    else if (args[pidx].type == JT_I64) {
                        res_id = jit_ir_emit(fe->fn, bb_id, JIR_SELECT_DEFINED_IV, JT_I64,
                                             cstk[csp - 1].val_id, args[pidx].val_id);
                        res_t = JT_I64;
                    }
                    else if (args[pidx].type == JT_F64) {
                        res_id = jit_ir_emit(fe->fn, bb_id, JIR_SELECT_DEFINED_NV, JT_F64,
                                             cstk[csp - 1].val_id, args[pidx].val_id);
                        res_t = JT_F64;
                    }
                    else { callee_ok = FALSE; break; }
                }
                else { callee_ok = FALSE; break; }
                if (res_id < 0) { callee_ok = FALSE; break; }
                fe->fn->insns[res_id].snap_id = cur_call_snap;
                cstk[csp - 1].val_id = res_id;
                cstk[csp - 1].type   = res_t;
            }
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
    if (!callee_ok) {
        return FALSE;
    }

    if (out_has_res) {
        *out_has_res = (csp >= 1) ? TRUE : FALSE;
    }
    if (csp >= 1 && out_res) {
        out_res->val_id      = cstk[csp - 1].val_id;
        out_res->type        = cstk[csp - 1].type;
        out_res->is_pad_lval = FALSE;
        out_res->is_sv_lval  = FALSE;
        out_res->padix       = 0;
    }
    return TRUE;
}

static bool
fe_lower_inline_ctor(pTHX_ FeCtx *fe, U16 bb_id, const FeInlineCall *ic,
                     const OpStackEntry *args, I32 cur_call_snap,
                     OpStackEntry *out_res, bool *out_has_res)
{
    const FeCtorPlan *ctor = &ic->ctor;
    U16 site_idx;
    JitAnonSite *as;
    U8 fi, ai;
    U32 used_arg_mask = 0;
    I32 aid;

    if (fe->fn->num_anon_sites >= JIT_MAX_ANON_SITES
        || ctor->nfields > (JIT_ANON_MAX_ITEMS / 2)) {
        return FALSE;
    }
    site_idx = fe->fn->num_anon_sites++;
    as = &fe->fn->anon_sites[site_idx];
    memset(as, 0, sizeof(*as));
    as->is_hash     = 1;
    as->nitems      = (U8)(ctor->nfields * 2);
    as->bless_stash = ctor->bless_with_class ? ic->expected_stash : NULL;

    for (fi = 0; fi < ctor->nfields; fi++) {
        const FeCtorField *f = &ctor->fields[fi];
        I32 val_id = JIT_VAL_NONE;
        JitType vt = JT_VOID;

        if (f->kind == CTOR_VAL_CONST) {
            I64 iv = 0;
            double nv = 0.0;
            if (!fe_const_type(aTHX_ f->const_op, &vt, &iv, &nv)) {
                return FALSE;
            }
            if (vt == JT_I64)      val_id = jit_ir_emit_const_i64(fe->fn, bb_id, iv);
            else if (vt == JT_F64) val_id = jit_ir_emit_const_f64(fe->fn, bb_id, nv);
            else {
                val_id = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV, JIT_VAL_NONE, JIT_VAL_NONE);
                if (val_id >= 0) fe->fn->insns[val_id].imm_ptr = (void *)cSVOPx_sv(f->const_op);
            }
            if (val_id < 0) return FALSE;
        }
        else if (f->kind == CTOR_VAL_ARG_HASH && f->arg_idx < 0) {
            /* Key omitted at call site -> $args{k} is guaranteed undef */
            if (f->has_dor && f->dor_rhs_op) {
                if (f->dor_rhs_op->op_type == OP_CONST) {
                    I64 iv = 0;
                    double nv = 0.0;
                    if (!fe_const_type(aTHX_ f->dor_rhs_op, &vt, &iv, &nv)) {
                        return FALSE;
                    }
                    if (vt == JT_I64)      val_id = jit_ir_emit_const_i64(fe->fn, bb_id, iv);
                    else if (vt == JT_F64) val_id = jit_ir_emit_const_f64(fe->fn, bb_id, nv);
                    else {
                        val_id = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV, JIT_VAL_NONE, JIT_VAL_NONE);
                        if (val_id >= 0) fe->fn->insns[val_id].imm_ptr = (void *)cSVOPx_sv(f->dor_rhs_op);
                    }
                    if (val_id < 0) return FALSE;
                }
                else if (f->dor_param_idx >= 0 && f->dor_param_idx < (I8)ic->argc) {
                    val_id = args[f->dor_param_idx].val_id;
                    vt     = args[f->dor_param_idx].type;
                    if (f->dor_param_idx < 32) used_arg_mask |= (1U << f->dor_param_idx);
                }
                else {
                    return FALSE;
                }
            }
            else {
                val_id = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV, JIT_VAL_NONE, JIT_VAL_NONE);
                if (val_id < 0) return FALSE;
                fe->fn->insns[val_id].imm_ptr = (void *)&PL_sv_undef;
                vt = JT_SV;
            }
        }
        else {
            if (f->arg_idx < 0 || f->arg_idx >= (I8)ic->argc) {
                return FALSE;
            }
            if (f->arg_idx < 32) used_arg_mask |= (1U << f->arg_idx);
            val_id = args[f->arg_idx].val_id;
            vt     = args[f->arg_idx].type;
            if (f->has_dor && f->dor_rhs_op && vt == JT_SV) {
                I32 sel_id = JIT_VAL_NONE;
                JitType sel_t = JT_SV;
                if (f->dor_rhs_op->op_type == OP_CONST) {
                    SV *dsv = cSVOPx_sv(f->dor_rhs_op);
                    I32 dsv_id = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV,
                                             JIT_VAL_NONE, JIT_VAL_NONE);
                    if (!dsv || dsv_id < 0) return FALSE;
                    fe->fn->insns[dsv_id].imm_ptr = (void *)dsv;
                    sel_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SELECT_DEFINED, JT_SV,
                                         val_id, dsv_id);
                    sel_t = JT_SV;
                }
                else if (f->dor_param_idx >= 0 && f->dor_param_idx < (I8)ic->argc) {
                    OpStackEntry darg = args[f->dor_param_idx];
                    if (f->dor_param_idx < 32) used_arg_mask |= (1U << f->dor_param_idx);
                    if (darg.type == JT_SV) {
                        sel_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SELECT_DEFINED, JT_SV,
                                             val_id, darg.val_id);
                        sel_t = JT_SV;
                    }
                    else if (darg.type == JT_I64) {
                        sel_id = jit_ir_emit(fe->fn, bb_id, JIR_SELECT_DEFINED_IV, JT_I64,
                                             val_id, darg.val_id);
                        sel_t = JT_I64;
                    }
                    else if (darg.type == JT_F64) {
                        sel_id = jit_ir_emit(fe->fn, bb_id, JIR_SELECT_DEFINED_NV, JT_F64,
                                             val_id, darg.val_id);
                        sel_t = JT_F64;
                    }
                    else {
                        return FALSE;
                    }
                }
                else {
                    return FALSE;
                }
                if (sel_id < 0) return FALSE;
                fe->fn->insns[sel_id].snap_id = cur_call_snap;
                val_id = sel_id;
                vt     = sel_t;
            }
            /* Note: if vt is JT_I64 / JT_F64 / JT_BOOL, it is always defined,
             * so `// default` folds statically to `val_id`. */
        }

        if (vt != JT_I64 && vt != JT_F64 && vt != JT_BOOL && vt != JT_SV) {
            return FALSE;
        }
        as->const_keys[fi]       = f->out_key;
        as->item_vals[fi * 2]    = JIT_VAL_NONE;
        as->item_types[fi * 2]   = JT_SV;
        as->item_vals[fi * 2 + 1]  = val_id;
        as->item_types[fi * 2 + 1] = (U8)vt;
    }

    /* Guard any skipped/overwritten JT_SV args (e.g. extra/duplicate %args keys)
     * against get-magic so tied FETCH is never silently dropped. */
    for (ai = 1; ai < ic->argc && ai < 32; ai++) {
        if ((used_arg_mask & (1U << ai)) == 0 && args[ai].type == JT_SV
            && args[ai].val_id >= 0
            && fe->fn->insns[args[ai].val_id].op != JIR_CONST_SV) {
            I32 g = jit_ir_emit(fe->fn, bb_id, JIR_SV_DEFINED, JT_BOOL,
                                args[ai].val_id, JIT_VAL_NONE);
            if (g < 0) return FALSE;
            fe->fn->insns[g].snap_id = cur_call_snap;
        }
    }

    aid = jit_ir_emit(fe->fn, bb_id, JIR_ANONHASH, JT_SV, JIT_VAL_NONE, JIT_VAL_NONE);
    if (aid < 0) return FALSE;
    fe->fn->insns[aid].imm_u32 = site_idx;
    fe->fn->insns[aid].snap_id = cur_call_snap;

    if (out_has_res) *out_has_res = TRUE;
    if (out_res) {
        out_res->val_id      = aid;
        out_res->type        = JT_SV;
        out_res->is_pad_lval = FALSE;
        out_res->is_sv_lval  = FALSE;
        out_res->padix       = 0;
    }
    return TRUE;
}

bool
fe_lower_inline_callee(pTHX_ FeCtx *fe, U16 *io_bb_id, const FeInlineCall *ic,
                       const OpStackEntry *args, I32 *cur_vals,
                       I32 cur_call_snap,
                       OpStackEntry *out_res, bool *out_has_res)
{
    U16 bb_id = *io_bb_id;
    U8 a_i;
    bool callee_f64;
    SV **saved_curpad;
    bool ok;

    if (ic->ctor.is_ctor) {
        saved_curpad = PL_curpad;
        if (CvPADLIST(ic->callee_cv) && PadlistMAX(CvPADLIST(ic->callee_cv)) >= 1) {
            PL_curpad = PadARRAY(PadlistARRAY(CvPADLIST(ic->callee_cv))[1]);
        }
        ok = fe_lower_inline_ctor(aTHX_ fe, bb_id, ic, args, cur_call_snap,
                                  out_res, out_has_res);
        PL_curpad = saved_curpad;
        return ok;
    }

    if (ic->is_method && !ic->is_class_method) {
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

    saved_curpad = PL_curpad;
    if (CvPADLIST(ic->callee_cv) && PadlistMAX(CvPADLIST(ic->callee_cv)) >= 1) {
        PL_curpad = PadARRAY(PadlistARRAY(CvPADLIST(ic->callee_cv))[1]);
    }

    if (!ic->plan.is_branching) {
        ok = fe_lower_callee_span(aTHX_ fe, bb_id, ic, args, cur_vals, cur_call_snap, callee_f64,
                                  ic->plan.ops, ic->plan.num_ops, out_res, out_has_res);
        PL_curpad = saved_curpad;
        return ok;
    }

    /* Branching callee: split caller block into then_bb / else_bb -> merge_bb with PHIs */
    {
        OpStackEntry cond_r, then_r, else_r;
        I32 then_vals[JIT_MAX_VARS], else_vals[JIT_MAX_VARS];
        bool has_c = FALSE, has_t = FALSE, has_e = FALSE;
        I32 bval, t_bb, e_bb, m_bb, phi_id;
        JitType res_t;
        U16 v;

        if (!fe_lower_callee_span(aTHX_ fe, bb_id, ic, args, cur_vals, cur_call_snap, callee_f64,
                                  ic->plan.cond_ops, ic->plan.num_cond_ops, &cond_r, &has_c)
            || !has_c) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        if (cond_r.type == JT_SV) {
            bval = jit_ir_emit(fe->fn, bb_id, JIR_SV_TRUTHY, JT_BOOL,
                               cond_r.val_id, JIT_VAL_NONE);
            if (bval >= 0) fe->fn->insns[bval].snap_id = cur_call_snap;
        }
        else {
            bval = fe_to_bool(fe, bb_id, cond_r.val_id, cond_r.type);
        }
        t_bb = jit_ir_new_block(fe->fn, FALSE);
        e_bb = jit_ir_new_block(fe->fn, FALSE);
        m_bb = jit_ir_new_block(fe->fn, FALSE);
        if (bval < 0 || t_bb < 0 || e_bb < 0 || m_bb < 0) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        if (!jit_ir_emit_br(fe->fn, bb_id, bval,
                            ic->plan.invert_cond ? (U16)e_bb : (U16)t_bb,
                            ic->plan.invert_cond ? (U16)t_bb : (U16)e_bb)) {
            PL_curpad = saved_curpad;
            return FALSE;
        }

        memcpy(then_vals, cur_vals, sizeof(then_vals));
        memcpy(else_vals, cur_vals, sizeof(else_vals));
        if (!fe_lower_callee_span(aTHX_ fe, (U16)t_bb, ic, args, then_vals, cur_call_snap, callee_f64,
                                  ic->plan.then_ops, ic->plan.num_then_ops, &then_r, &has_t)
            || !fe_lower_callee_span(aTHX_ fe, (U16)e_bb, ic, args, else_vals, cur_call_snap, callee_f64,
                                     ic->plan.else_ops, ic->plan.num_else_ops, &else_r, &has_e)
            || !has_t || !has_e) {
            PL_curpad = saved_curpad;
            return FALSE;
        }

        /* Harmonize branch result types before jumping to merge_bb */
        if (then_r.type == JT_F64 || else_r.type == JT_F64) {
            if (then_r.type == JT_SV) {
                if (ic->plan.has_sv_mem_write) { PL_curpad = saved_curpad; return FALSE; }
                then_r.val_id = jit_ir_emit(fe->fn, (U16)t_bb, JIR_UNBOX_NV, JT_F64,
                                            then_r.val_id, JIT_VAL_NONE);
                if (then_r.val_id < 0) { PL_curpad = saved_curpad; return FALSE; }
                fe->fn->insns[then_r.val_id].snap_id = cur_call_snap;
                then_r.type = JT_F64;
            }
            if (else_r.type == JT_SV) {
                if (ic->plan.has_sv_mem_write) { PL_curpad = saved_curpad; return FALSE; }
                else_r.val_id = jit_ir_emit(fe->fn, (U16)e_bb, JIR_UNBOX_NV, JT_F64,
                                            else_r.val_id, JIT_VAL_NONE);
                if (else_r.val_id < 0) { PL_curpad = saved_curpad; return FALSE; }
                fe->fn->insns[else_r.val_id].snap_id = cur_call_snap;
                else_r.type = JT_F64;
            }
            then_r.val_id = fe_ensure_f64(fe, (U16)t_bb, then_r.val_id, &then_r.type);
            else_r.val_id = fe_ensure_f64(fe, (U16)e_bb, else_r.val_id, &else_r.type);
            res_t = JT_F64;
        }
        else if (then_r.type == JT_I64 || else_r.type == JT_I64) {
            if (then_r.type == JT_SV) {
                if (ic->plan.has_sv_mem_write) { PL_curpad = saved_curpad; return FALSE; }
                then_r.val_id = jit_ir_emit(fe->fn, (U16)t_bb, JIR_UNBOX_IV, JT_I64,
                                            then_r.val_id, JIT_VAL_NONE);
                if (then_r.val_id < 0) { PL_curpad = saved_curpad; return FALSE; }
                fe->fn->insns[then_r.val_id].snap_id = cur_call_snap;
                then_r.type = JT_I64;
            }
            if (else_r.type == JT_SV) {
                if (ic->plan.has_sv_mem_write) { PL_curpad = saved_curpad; return FALSE; }
                else_r.val_id = jit_ir_emit(fe->fn, (U16)e_bb, JIR_UNBOX_IV, JT_I64,
                                            else_r.val_id, JIT_VAL_NONE);
                if (else_r.val_id < 0) { PL_curpad = saved_curpad; return FALSE; }
                fe->fn->insns[else_r.val_id].snap_id = cur_call_snap;
                else_r.type = JT_I64;
            }
            res_t = JT_I64;
        }
        else if (then_r.type == else_r.type) {
            res_t = then_r.type;
        }
        else {
            PL_curpad = saved_curpad;
            return FALSE;
        }

        if (then_r.type != res_t || else_r.type != res_t
            || !jit_ir_emit_jmp(fe->fn, (U16)t_bb, (U16)m_bb)
            || !jit_ir_emit_jmp(fe->fn, (U16)e_bb, (U16)m_bb)) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        phi_id = jit_ir_emit_phi(fe->fn, (U16)m_bb, res_t, 2);
        if (phi_id < 0
            || !jit_ir_phi_set_arg(fe->fn, phi_id, 0, (U16)t_bb, then_r.val_id)
            || !jit_ir_phi_set_arg(fe->fn, phi_id, 1, (U16)e_bb, else_r.val_id)) {
            PL_curpad = saved_curpad;
            return FALSE;
        }
        for (v = 0; v < fe->fn->num_vars; v++) {
            if (then_vals[v] == else_vals[v]) {
                cur_vals[v] = then_vals[v];
            }
            else if (then_vals[v] >= 0 && else_vals[v] >= 0
                     && fe->fn->vars[v].loop_type != JT_VOID) {
                I32 v_phi = jit_ir_emit_phi(fe->fn, (U16)m_bb, fe->fn->vars[v].loop_type, 2);
                if (v_phi < 0
                    || !jit_ir_phi_set_arg(fe->fn, v_phi, 0, (U16)t_bb, then_vals[v])
                    || !jit_ir_phi_set_arg(fe->fn, v_phi, 1, (U16)e_bb, else_vals[v])) {
                    PL_curpad = saved_curpad;
                    return FALSE;
                }
                cur_vals[v] = v_phi;
            }
            else {
                PL_curpad = saved_curpad;
                return FALSE;
            }
        }
        PL_curpad = saved_curpad;
        *io_bb_id = (U16)m_bb;
        if (out_has_res) *out_has_res = TRUE;
        if (out_res) {
            out_res->val_id      = phi_id;
            out_res->type        = res_t;
            out_res->is_pad_lval = FALSE;
            out_res->is_sv_lval  = FALSE;
            out_res->padix       = 0;
        }
        return TRUE;
    }
}
