#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"

#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_frontend.h"

#define JIT_FE_MAX_OPS 256

typedef struct {
    I32       val_id;
    JitType   type;
    bool      is_pad_lval;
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

    /* Discovered ops inside loop */
    OP            *ops[JIT_FE_MAX_OPS];
    U16            num_ops;

    /* Leader / block mapping */
    BlockMapEntry  bmap[JIT_MAX_BLOCKS];
    U16            num_bmap;
    U16            preheader_bb;
    U16            header_bb;
    U16            body_bb;
    U16            continue_bb;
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
    for (i = 0; i < fe->fn->num_vars; i++) {
        if (fe->fn->vars[i].padix == padix) {
            return (I32)i;
        }
    }
    return -1;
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
    return FALSE;
}

static bool
fe_recognize_loop_shape(FeCtx *fe, OP *entry_op)
{
    if (!entry_op) {
        return FALSE;
    }
    if (entry_op->op_type == OP_ENTERITER) {
        OP *first_child, *list_op, *mark_op, *lo_op, *hi_op;
        OP *iter_op, *and_op, *leaveloop;

        if (entry_op->op_flags != (OPf_WANT_VOID | OPf_KIDS | OPf_STACKED)) {
            return FALSE;
        }
        if (entry_op->op_private != OPpLVAL_INTRO || entry_op->op_targ == 0) {
            return FALSE;
        }
        first_child = cLISTOPx(entry_op)->op_first;
        if (!first_child || first_child->op_type != OP_NULL) {
            return FALSE;
        }
        list_op = OpSIBLING(first_child);
        if (!list_op || list_op->op_type != OP_NULL
            || !(list_op->op_flags & OPf_KIDS) || OpSIBLING(list_op) != NULL) {
            return FALSE;
        }
        mark_op = cLISTOPx(list_op)->op_first;
        if (!mark_op || mark_op->op_type != OP_PUSHMARK) {
            return FALSE;
        }
        lo_op = OpSIBLING(mark_op);
        hi_op = lo_op ? OpSIBLING(lo_op) : NULL;
        if (!lo_op || !hi_op || OpSIBLING(hi_op) != NULL) {
            return FALSE;
        }
        if (lo_op->op_type == OP_PADAV || lo_op->op_type == OP_RV2AV
            || hi_op->op_type == OP_PADAV || hi_op->op_type == OP_RV2AV) {
            return FALSE;
        }

        iter_op = entry_op->op_next;
        if (!iter_op || iter_op->op_type != OP_ITER
            || iter_op->op_targ != 0 || iter_op->op_private != 0) {
            return FALSE;
        }
        and_op = iter_op->op_next;
        if (!and_op || and_op->op_type != OP_AND) {
            return FALSE;
        }
        leaveloop = and_op->op_next;
        if (!leaveloop || leaveloop->op_type != OP_LEAVELOOP
            || (leaveloop->op_flags & OPf_WANT) != OPf_WANT_VOID) {
            return FALSE;
        }

        fe->fn->kind       = JIT_LOOP_PATTERN_A;
        fe->fn->loop_op    = (LOOP *)entry_op;
        fe->fn->iter_padix = entry_op->op_targ;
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
            I32 iv = fe_find_or_add_var(fe, entry_op->op_targ,
                                        JIT_VAR_READ | JIT_VAR_LOOP_ITER);
            if (iv < 0) {
                return FALSE;
            }
            fe->fn->vars[iv].entry_type = JT_I64;
            fe->fn->vars[iv].loop_type  = JT_I64;
        }
        return TRUE;
    }
    else if (entry_op->op_type == OP_ENTERLOOP) {
        OP *leaveloop;
        if ((entry_op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
            return FALSE;
        }
        leaveloop = cLOOPx(entry_op)->op_lastop;
        if (!leaveloop || leaveloop->op_type != OP_LEAVELOOP
            || (leaveloop->op_flags & OPf_WANT) != OPf_WANT_VOID) {
            return FALSE;
        }
        fe->fn->kind       = JIT_LOOP_PATTERN_C;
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
    return FALSE;
}

static bool
fe_is_whitelisted_op(pTHX_ FeCtx *fe, OP *op)
{
    OPCODE t = op->op_type;
    switch (t) {
    case OP_NULL:
    case OP_NEXTSTATE:
    case OP_UNSTACK:
        return TRUE;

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
        if (fe->fn->kind == JIT_LOOP_PATTERN_A && op->op_targ == fe->fn->iter_padix
            && (op->op_flags & OPf_MOD)) {
            return FALSE;
        }
        flags = (op->op_flags & OPf_MOD) ? (JIT_VAR_READ | JIT_VAR_WRITTEN) : JIT_VAR_READ;
        return fe_find_or_add_var(fe, op->op_targ, flags) >= 0;
    }

    case OP_PADSV_STORE: {
        U8 flags;
        if ((op->op_private & OPpPAD_STATE) || op->op_targ == 0) {
            return FALSE;
        }
        if (fe->fn->kind == JIT_LOOP_PATTERN_A && op->op_targ == fe->fn->iter_padix) {
            return FALSE;
        }
        flags = JIT_VAR_WRITTEN;
        if (op->op_private & OPpLVAL_INTRO) {
            flags |= JIT_VAR_LOOP_LOCAL;
        }
        return fe_find_or_add_var(fe, op->op_targ, flags) >= 0;
    }

    case OP_SASSIGN:
        return !(op->op_flags & OPf_STACKED);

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
            if (fe->fn->kind == JIT_LOOP_PATTERN_A && op->op_targ == fe->fn->iter_padix) {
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
        return fe->fn->kind == JIT_LOOP_PATTERN_A && op == fe->iter_op;

    case OP_NEXT:
    case OP_LAST:
        return (op->op_flags & OPf_SPECIAL) != 0
            && !(op->op_flags & (OPf_KIDS | OPf_STACKED));

    default:
        return FALSE;
    }
}

static bool
fe_discover_ops(pTHX_ FeCtx *fe)
{
    OP *stack[JIT_FE_MAX_OPS];
    U16 top = 0;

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
            return FALSE;
        }
        if (!fe_is_whitelisted_op(aTHX_ fe, op)) {
            return FALSE;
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
        else {
            return FALSE;
        }
    }
    return TRUE;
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

            case OP_PADSV_STORE: {
                I32 v = fe_find_var(fe, op->op_targ);
                if (v >= 0 && tsp >= 1) {
                    JitType rhs_t = tstk[tsp - 1];
                    if (fe->fn->vars[v].loop_type == JT_VOID) {
                        fe->fn->vars[v].loop_type = rhs_t;
                        changed = TRUE;
                    }
                    else if (rhs_t == JT_F64 && fe->fn->vars[v].loop_type != JT_F64) {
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
                if (tsp >= 2 && lval_pad[tsp - 1] != 0) {
                    I32 v = fe_find_var(fe, lval_pad[tsp - 1]);
                    JitType rhs_t = tstk[tsp - 2];
                    if (v >= 0 && (fe->fn->vars[v].loop_type == JT_VOID
                                   || (rhs_t == JT_F64 && fe->fn->vars[v].loop_type != JT_F64))) {
                        fe->fn->vars[v].loop_type = rhs_t;
                        changed = TRUE;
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
    memset(&snap, 0, sizeof(snap));
    snap.resume_op       = resume_op;
    snap.resume_cop      = resume_cop;
    snap.rebuild_loop_cx = fe_snap_rebuild_kind(fe, block_depth);
    snap.check_signals   = check_sig ? 1 : 0;
    snap.loop_cur_val_id = JIT_VAL_NONE;
    snap.loop_end_val_id = JIT_VAL_NONE;

    for (v = 0; v < fe->fn->num_vars; v++) {
        const JitVarInfo *vi = &fe->fn->vars[v];
        if (vi->flags & JIT_VAR_LOOP_ITER) {
            snap.loop_cur_val_id = cur_vals[v];
            snap.loop_end_val_id = fe->hi_val;
            continue;
        }
        if (vi->flags & JIT_VAR_WRITTEN) {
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
        if (s == stacked_lval_idx && stk[s].is_pad_lval) {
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
        stk[sp].padix       = 0;
        sp++;
    }

    /* Emit top-of-loop signal check before any body mutation:
     * Pattern A -> top of body_bb (after OP_ITER confirms $i <= $hi);
     * Pattern C -> top of header_bb (before condition/body). */
    if ((fe->fn->kind == JIT_LOOP_PATTERN_A && bb_id == fe->body_bb)
        || (fe->fn->kind == JIT_LOOP_PATTERN_C && bb_id == fe->header_bb)) {
        OP *sig_resume = (fe->fn->kind == JIT_LOOP_PATTERN_A)
                         ? fe->body_start : fe->cond_start;
        COP *sig_cop = cur_cop;
        if (!sig_cop && fe->body_start && fe->body_start->op_type == OP_NEXTSTATE) {
            sig_cop = (COP *)fe->body_start;
        }
        I32 snap_id = fe_build_snap(fe, sig_resume, sig_cop, 0, TRUE,
                                    cur_vals, NULL, 0, -1);
        I32 sig_ins;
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
                        I32 i_idx = fe_find_var(fe, fe->fn->iter_padix);
                        I32 one, i_next;
                        if (i_idx < 0 || cur_vals[i_idx] < 0) return FALSE;
                        one    = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                        i_next = jit_ir_emit(fe->fn, bb_id, JIR_ADD_I64_WRAP, JT_I64,
                                             cur_vals[i_idx], one);
                        if (one < 0 || i_next < 0) return FALSE;
                        cur_vals[i_idx] = i_next;
                    }
                    fe->backedge_preds[fe->num_backedges++] = bb_id;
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

        case OP_CONST: {
            JitType ct;
            I64 iv = 0;
            double nv = 0.0;
            I32 cid;
            if (sp >= JIT_MAX_STACK_LIVE || !fe_const_type(aTHX_ op, &ct, &iv, &nv)) {
                return FALSE;
            }
            cid = (ct == JT_I64) ? jit_ir_emit_const_i64(fe->fn, bb_id, iv)
                                 : jit_ir_emit_const_f64(fe->fn, bb_id, nv);
            if (cid < 0) return FALSE;
            stk[sp].val_id      = cid;
            stk[sp].type        = ct;
            stk[sp].is_pad_lval = FALSE;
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
            stk[sp].is_pad_lval = (op->op_flags & OPf_MOD) ? TRUE : FALSE;
            stk[sp].padix       = op->op_targ;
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
            OpStackEntry lhs, rhs;
            JitType res_t;
            JitIrOp ir_op;
            I32 snap_id = -1;
            I32 res_id;

            if (sp < 2) return FALSE;
            lhs = stk[sp - 2];
            rhs = stk[sp - 1];
            if ((lhs.type != JT_I64 && lhs.type != JT_F64)
                || (rhs.type != JT_I64 && rhs.type != JT_F64)) {
                return FALSE;
            }
            if (is_stacked && !lhs.is_pad_lval) {
                return FALSE;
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
            }

            res_id = jit_ir_emit(fe->fn, bb_id, ir_op, res_t, lhs.val_id, rhs.val_id);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].snap_id = snap_id;

            sp -= 2;
            if (is_stacked) {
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
                stk[sp].is_pad_lval = is_stacked ? TRUE : FALSE;
                stk[sp].padix       = is_stacked ? lhs.padix : 0;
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
            if (t == OP_I_NEGATE) {
                if (x.type != JT_I64) return FALSE;
                ir_op = JIR_NEG_I64_WRAP;
            }
            else if (x.type == JT_I64) {
                ir_op = JIR_NEG_I64_OVF;
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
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
            I32 v_idx, one, res_id, snap_id = -1;
            JitIrOp ir_op;
            if (sp < 1 || !stk[sp - 1].is_pad_lval) return FALSE;
            x = stk[sp - 1];
            v_idx = fe_find_var(fe, x.padix);
            if (v_idx < 0) return FALSE;
            if (is_int) {
                if (x.type != JT_I64) return FALSE;
                one   = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                ir_op = is_inc ? JIR_ADD_I64_WRAP : JIR_SUB_I64_WRAP;
            }
            else if (x.type == JT_I64) {
                one     = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                ir_op   = is_inc ? JIR_ADD_I64_OVF : JIR_SUB_I64_OVF;
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, sp - 1);
                if (snap_id < 0) return FALSE;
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
            cur_vals[v_idx] = res_id;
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
            if (sp < 2) return FALSE;
            lhs = stk[sp - 2];
            rhs = stk[sp - 1];
            if ((lhs.type != JT_I64 && lhs.type != JT_F64)
                || (rhs.type != JT_I64 && rhs.type != JT_F64)) {
                return FALSE;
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
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_NOT: {
            I32 bval, res_id;
            if (sp < 1) return FALSE;
            bval = fe_to_bool(fe, bb_id, stk[sp - 1].val_id, stk[sp - 1].type);
            if (bval < 0) return FALSE;
            res_id = jit_ir_emit(fe->fn, bb_id, JIR_NOT_BOOL, JT_BOOL, bval, JIT_VAL_NONE);
            if (res_id < 0) return FALSE;
            stk[sp - 1].val_id      = res_id;
            stk[sp - 1].type        = JT_BOOL;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_ITER: {
            I32 i_idx = fe_find_var(fe, fe->fn->iter_padix);
            I32 cond;
            OP *and_op = op->op_next;
            if (i_idx < 0 || !and_op || and_op->op_type != OP_AND) {
                return FALSE;
            }
            cond = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, JCMP_LE,
                                   cur_vals[i_idx], fe->hi_val);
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
            bval = fe_to_bool(fe, bb_id, stk[0].val_id, stk[0].type);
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
                if (t == OP_AND && nxt && (nxt->op_type == OP_AND || nxt->op_type == OP_OR || nxt->op_type == OP_COND_EXPR || nxt->op_type == OP_NOT)) {
                    fe->has_in_stack_bool[nxt_bb] = TRUE;
                    fe->in_stack_bool_val[nxt_bb] = 0;
                }
                else if (t == OP_OR && nxt && (nxt->op_type == OP_AND || nxt->op_type == OP_OR || nxt->op_type == OP_COND_EXPR || nxt->op_type == OP_NOT)) {
                    fe->has_in_stack_bool[nxt_bb] = TRUE;
                    fe->in_stack_bool_val[nxt_bb] = 1;
                }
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
                    I32 i_idx = fe_find_var(fe, fe->fn->iter_padix);
                    I32 one, i_next;
                    if (i_idx < 0 || cur_vals[i_idx] < 0) return FALSE;
                    one    = jit_ir_emit_const_i64(fe->fn, bb_id, 1);
                    i_next = jit_ir_emit(fe->fn, bb_id, JIR_ADD_I64_WRAP, JT_I64,
                                         cur_vals[i_idx], one);
                    if (one < 0 || i_next < 0) return FALSE;
                    cur_vals[i_idx] = i_next;
                }
                fe->backedge_preds[fe->num_backedges++] = bb_id;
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
jit_frontend_build_ir(pTHX_ OP *entry_op, JitFunc *fn)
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
        return FALSE;
    }
    if (!fe_discover_ops(aTHX_ &fe)) {
        return FALSE;
    }
    if (!fe_init_var_types(aTHX_ &fe)) {
        return FALSE;
    }
    if (!fe_infer_types(aTHX_ &fe)) {
        return FALSE;
    }

    /* Create preheader_bb, header_bb, and other leader blocks */
    pre_bb = jit_ir_new_block(fn, FALSE);
    if (pre_bb < 0) return FALSE;
    fe.preheader_bb = (U16)pre_bb;
    fn->entry_bb    = fe.preheader_bb;

    hdr_bb = fe_add_leader(&fe, fe.cond_start, TRUE);
    if (hdr_bb < 0) return FALSE;
    fe.header_bb  = (U16)hdr_bb;
    fn->header_bb = fe.header_bb;

    {
        I32 body_bb = fe_add_leader(&fe, fe.body_start, FALSE);
        if (body_bb < 0) return FALSE;
        fe.body_bb = (U16)body_bb;
    }
    if (fe_add_leader(&fe, fe.continue_op, FALSE) < 0) return FALSE;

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

    /* Emit preheader entry variables + Pattern A bounds */
    for (v = 0; v < fn->num_vars; v++) {
        JitVarInfo *vi = &fn->vars[v];
        if (vi->flags & JIT_VAR_LOOP_LOCAL) {
            continue;
        }
        if (vi->flags & JIT_VAR_LOOP_ITER) {
            I32 lo = jit_ir_emit(fn, fe.preheader_bb, JIR_BOUND_LO, JT_I64, JIT_VAL_NONE, JIT_VAL_NONE);
            I32 hi = jit_ir_emit(fn, fe.preheader_bb, JIR_BOUND_HI, JT_I64, JIT_VAL_NONE, JIT_VAL_NONE);
            if (lo < 0 || hi < 0) return FALSE;
            fe.lo_val = lo;
            fe.hi_val = hi;
            fe.out_vals[fe.preheader_bb][v] = lo;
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

    /* Pre-count backedges to header_bb from reachable blocks */
    {
        U16 b;
        U16 n_back = 0;
        for (b = 0; b < fe.num_bmap; b++) {
            OP *op = fe.bmap[b].leader_op;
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
                if (op->op_type == OP_ITER || op->op_type == OP_AND
                    || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
                    break;
                }
                op = op->op_next;
            }
        }
        for (v = 0; v < fn->num_vars; v++) {
            JitVarInfo *vi = &fn->vars[v];
            if (vi->flags & JIT_VAR_LOOP_LOCAL) continue;
            if (vi->flags & (JIT_VAR_WRITTEN | JIT_VAR_LOOP_ITER)) {
                I32 phi = jit_ir_emit_phi(fn, fe.header_bb, vi->loop_type, (U16)(1 + n_back));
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
                return FALSE;
            }
        }
    }

    /* Patch header_bb backedge PHI inputs */
    for (v = 0; v < fn->num_vars; v++) {
        if (fe.header_phis[v] >= 0) {
            U16 be;
            I32 phi = fe.header_phis[v];
            if (fn->insns[phi].phi_count != (U16)(1 + fe.num_backedges)) {
                return FALSE;
            }
            for (be = 0; be < fe.num_backedges; be++) {
                U16 pbb = fe.backedge_preds[be];
                I32 val = fe.out_vals[pbb][v];
                jit_ir_phi_set_arg(fn, phi, (U16)(1 + be), pbb, val);
            }
        }
    }

    /* Populate exit_bb PHIs and fn->exit_vals */
    if (fe.num_exit_preds == 0) {
        return FALSE;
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
    if (!jit_ir_emit_ret_exit(fn, fe.exit_bb)) {
        return FALSE;
    }

    return jit_ir_verify(fn);
}
