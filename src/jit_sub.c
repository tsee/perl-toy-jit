#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <stdlib.h>
#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_runtime.h"
#include "jit_ir.h"
#include "jit_ir_sv.h"
#include "jit_frontend_internal.h"
#include "jit_codegen_ir.h"
#include "jit_sub_common.h"
#include "jit_sub.h"

#include "ir.h"
#include "ir_builder.h"

#define JIT_SUB_MAX_OPS    128
#define JIT_SUB_MAX_BLOCKS 32
#define JIT_SUB_MAX_VARS   16
#define JIT_SUB_MAX_ARGS   4
#define JIT_SUB_MAX_STACK  16
#define JIT_SUB_MAX_PREDS  8
#define JIT_SUB_MAX_MARKS  4

#define JIT_SUB_IR_FLAGS \
    (IR_FUNCTION | IR_USE_FRAME_POINTER | IR_OPT_FOLDING | IR_OPT_CFG | IR_OPT_CODEGEN)

#ifdef MULTIPLICITY
#  define JIT_SUB_PL_ADDR(thx, field) \
       ir_ADD_OFFSET((thx), (intptr_t)JIT_PL_FIELD_OFFSET(field))
#else
#  define JIT_SUB_PL_ADDR(thx, field) \
       ir_CONST_ADDR(&PL_##field)
#endif

typedef struct {
    PADOFFSET padix;
    bool      is_param;
    bool      is_outer;
    bool      must_be_sv;
    bool      written;
    JitType   type;
} SubVar;

typedef struct {
    OP     *leader_op;
    U16     num_preds;
    U16     preds[JIT_SUB_MAX_PREDS];
    U8      num_succs;
    U16     succ[2];
    ir_ref  out_end;
    ir_ref  out_branch_end[2];
    ir_ref  out_vars[JIT_SUB_MAX_VARS];
    ir_ref  out_val;
    ir_ref  out_branch_val[2];
    JitType in_val_type;
    JitType infer_out_type;
    JitType infer_branch_type[2];
    U8      out_shifts;
    U8      out_mark_sp;
    bool    out_did_write;
    ir_ref  out_written_root;
    bool    is_reachable;
} SubBlock;

typedef struct {
    ir_ref   ref;
    JitType  type;
    bool     is_lval;
    I32      lval_var;
} SubStk;

typedef struct {
    int  stk_base;
    bool is_return;
    OP  *consumer_op;
} SubMark;

typedef struct {
    CV      *cv;
    GV      *self_gv;
    bool     has_self_rec;
    bool     is_variadic;
    bool     is_cloned;
    bool     has_outer_vars;
    bool     uses_defav;
    bool     has_container_write;
    bool     has_scratch_sv;
    U8       argc;
    U8       min_argc;
    U8       init_shifts;
    OP      *entry_op;
    OP      *body_start;
    JitType  ret_type;

    SubVar   vars[JIT_SUB_MAX_VARS];
    U16      num_vars;

    OP      *ops[JIT_SUB_MAX_OPS];
    U16      num_ops;

    SubBlock blocks[JIT_SUB_MAX_BLOCKS];
    U16      num_blocks;

    OP          *trans_ops[JIT_MAX_TRANS_SPECS];
    JitTransSpec trans_specs[JIT_MAX_TRANS_SPECS];
    U16          num_trans_specs;

    OP          *subst_ops[JIT_MAX_SUBST_SPECS];
    JitSubstSpec subst_specs[JIT_MAX_SUBST_SPECS];
    U16          num_subst_specs;
} SubCtx;

static I32
sub_find_var(const SubCtx *sc, PADOFFSET padix)
{
    U16 i;
    if (padix == 0) {
        return -1;
    }
    for (i = 0; i < sc->num_vars; i++) {
        if (sc->vars[i].padix == padix) {
            return (I32)i;
        }
    }
    return -1;
}

static I32
sub_add_local(SubCtx *sc, PADOFFSET padix)
{
    I32 idx = sub_find_var(sc, padix);
    if (idx >= 0) {
        return idx;
    }
    if (sc->num_vars >= JIT_SUB_MAX_VARS || padix == 0) {
        return -1;
    }
    idx = (I32)sc->num_vars++;
    memset(&sc->vars[idx], 0, sizeof(SubVar));
    sc->vars[idx].padix    = padix;
    sc->vars[idx].is_param = FALSE;
    sc->vars[idx].written  = TRUE;
    sc->vars[idx].type     = JT_VOID;
    return idx;
}

static I32
sub_find_or_add_outer(pTHX_ SubCtx *sc, PADOFFSET padix, char expect_sigil)
{
    I32 idx = sub_find_var(sc, padix);
    PERL_UNUSED_CONTEXT;
    if (idx >= 0) {
        return idx;
    }
    if (padix == 0 || sc->num_vars >= JIT_SUB_MAX_VARS || !sc->cv || !CvPADLIST(sc->cv)) {
        return -1;
    }
    if (!jit_sub_padname_is_outer(PadlistNAMES(CvPADLIST(sc->cv)), padix, expect_sigil)) {
        return -1;
    }
    idx = (I32)sc->num_vars++;
    memset(&sc->vars[idx], 0, sizeof(SubVar));
    sc->vars[idx].padix      = padix;
    sc->vars[idx].is_param   = FALSE;
    sc->vars[idx].is_outer   = TRUE;
    sc->vars[idx].must_be_sv = TRUE;
    sc->vars[idx].written    = FALSE;
    sc->vars[idx].type       = JT_SV;
    sc->has_outer_vars       = TRUE;
    return idx;
}

static bool
sub_has_op(const SubCtx *sc, const OP *op)
{
    U16 i;
    for (i = 0; i < sc->num_ops; i++) {
        if (sc->ops[i] == op) {
            return TRUE;
        }
    }
    return FALSE;
}

static I32
sub_find_block(const SubCtx *sc, const OP *leader)
{
    U16 i;
    for (i = 0; i < sc->num_blocks; i++) {
        if (sc->blocks[i].leader_op == leader) {
            return (I32)i;
        }
    }
    return -1;
}

static I32
sub_add_block(SubCtx *sc, OP *leader)
{
    I32 idx = sub_find_block(sc, leader);
    if (idx >= 0) {
        return idx;
    }
    if (sc->num_blocks >= JIT_SUB_MAX_BLOCKS) {
        return -1;
    }
    idx = (I32)sc->num_blocks++;
    memset(&sc->blocks[idx], 0, sizeof(SubBlock));
    sc->blocks[idx].leader_op = leader;
    return idx;
}

static bool
sub_add_edge(SubCtx *sc, U16 from, U16 to)
{
    SubBlock *bf = &sc->blocks[from];
    SubBlock *bt = &sc->blocks[to];
    U16 i;
    if (bf->num_succs >= 2) {
        return FALSE;
    }
    bf->succ[bf->num_succs++] = to;
    for (i = 0; i < bt->num_preds; i++) {
        if (bt->preds[i] == from) {
            return TRUE;
        }
    }
    if (bt->num_preds >= JIT_SUB_MAX_PREDS) {
        return FALSE;
    }
    bt->preds[bt->num_preds++] = from;
    return TRUE;
}

static bool
sub_const_info(pTHX_ const OP *op, JitType *out_t, I64 *out_i, double *out_f, SV **out_sv)
{
    return jit_sub_const_info(aTHX_ op, out_t, out_i, out_f, out_sv);
}

/* Decode multideref (reads, exists, and OPf_MOD writes paired with OP_SASSIGN) */
static bool
sub_decode_multideref(pTHX_ const OP *op, JitSubMderefPlan *plan)
{
    return jit_sub_decode_multideref(aTHX_ op, plan, JIT_SUB_MAX_ARGS, FALSE, FALSE);
}

static bool
sub_parse_prologue(pTHX_ SubCtx *sc, OP *entry_op, CV *cv)
{
    U8 i;
    OP *first;
    sc->cv       = cv;
    sc->entry_op = entry_op;

    /* Reserve vars[0..JIT_SUB_MAX_ARGS-1] for positional @_ slots so locals never collide. */
    sc->num_vars = JIT_SUB_MAX_ARGS;
    for (i = 0; i < JIT_SUB_MAX_ARGS; i++) {
        sc->vars[i].is_param = TRUE;
    }

    /* Ensure entry_op is the very first executing op of cv (P0-12). */
    first = CvSTART(cv);
    while (first && (first->op_type == OP_NEXTSTATE || first->op_type == OP_NULL)) {
        if (first->op_type == OP_NEXTSTATE
            && (CopHINTS_get((const COP *)first) & (HINT_BYTES | HINT_LOCALE))) {
            return FALSE;
        }
        first = first->op_next;
    }
    if (first != entry_op) {
        return FALSE;
    }

    if (entry_op->op_type == OP_MULTIPARAM) {
        struct op_multiparam_aux *aux =
            (struct op_multiparam_aux *)cUNOP_AUXx(entry_op)->op_aux;
        if (!aux || aux->n_named != 0 || aux->slurpy != 0
            || aux->min_args != aux->n_positional
            || aux->n_positional < 1 || aux->n_positional > JIT_SUB_MAX_ARGS) {
            return FALSE;
        }
        sc->argc        = (U8)aux->n_positional;
        sc->min_argc    = sc->argc;
        sc->is_variadic = FALSE;
        for (i = 0; i < sc->argc; i++) {
            if (aux->param_padix[i] == 0) return FALSE;
            sc->vars[i].padix = aux->param_padix[i];
        }
        sc->body_start = entry_op->op_next;
        return sc->body_start != NULL;
    }
    if (entry_op->op_type == OP_PADRANGE) {
        U8 cnt = (U8)(entry_op->op_private & OPpPADRANGE_COUNTMASK);
        OP *aassign = entry_op->op_next;
        PADNAMELIST *pnl = CvPADLIST(cv) ? PadlistNAMES(CvPADLIST(cv)) : NULL;
        if (!(entry_op->op_private & OPpLVAL_INTRO)
            || !(entry_op->op_flags & OPf_SPECIAL)
            || !pnl || cnt < 1 || cnt > JIT_SUB_MAX_ARGS || entry_op->op_targ == 0
            || !aassign || aassign->op_type != OP_AASSIGN
            || (aassign->op_flags & OPf_MOD)
            || (aassign->op_private & OPpASSIGN_COMMON_AGG)
            || (aassign->op_flags & OPf_WANT) != OPf_WANT_VOID) {
            return FALSE;
        }
        sc->argc        = cnt;
        sc->min_argc    = 0;
        sc->is_variadic = TRUE;
        for (i = 0; i < cnt; i++) {
            PADOFFSET pix = entry_op->op_targ + i;
            PADNAME *pn = (pix <= (PADOFFSET)PadnamelistMAX(pnl))
                          ? PadnamelistARRAY(pnl)[pix] : NULL;
            if (!pn || !PadnamePV(pn) || PadnamePV(pn)[0] != '$') {
                return FALSE;
            }
            sc->vars[i].padix = pix;
        }
        sc->body_start = aassign->op_next;
        return sc->body_start != NULL;
    }
    if (entry_op->op_type == OP_SHIFT) {
        OP *op = entry_op;
        U8 cnt = 0;
        while (op && op->op_type == OP_SHIFT) {
            OP *st = op->op_next;
            if ((op->op_flags & OPf_KIDS) || !st || st->op_type != OP_PADSV_STORE
                || !(st->op_private & OPpLVAL_INTRO) || st->op_targ == 0
                || cnt >= JIT_SUB_MAX_ARGS) {
                if (cnt > 0) {
                    break;
                }
                return FALSE;
            }
            sc->vars[cnt++].padix = st->op_targ;
            op = st->op_next;
            while (op && (op->op_type == OP_NEXTSTATE || op->op_type == OP_NULL)) {
                if (op->op_type == OP_NEXTSTATE
                    && (CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE))) {
                    return FALSE;
                }
                op = op->op_next;
            }
        }
        if (cnt == 0 || !op) return FALSE;
        sc->init_shifts = cnt;
        /* M24: support mixed `my $self = shift; my ($a, $b) = @_;` */
        if (op->op_type == OP_PADRANGE
            && (op->op_private & OPpLVAL_INTRO)
            && (op->op_flags & OPf_SPECIAL)) {
            U8 cnt2 = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
            OP *aassign = op->op_next;
            PADNAMELIST *pnl = CvPADLIST(cv) ? PadlistNAMES(CvPADLIST(cv)) : NULL;
            if (pnl && cnt2 >= 1 && (U8)(cnt + cnt2) <= JIT_SUB_MAX_ARGS
                && op->op_targ != 0
                && aassign && aassign->op_type == OP_AASSIGN
                && !(aassign->op_flags & OPf_MOD)
                && !(aassign->op_private & OPpASSIGN_COMMON_AGG)
                && (aassign->op_flags & OPf_WANT) == OPf_WANT_VOID
                && aassign->op_next) {
                bool all_scalar = TRUE;
                for (i = 0; i < cnt2; i++) {
                    PADOFFSET pix = op->op_targ + i;
                    PADNAME *pn = (pix <= (PADOFFSET)PadnamelistMAX(pnl))
                                  ? PadnamelistARRAY(pnl)[pix] : NULL;
                    if (!pn || !PadnamePV(pn) || PadnamePV(pn)[0] != '$') {
                        all_scalar = FALSE;
                        break;
                    }
                }
                if (all_scalar) {
                    for (i = 0; i < cnt2; i++) {
                        sc->vars[cnt + i].padix = op->op_targ + i;
                    }
                    cnt = (U8)(cnt + cnt2);
                    op  = aassign->op_next;
                }
            }
        }
        sc->argc        = cnt;
        sc->min_argc    = 0;
        sc->is_variadic = TRUE;
        sc->body_start  = op;
        return TRUE;
    }
    if (entry_op->op_type == OP_MULTIDEREF
        || entry_op->op_type == OP_AELEMFAST
        || entry_op->op_type == OP_AELEMFAST_LEX
        || entry_op->op_type == OP_PADAV
        || entry_op->op_type == OP_GV) {
        sc->argc        = 0;
        sc->min_argc    = 0;
        sc->is_variadic = TRUE;
        sc->uses_defav  = TRUE;
        sc->body_start  = entry_op;
        return TRUE;
    }
    return FALSE;
}

static int
sub_listop_argc(const OP *op)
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
sub_discover_and_validate(pTHX_ SubCtx *sc)
{
    OP *work[JIT_SUB_MAX_OPS];
    U16 top = 0;
    U16 i;

    if (PL_curcop && (CopHINTS_get(PL_curcop) & (HINT_BYTES | HINT_LOCALE))) {
        return FALSE;
    }

    work[top++] = sc->body_start;
    while (top > 0) {
        OP *op = work[--top];
        OPCODE t;
        if (!op) continue;
        if (sub_has_op(sc, op)) continue;
        if (sc->num_ops >= JIT_SUB_MAX_OPS) return FALSE;

        t = op->op_type;
        switch (t) {
        case OP_NULL:
        case OP_UNSTACK:
            break;
        case OP_NEXTSTATE:
            if (CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE)) {
                return FALSE;
            }
            break;
        case OP_ENTER:
        case OP_LEAVE:
            if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID
                || (op->op_flags & OPf_SPECIAL)) {
                return FALSE;
            }
            break;
        case OP_CONST: {
            JitType ct = JT_VOID;
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !sub_const_info(aTHX_ op, &ct, NULL, NULL, NULL)) {
                return FALSE;
            }
            break;
        }
        case OP_PADSV: {
            I32 v;
            bool is_dref = (op->op_next != NULL
                            && (op->op_next->op_type == OP_RV2AV
                                || op->op_next->op_type == OP_RV2HV
                                || op->op_next->op_type == OP_BLESSED
                                || op->op_next->op_type == OP_REFTYPE));
            if ((op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO)) || op->op_targ == 0) {
                return FALSE;
            }
            v = ((op->op_flags & OPf_MOD) && !is_dref)
                ? sub_find_var(sc, op->op_targ)
                : sub_find_or_add_outer(aTHX_ sc, op->op_targ, '$');
            if (v < 0) return FALSE;
            if (sc->vars[v].is_outer && (op->op_flags & OPf_MOD) && !is_dref) {
                return FALSE;
            }
            if (op->op_next) {
                OPCODE nt = op->op_next->op_type;
                if (nt == OP_COND_EXPR || nt == OP_AND || nt == OP_OR || nt == OP_NOT
                    || nt == OP_DEFINED || nt == OP_REF || nt == OP_DOR
                    || nt == OP_LENGTH || nt == OP_ORD || nt == OP_UC || nt == OP_LC
                    || nt == OP_SUBSTR || nt == OP_SUBSTR_LEFT || nt == OP_INDEX
                    || nt == OP_SEQ || nt == OP_SNE || nt == OP_SLT
                    || nt == OP_SLE || nt == OP_SGT || nt == OP_SGE
                    || nt == OP_TRANS || nt == OP_TRANSR || nt == OP_SUBST
                    || nt == OP_RV2AV || nt == OP_RV2HV
                    || nt == OP_ISA || nt == OP_BLESSED || nt == OP_REFTYPE) {
                    sc->vars[v].must_be_sv = TRUE;
                }
            }
            break;
        }
        case OP_PADSV_STORE: {
            I32 v;
            if ((op->op_private & OPpPAD_STATE) || op->op_targ == 0) {
                return FALSE;
            }
            v = sub_find_var(sc, op->op_targ);
            if (v >= 0 && (sc->vars[v].is_param || sc->vars[v].is_outer)) {
                return FALSE;
            }
            if (v < 0) {
                if (!(op->op_private & OPpLVAL_INTRO)) return FALSE;
                v = sub_add_local(sc, op->op_targ);
                if (v < 0) return FALSE;
            }
            sc->vars[v].written = TRUE;
            break;
        }
        case OP_SASSIGN:
            if (op->op_private & OPpASSIGN_BACKWARDS) return FALSE;
            break;
        case OP_MULTIDEREF: {
            JitSubMderefPlan mp;
            U16 s;
            if (!sub_decode_multideref(aTHX_ op, &mp)) return FALSE;
            if (mp.is_mod && !mp.is_defer) {
                sc->has_container_write = TRUE;
            }
            for (s = 0; s < mp.num_steps; s++) {
                const JitSubMdStep *st = &mp.steps[s];
                if (st->root_is_defgv) {
                    U8 pi;
                    if (st->av_const_idx < 0
                        || (IV)sc->init_shifts + st->av_const_idx >= JIT_SUB_MAX_ARGS) {
                        return FALSE;
                    }
                    pi = (U8)(sc->init_shifts + st->av_const_idx);
                    if (pi + 1 > sc->argc) sc->argc = (U8)(pi + 1);
                    sc->vars[pi].must_be_sv = TRUE;
                    sc->uses_defav = TRUE;
                }
                else if (st->root_padix != 0) {
                    char sigil = (st->kind == JIT_SMD_PAD_HV) ? '%'
                               : ((st->kind == JIT_SMD_PAD_AV) ? '@' : '$');
                    I32 v = sub_find_or_add_outer(aTHX_ sc, st->root_padix, sigil);
                    if (v < 0) return FALSE;
                    sc->vars[v].must_be_sv = TRUE;
                }
                if (!st->is_const_idx && st->idx_padix != 0) {
                    I32 v = sub_find_or_add_outer(aTHX_ sc, st->idx_padix, '$');
                    if (v < 0) return FALSE;
                    if (st->kind == JIT_SMD_RV_HV || st->kind == JIT_SMD_PAD_HV) {
                        sc->vars[v].must_be_sv = TRUE;
                    }
                }
            }
            break;
        }
        case OP_AELEMFAST: {
            I8 idx = (I8)op->op_private;
            U8 pi;
            if ((op->op_flags & OPf_MOD) || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || cGVOPx_gv(op) != PL_defgv
                || idx < 0 || (int)sc->init_shifts + (int)idx >= JIT_SUB_MAX_ARGS) {
                return FALSE;
            }
            pi = (U8)(sc->init_shifts + (U8)idx);
            if ((U8)(pi + 1) > sc->argc) sc->argc = (U8)(pi + 1);
            sc->vars[pi].must_be_sv = TRUE;
            sc->uses_defav = TRUE;
            break;
        }
        case OP_SHIFT: {
            if ((op->op_flags & (OPf_KIDS | OPf_MOD))
                || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || sc->init_shifts >= JIT_SUB_MAX_ARGS) {
                return FALSE;
            }
            if ((U8)(sc->init_shifts + 1) > sc->argc) {
                sc->argc = (U8)(sc->init_shifts + 1);
            }
            sc->vars[sc->init_shifts].must_be_sv = TRUE;
            sc->uses_defav = TRUE;
            break;
        }
        case OP_AELEMFAST_LEX: {
            I32 v;
            if ((op->op_flags & OPf_MOD) || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || op->op_targ == 0 || (I8)op->op_private < 0) {
                return FALSE;
            }
            v = sub_find_or_add_outer(aTHX_ sc, op->op_targ, '@');
            if (v < 0) return FALSE;
            sc->vars[v].must_be_sv = TRUE;
            break;
        }
        case OP_PADAV: {
            I32 v;
            if ((op->op_flags & OPf_MOD) || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || (op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
                || op->op_targ == 0) {
                return FALSE;
            }
            v = sub_find_or_add_outer(aTHX_ sc, op->op_targ, '@');
            if (v < 0) return FALSE;
            sc->vars[v].must_be_sv = TRUE;
            break;
        }
        case OP_RV2AV: {
            OP *kid;
            bool is_defgv;
            if ((op->op_flags & OPf_MOD) || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS)
                || (op->op_private & (OPpLVAL_INTRO | OPpOUR_INTRO | OPpSLICE))) {
                return FALSE;
            }
            kid = cUNOPx(op)->op_first;
            is_defgv = (kid != NULL && kid->op_type == OP_GV && OpSIBLING(kid) == NULL
                        && cGVOPx_gv(kid) == PL_defgv);
            if (is_defgv) {
                if (op->op_flags & OPf_REF) {
                    JitType ct = JT_VOID;
                    I64 iv = 0;
                    U8 pi;
                    if (!op->op_next || op->op_next->op_type != OP_CONST
                        || !op->op_next->op_next
                        || op->op_next->op_next->op_type != OP_AELEM
                        || !sub_const_info(aTHX_ op->op_next, &ct, &iv, NULL, NULL)
                        || ct != JT_I64 || iv < 0
                        || (IV)sc->init_shifts + iv >= JIT_SUB_MAX_ARGS) {
                        return FALSE;
                    }
                    pi = (U8)(sc->init_shifts + (U8)iv);
                    if ((U8)(pi + 1) > sc->argc) sc->argc = (U8)(pi + 1);
                    sc->vars[pi].must_be_sv = TRUE;
                    sc->uses_defav = TRUE;
                }
            }
            break;
        }
        case OP_RV2HV:
            if ((op->op_flags & OPf_MOD) || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_REF) || !(op->op_flags & OPf_KIDS)
                || (op->op_private & (OPpLVAL_INTRO | OPpOUR_INTRO | OPpSLICE | OPpMAYBE_LVSUB))) {
                return FALSE;
            }
            break;
        case OP_AV2ARYLEN:
            if ((op->op_flags & OPf_MOD) || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS)) {
                return FALSE;
            }
            break;
        case OP_AELEM:
        case OP_HELEM: {
            bool ok_dref_mod = ((op->op_flags & OPf_MOD) != 0
                                && (op->op_private & OPpDEREF) != 0
                                && op->op_next != NULL
                                && (op->op_next->op_type == OP_RV2AV
                                    || op->op_next->op_type == OP_RV2HV));
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS)
                || (op->op_private & (OPpLVAL_DEFER | OPpLVAL_INTRO))
                || ((op->op_flags & OPf_MOD) && !ok_dref_mod)) {
                return FALSE;
            }
            break;
        }
        case OP_UNDEF:
            if ((op->op_flags & OPf_KIDS) || (op->op_private & OPpTARGET_MY)
                || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR) {
                return FALSE;
            }
            break;
        case OP_UC:
        case OP_LC:
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS) || (op->op_flags & OPf_MOD)
                || (op->op_private & OPpTARGET_MY)) {
                return FALSE;
            }
            sc->has_scratch_sv = TRUE;
            break;
        case OP_TRANS:
        case OP_TRANSR: {
            U8 want = (op->op_flags & OPf_WANT);
            bool is_r = (t == OP_TRANSR) ? TRUE : FALSE;
            bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
            bool is_count_only;
            JitTransSpec spec;
            if ((op->op_flags & OPf_MOD)
                || sc->num_trans_specs >= JIT_MAX_TRANS_SPECS
                || !jit_analyze_trans_op(aTHX_ op, &spec)) {
                return FALSE;
            }
            if (is_r) {
                if (want != OPf_WANT_SCALAR) return FALSE;
            }
            else if (want != OPf_WANT_VOID && want != OPf_WANT_SCALAR) {
                return FALSE;
            }
            is_count_only = (!is_r && (spec.flags & JIT_TRANS_IDENTICAL)
                             && (spec.flags & JIT_TRANS_SIMPLE_LUT)) ? TRUE : FALSE;
            if (!is_r && !is_count_only) {
                I32 v;
                if (is_stacked || op->op_targ == 0) return FALSE;
                v = sub_find_var(sc, op->op_targ);
                if (v < 0 || sc->vars[v].is_outer) return FALSE;
                /* Copy into private scratch SV rather than mutating caller's $_[0]. */
                spec.flags |= JIT_TRANS_IS_R;
                sc->vars[v].must_be_sv = TRUE;
                sc->vars[v].written    = TRUE;
                sc->has_scratch_sv     = TRUE;
            }
            else {
                if (!is_stacked) {
                    I32 v;
                    if (op->op_targ == 0) return FALSE;
                    v = sub_find_var(sc, op->op_targ);
                    if (v < 0) return FALSE;
                    sc->vars[v].must_be_sv = TRUE;
                }
                if (is_r) {
                    sc->has_scratch_sv = TRUE;
                }
            }
            sc->trans_ops[sc->num_trans_specs]   = op;
            sc->trans_specs[sc->num_trans_specs] = spec;
            sc->num_trans_specs++;
            break;
        }
        case OP_SUBST: {
            bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
            JitSubstSpec spec;
            if (sc->num_subst_specs >= JIT_MAX_SUBST_SPECS
                || !jit_analyze_subst_op(aTHX_ op, &spec)) {
                return FALSE;
            }
            /* In sub-JIT, PL_curpm is restored by cx_popsub on return and never read inside. */
            spec.pm_op = NULL;
            if (spec.flags & JIT_SUBST_NONDESTRUCT) {
                if (!is_stacked) {
                    I32 v;
                    if (op->op_targ == 0) return FALSE;
                    v = sub_find_var(sc, op->op_targ);
                    if (v < 0) return FALSE;
                    sc->vars[v].must_be_sv = TRUE;
                }
            }
            else {
                I32 v;
                /* Mutating lexical s///: void or boolean only, copied into private out_sv. */
                if (is_stacked || op->op_targ == 0
                    || (spec.ret_mode != JIT_SUBST_RET_VOID
                        && spec.ret_mode != JIT_SUBST_RET_BOOL)) {
                    return FALSE;
                }
                v = sub_find_var(sc, op->op_targ);
                if (v < 0 || sc->vars[v].is_outer) return FALSE;
                spec.flags |= JIT_SUBST_NONDESTRUCT;
                sc->vars[v].must_be_sv = TRUE;
                sc->vars[v].written    = TRUE;
            }
            sc->has_scratch_sv = TRUE;
            sc->subst_ops[sc->num_subst_specs]   = op;
            sc->subst_specs[sc->num_subst_specs] = spec;
            sc->num_subst_specs++;
            break;
        }
        case OP_SUBSTR:
        case OP_SUBSTR_LEFT: {
            int argc = sub_listop_argc(op);
            U8 priv_argc = (U8)(op->op_private & OPpARG4_MASK);
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS) || (op->op_flags & OPf_MOD)
                || (op->op_private & (OPpSUBSTR_REPL_FIRST | OPpTARGET_MY))) {
                return FALSE;
            }
            if (t == OP_SUBSTR_LEFT
                ? (argc != 2 || priv_argc != 3)
                : !((argc == 2 && priv_argc == 2) || (argc == 3 && priv_argc == 3))) {
                return FALSE;
            }
            sc->has_scratch_sv = TRUE;
            break;
        }
        case OP_INDEX: {
            int argc = sub_listop_argc(op);
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS) || (op->op_flags & OPf_MOD)
                || (op->op_private & OPpTARGET_MY)) {
                return FALSE;
            }
            if (argc != 2 && argc != 3) return FALSE;
            break;
        }
        case OP_ADD: case OP_SUBTRACT: case OP_MULTIPLY: case OP_DIVIDE:
        case OP_I_ADD: case OP_I_SUBTRACT: case OP_I_MULTIPLY:
        case OP_I_DIVIDE: case OP_I_MODULO:
        case OP_BIT_AND: case OP_BIT_OR: case OP_BIT_XOR:
        case OP_NBIT_AND: case OP_NBIT_OR: case OP_NBIT_XOR:
        case OP_LEFT_SHIFT: case OP_RIGHT_SHIFT:
            if (op->op_private & OPpTARGET_MY) return FALSE;
            break;
        case OP_COMPLEMENT:
        case OP_NCOMPLEMENT:
            if (!(op->op_private & OPpUSEINT) || (op->op_private & OPpTARGET_MY)
                || (op->op_flags & OPf_MOD)) {
                return FALSE;
            }
            break;
        case OP_NEGATE:
        case OP_I_NEGATE:
            break;
        case OP_LT: case OP_LE: case OP_GT: case OP_GE: case OP_EQ: case OP_NE:
        case OP_I_LT: case OP_I_LE: case OP_I_GT: case OP_I_GE: case OP_I_EQ: case OP_I_NE:
        case OP_NOT:
        case OP_SEQ: case OP_SNE: case OP_SLT: case OP_SLE: case OP_SGT: case OP_SGE:
            break;
        case OP_DEFINED:
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR || (op->op_flags & OPf_MOD)) {
                return FALSE;
            }
            break;
        case OP_REF:
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS)
                || (op->op_flags & OPf_MOD)) {
                return FALSE;
            }
            if (!(op->op_private & OPpTRUEBOOL)) {
                sc->has_scratch_sv = TRUE;
            }
            break;
        case OP_ISA:
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS)
                || (op->op_flags & OPf_MOD)) {
                return FALSE;
            }
            break;
        case OP_BLESSED:
        case OP_REFTYPE:
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS)
                || (op->op_flags & OPf_MOD)) {
                return FALSE;
            }
            sc->has_scratch_sv = TRUE;
            break;
        case OP_LENGTH:
        case OP_ORD:
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS)
                || (op->op_flags & OPf_MOD)
                || (op->op_private & OPpTARGET_MY)) {
                return FALSE;
            }
            break;
        case OP_DOR: {
            OP *rhs = cLOGOPx(op)->op_other;
            if ((op->op_flags & OPf_WANT) == OPf_WANT_VOID
                || (op->op_flags & OPf_MOD)
                || !rhs || rhs->op_next != op->op_next) {
                return FALSE;
            }
            if (rhs->op_type == OP_CONST) {
                JitType ct = JT_VOID;
                if (!sub_const_info(aTHX_ rhs, &ct, NULL, NULL, NULL)) return FALSE;
            }
            else if (rhs->op_type == OP_PADSV) {
                if ((rhs->op_flags & OPf_MOD)
                    || (rhs->op_private & (OPpPAD_STATE | OPpLVAL_INTRO))
                    || sub_find_var(sc, rhs->op_targ) < 0) {
                    return FALSE;
                }
            }
            else {
                return FALSE;
            }
            break;
        }
        case OP_PUSHMARK:
            break;
        case OP_GV: {
            GV *gv = cGVOPx_gv(op);
            if (!gv) return FALSE;
            if (gv == PL_defgv && op->op_next && op->op_next->op_type == OP_RV2AV) {
                sc->uses_defav = TRUE;
                break;
            }
            if (!isGV_with_GP(gv) || !GvGP(gv) || GvCV(gv) != sc->cv
                || !op->op_next || op->op_next->op_type != OP_ENTERSUB) {
                return FALSE;
            }
            if (sc->self_gv && sc->self_gv != gv) return FALSE;
            sc->self_gv      = gv;
            sc->has_self_rec = TRUE;
            break;
        }
        case OP_ENTERSUB: {
            OP *list_op, *kid, *last = NULL, *cv_op;
            if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || (op->op_flags & OPf_MOD)
                || !(op->op_flags & OPf_STACKED)
                || !(op->op_flags & OPf_KIDS)) {
                return FALSE;
            }
            list_op = cUNOPx(op)->op_first;
            if (list_op && list_op->op_type == OP_NULL
                && (list_op->op_flags & OPf_KIDS)) {
                for (kid = cUNOPx(list_op)->op_first; kid; kid = OpSIBLING(kid)) {
                    last = kid;
                }
            }
            else {
                for (kid = list_op; kid; kid = OpSIBLING(kid)) {
                    last = kid;
                }
            }
            if (!last) return FALSE;
            cv_op = (last->op_type == OP_NULL && (last->op_flags & OPf_KIDS))
                    ? cUNOPx(last)->op_first : last;
            if (!cv_op || cv_op->op_type != OP_GV
                || cGVOPx_gv(cv_op) == NULL
                || GvCV(cGVOPx_gv(cv_op)) != sc->cv
                || cv_op->op_next != op) {
                return FALSE;
            }
            break;
        }
        case OP_RETURN:
            if ((op->op_flags & OPf_WANT) == OPf_WANT_VOID) return FALSE;
            break;
        case OP_LEAVESUB:
            break;
        case OP_AND:
        case OP_OR:
        case OP_COND_EXPR:
            break;
        default:
            return FALSE;
        }

        sc->ops[sc->num_ops++] = op;

        if (t == OP_RETURN || t == OP_LEAVESUB) {
            continue;
        }
        if (t == OP_AND || t == OP_OR || t == OP_COND_EXPR) {
            OP *oth = cLOGOPx(op)->op_other;
            if (oth) {
                if (top >= JIT_SUB_MAX_OPS) return FALSE;
                work[top++] = oth;
            }
        }
        if (op->op_next) {
            if (top >= JIT_SUB_MAX_OPS) return FALSE;
            work[top++] = op->op_next;
        }
    }

    if (sc->num_ops == 0) return FALSE;
    if (sc->has_self_rec
        && (sc->has_container_write || sc->uses_defav || sc->has_scratch_sv
            || sc->has_outer_vars || sc->is_cloned)) {
        return FALSE;
    }

    /* Validate second pass: any OP_PADSV referencing a local added later is fine,
     * and verify no param is assigned via OP_SASSIGN / OPf_STACKED op. */
    for (i = 0; i < sc->num_ops; i++) {
        OP *op = sc->ops[i];
        if (op->op_type == OP_PADSV) {
            I32 v = sub_find_var(sc, op->op_targ);
            if (v < 0) return FALSE;
            if (sc->vars[v].is_param && (op->op_flags & OPf_MOD)) {
                /* Only allowed if NOT directly mutated by SASSIGN or stacked arithmetic */
                if (op->op_next && op->op_next->op_type == OP_SASSIGN) {
                    return FALSE;
                }
            }
        }
    }
    return TRUE;
}

static bool
sub_build_cfg_and_rpo(SubCtx *sc, U16 *rpo_rev, U16 *out_rpo_cnt)
{
    U16  indeg[JIT_SUB_MAX_OPS];
    U16  i, j;
    U8   num_succs[JIT_SUB_MAX_BLOCKS];
    U16  succs[JIT_SUB_MAX_BLOCKS][2];
    bool reachable[JIT_SUB_MAX_BLOCKS];

    if (sub_add_block(sc, sc->body_start) < 0) return FALSE;

    memset(indeg, 0, sizeof(indeg));
    for (i = 0; i < sc->num_ops; i++) {
        OP *op = sc->ops[i];
        OPCODE t = op->op_type;
        OP *t1 = NULL, *t2 = NULL;
        if (t == OP_RETURN || t == OP_LEAVESUB) continue;
        t1 = op->op_next;
        if (t == OP_AND || t == OP_OR || t == OP_COND_EXPR) {
            t2 = cLOGOPx(op)->op_other;
            if (t2 && sub_add_block(sc, t2) < 0) return FALSE;
            if (t1 && sub_add_block(sc, t1) < 0) return FALSE;
        }
        for (j = 0; j < sc->num_ops; j++) {
            if (sc->ops[j] == t1 || sc->ops[j] == t2) {
                indeg[j]++;
            }
        }
    }
    for (j = 0; j < sc->num_ops; j++) {
        if (indeg[j] >= 2) {
            if (sub_add_block(sc, sc->ops[j]) < 0) return FALSE;
        }
    }

    /* Populate CFG edges */
    for (i = 0; i < sc->num_blocks; i++) {
        OP *op = sc->blocks[i].leader_op;
        while (op) {
            OPCODE t = op->op_type;
            if (op != sc->blocks[i].leader_op && sub_find_block(sc, op) >= 0) {
                I32 tgt = sub_find_block(sc, op);
                if (tgt < 0 || !sub_add_edge(sc, i, (U16)tgt)) return FALSE;
                break;
            }
            if (t == OP_RETURN || t == OP_LEAVESUB) {
                break;
            }
            if (t == OP_AND || t == OP_OR || t == OP_COND_EXPR) {
                OP *oth = cLOGOPx(op)->op_other;
                OP *nxt = op->op_next;
                I32 b_oth = oth ? sub_find_block(sc, oth) : -1;
                I32 b_nxt = nxt ? sub_find_block(sc, nxt) : -1;
                U16 t_bb, f_bb;
                if (b_oth < 0 || b_nxt < 0) return FALSE;
                if (t == OP_AND || t == OP_COND_EXPR) {
                    t_bb = (U16)b_oth;
                    f_bb = (U16)b_nxt;
                }
                else {
                    t_bb = (U16)b_nxt;
                    f_bb = (U16)b_oth;
                }
                if (!sub_add_edge(sc, i, t_bb) || !sub_add_edge(sc, i, f_bb)) {
                    return FALSE;
                }
                break;
            }
            op = op->op_next;
        }
    }

    /* Verify strict DAG and compute reverse-RPO via shared CFG helper */
    for (i = 0; i < sc->num_blocks; i++) {
        num_succs[i] = sc->blocks[i].num_succs;
        succs[i][0]  = sc->blocks[i].succ[0];
        succs[i][1]  = sc->blocks[i].succ[1];
    }
    if (!jit_sub_cfg_verify_dag_rpo(sc->num_blocks, num_succs, succs,
                                    rpo_rev, out_rpo_cnt, reachable)) {
        return FALSE;
    }
    for (i = 0; i < sc->num_blocks; i++) {
        sc->blocks[i].is_reachable = reachable[i];
    }
    return TRUE;
}

static bool
sub_op_is_bool_consumer(const OP *op)
{
    if (!op) return FALSE;
    if (op->op_type == OP_COND_EXPR || op->op_type == OP_NOT) {
        return TRUE;
    }
    if ((op->op_type == OP_AND || op->op_type == OP_OR)
        && (op->op_flags & OPf_WANT) == OPf_WANT_VOID) {
        return TRUE;
    }
    return FALSE;
}

static bool
sub_op_clears_stack(const OP *op)
{
    if (!op) return FALSE;
    return op->op_type == OP_NEXTSTATE || op->op_type == OP_UNSTACK
           || op->op_type == OP_ENTER || op->op_type == OP_LEAVE;
}

static JitType
sub_merge_val_types(JitType a, JitType b, bool bool_ctx)
{
    if (a == JT_VOID) return b;
    if (b == JT_VOID) return a;
    if (bool_ctx) return JT_BOOL;
    if (a == b) return a;
    if ((a == JT_I64 && b == JT_F64) || (a == JT_F64 && b == JT_I64)) return JT_F64;
    if ((a == JT_SV && (b == JT_I64 || b == JT_F64))
        || (b == JT_SV && (a == JT_I64 || a == JT_F64))) {
        return (a == JT_SV) ? b : a;
    }
    return JT_VOID;
}

static bool
sub_infer_types(pTHX_ SubCtx *sc, const U16 *rpo_rev, U16 rpo_cnt)
{
    AV *args_av = GvAV(PL_defgv);
    SSize_t actual_argc;
    U8 i;
    int iter;
    bool changed = TRUE;

    if (!args_av
        || (SvFLAGS(args_av) & (SVTYPEMASK | SVs_GMG | SVs_SMG | SVs_RMG | SVf_AMAGIC)) != SVt_PVAV) {
        return FALSE;
    }
    actual_argc = AvFILLp(args_av) + 1;
    if (actual_argc < 0) actual_argc = 0;
    if (!sc->is_variadic && actual_argc != (SSize_t)sc->argc) {
        return FALSE;
    }
    if (actual_argc > 0 && !AvARRAY(args_av)) {
        return FALSE;
    }

    sc->min_argc = sc->is_variadic ? 0 : sc->argc;
    for (i = 0; i < sc->argc; i++) {
        SV *arg = ((SSize_t)i < actual_argc) ? AvARRAY(args_av)[i] : NULL;
        if (arg && SvGMAGICAL(arg)) return FALSE;
        if (sc->vars[i].must_be_sv || sc->uses_defav || !arg) {
            sc->vars[i].type = JT_SV;
        }
        else if ((SvFLAGS(arg) & (JIT_SV_READ_IV_MASK | SVf_NOK | SVf_POK)) == JIT_SV_READ_IV_EXPECT) {
            sc->vars[i].type = JT_I64;
            if ((U8)(i + 1) > sc->min_argc) sc->min_argc = (U8)(i + 1);
        }
        else if ((SvFLAGS(arg) & (JIT_SV_READ_NV_MASK | SVf_POK)) == JIT_SV_READ_NV_EXPECT) {
            sc->vars[i].type = JT_F64;
            if ((U8)(i + 1) > sc->min_argc) sc->min_argc = (U8)(i + 1);
        }
        else {
            sc->vars[i].type = JT_SV;
        }
    }

    sc->ret_type = JT_VOID;

    for (iter = 0; iter < 8 && changed; iter++) {
        I32 r_i;
        changed = FALSE;

        for (r_i = (I32)rpo_cnt - 1; r_i >= 0; r_i--) {
            U16 bb = rpo_rev[r_i];
            SubBlock *blk = &sc->blocks[bb];
            OP *start = blk->leader_op;
            OP *op;
            JitType tstk[JIT_SUB_MAX_STACK];
            I32 lval_v[JIT_SUB_MAX_STACK];
            int tsp = 0;
            bool terminated = FALSE;

            blk->in_val_type = JT_VOID;
            if (bb != 0 && !sub_op_clears_stack(start)) {
                U16 p_i;
                bool bool_ctx = sub_op_is_bool_consumer(start);
                bool any_val = FALSE, any_void = FALSE;
                JitType merged = JT_VOID;
                for (p_i = 0; p_i < blk->num_preds; p_i++) {
                    const SubBlock *pb = &sc->blocks[blk->preds[p_i]];
                    U8 k;
                    if (!pb->is_reachable) continue;
                    if (pb->num_succs == 1 && pb->succ[0] == bb) {
                        if (pb->infer_out_type == JT_VOID) any_void = TRUE;
                        else {
                            any_val = TRUE;
                            merged = sub_merge_val_types(merged, pb->infer_out_type, bool_ctx);
                        }
                    }
                    else if (pb->num_succs == 2) {
                        for (k = 0; k < 2; k++) {
                            if (pb->succ[k] != bb) continue;
                            if (pb->infer_branch_type[k] == JT_VOID) any_void = TRUE;
                            else {
                                any_val = TRUE;
                                merged = sub_merge_val_types(merged, pb->infer_branch_type[k], bool_ctx);
                            }
                        }
                    }
                }
                if (any_val && !any_void && merged != JT_VOID) {
                    blk->in_val_type = merged;
                    tstk[0]   = merged;
                    lval_v[0] = -1;
                    tsp = 1;
                }
            }

            for (op = start; op != NULL; op = op->op_next) {
                OPCODE t;
                if (op != start && sub_find_block(sc, op) >= 0) {
                    JitType ot = (tsp == 1) ? tstk[0] : JT_VOID;
                    if (blk->infer_out_type != ot) {
                        blk->infer_out_type = ot;
                        changed = TRUE;
                    }
                    terminated = TRUE;
                    break;
                }
                t = op->op_type;
                switch (t) {
                case OP_NEXTSTATE: case OP_UNSTACK: case OP_ENTER: case OP_LEAVE:
                    tsp = 0;
                    break;
                case OP_AND: case OP_OR: case OP_COND_EXPR: {
                    JitType b0 = JT_VOID, b1 = JT_VOID;
                    if (tsp == 1 && (op->op_flags & OPf_WANT) != OPf_WANT_VOID
                        && (op->op_flags & OPf_WANT) != OPf_WANT_LIST) {
                        if (t == OP_AND) {
                            OP *nxt = op->op_next;
                            b1 = sub_op_is_bool_consumer(nxt) ? JT_BOOL : tstk[0];
                        }
                        else if (t == OP_OR) {
                            OP *nxt = op->op_next;
                            b0 = sub_op_is_bool_consumer(nxt) ? JT_BOOL : tstk[0];
                        }
                    }
                    if (blk->infer_branch_type[0] != b0 || blk->infer_branch_type[1] != b1) {
                        blk->infer_branch_type[0] = b0;
                        blk->infer_branch_type[1] = b1;
                        changed = TRUE;
                    }
                    tsp = 0;
                    terminated = TRUE;
                    break;
                }
                case OP_CONST: {
                    JitType ct = JT_I64;
                    if (tsp < JIT_SUB_MAX_STACK
                        && sub_const_info(aTHX_ op, &ct, NULL, NULL, NULL)) {
                        tstk[tsp] = ct;
                        lval_v[tsp] = -1;
                        tsp++;
                    }
                    break;
                }
                case OP_PADSV: {
                    I32 v = sub_find_var(sc, op->op_targ);
                    if (v >= 0 && tsp < JIT_SUB_MAX_STACK) {
                        JitType vt = sc->vars[v].type;
                        tstk[tsp] = (vt == JT_VOID) ? JT_I64 : vt;
                        lval_v[tsp] = (op->op_flags & OPf_MOD) ? v : -1;
                        tsp++;
                    }
                    break;
                }
                case OP_MULTIDEREF: {
                    JitSubMderefPlan mp;
                    if (sub_decode_multideref(aTHX_ op, &mp)) {
                        if (mp.is_mod && !mp.is_defer && op->op_next
                            && op->op_next->op_type == OP_SASSIGN) {
                            OP *sa = op->op_next;
                            if (tsp >= 1 && (sa->op_flags & OPf_WANT) == OPf_WANT_VOID) {
                                tsp--;
                            }
                            else if (tsp >= 1) {
                                lval_v[tsp - 1] = -1;
                            }
                            op = sa;
                        }
                        else if (tsp < JIT_SUB_MAX_STACK) {
                            tstk[tsp] = mp.is_exists ? JT_BOOL : JT_SV;
                            lval_v[tsp] = -1;
                            tsp++;
                        }
                    }
                    break;
                }
                case OP_AELEMFAST:
                case OP_AELEMFAST_LEX:
                case OP_SHIFT:
                case OP_UNDEF:
                    if (tsp < JIT_SUB_MAX_STACK) {
                        tstk[tsp] = JT_SV;
                        lval_v[tsp] = -1;
                        tsp++;
                    }
                    break;
                case OP_PADAV:
                    if (tsp < JIT_SUB_MAX_STACK) {
                        tstk[tsp] = (op->op_flags & OPf_REF)
                                    ? JT_AV
                                    : ((op->op_private & OPpTRUEBOOL) ? JT_BOOL : JT_I64);
                        lval_v[tsp] = -1;
                        tsp++;
                    }
                    break;
                case OP_RV2AV: {
                    OP *kid = (op->op_flags & OPf_KIDS) ? cUNOPx(op)->op_first : NULL;
                    bool is_defgv = (kid != NULL && kid->op_type == OP_GV
                                     && OpSIBLING(kid) == NULL
                                     && cGVOPx_gv(kid) == PL_defgv);
                    JitType rt = (op->op_flags & OPf_REF)
                                 ? JT_AV
                                 : ((op->op_private & OPpTRUEBOOL) ? JT_BOOL : JT_I64);
                    if (is_defgv) {
                        if (tsp < JIT_SUB_MAX_STACK) {
                            tstk[tsp] = rt;
                            lval_v[tsp] = -1;
                            tsp++;
                        }
                    }
                    else if (tsp >= 1) {
                        tstk[tsp - 1] = rt;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                }
                case OP_RV2HV:
                    if (tsp >= 1) {
                        tstk[tsp - 1] = JT_HV;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_AV2ARYLEN:
                    if (tsp >= 1) {
                        if (tstk[tsp - 1] != JT_AV) return FALSE;
                        tstk[tsp - 1] = JT_I64;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_AELEM:
                    if (tsp >= 2) {
                        if (tstk[tsp - 2] != JT_AV || tstk[tsp - 1] == JT_F64) {
                            return FALSE;
                        }
                        tsp--;
                        tstk[tsp - 1] = JT_SV;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_HELEM:
                    if (tsp >= 2) {
                        if (tstk[tsp - 2] != JT_HV || tstk[tsp - 1] != JT_SV) {
                            return FALSE;
                        }
                        tsp--;
                        tstk[tsp - 1] = JT_SV;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_UC:
                case OP_LC:
                    if (tsp >= 1) {
                        tstk[tsp - 1] = JT_SV;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_TRANS:
                case OP_TRANSR:
                    if ((op->op_flags & OPf_STACKED) && tsp >= 1) {
                        tsp--;
                    }
                    if (t == OP_TRANSR) {
                        if (tsp < JIT_SUB_MAX_STACK) {
                            tstk[tsp] = JT_SV;
                            lval_v[tsp] = -1;
                            tsp++;
                        }
                    }
                    else if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                        if (tsp < JIT_SUB_MAX_STACK) {
                            tstk[tsp] = JT_I64;
                            lval_v[tsp] = -1;
                            tsp++;
                        }
                    }
                    break;
                case OP_SUBST: {
                    U16 si;
                    if (tsp >= 1) tsp--;
                    if ((op->op_flags & OPf_STACKED) && tsp >= 1) tsp--;
                    for (si = 0; si < sc->num_subst_specs; si++) {
                        if (sc->subst_ops[si] == op) {
                            U8 rm = sc->subst_specs[si].ret_mode;
                            if (rm == JIT_SUBST_RET_BOOL && tsp < JIT_SUB_MAX_STACK) {
                                tstk[tsp] = JT_BOOL;
                                lval_v[tsp] = -1;
                                tsp++;
                            }
                            else if (rm == JIT_SUBST_RET_SV_R && tsp < JIT_SUB_MAX_STACK) {
                                tstk[tsp] = JT_SV;
                                lval_v[tsp] = -1;
                                tsp++;
                            }
                            break;
                        }
                    }
                    break;
                }
                case OP_SUBSTR:
                case OP_SUBSTR_LEFT: {
                    int argc = sub_listop_argc(op);
                    if (tsp >= argc && (argc == 2 || argc == 3)) {
                        tsp -= argc;
                        tstk[tsp] = JT_SV;
                        lval_v[tsp] = -1;
                        tsp++;
                    }
                    break;
                }
                case OP_INDEX: {
                    int argc = sub_listop_argc(op);
                    if (tsp >= argc && (argc == 2 || argc == 3)) {
                        tsp -= argc;
                        tstk[tsp] = (op->op_private & OPpTRUEBOOL) ? JT_BOOL : JT_I64;
                        lval_v[tsp] = -1;
                        tsp++;
                    }
                    break;
                }
                case OP_ADD: case OP_SUBTRACT: case OP_MULTIPLY: case OP_DIVIDE:
                case OP_I_ADD: case OP_I_SUBTRACT: case OP_I_MULTIPLY:
                case OP_I_DIVIDE: case OP_I_MODULO:
                    if (tsp >= 2) {
                        JitType lt = tstk[tsp - 2];
                        JitType rt = tstk[tsp - 1];
                        JitType res_t;
                        bool is_i_op = (t == OP_I_ADD || t == OP_I_SUBTRACT
                                        || t == OP_I_MULTIPLY || t == OP_I_DIVIDE
                                        || t == OP_I_MODULO);
                        if (!is_i_op && (t == OP_DIVIDE || lt == JT_F64 || rt == JT_F64)) {
                            res_t = JT_F64;
                        }
                        else {
                            res_t = JT_I64;
                        }
                        if ((op->op_flags & OPf_STACKED) && lval_v[tsp - 2] >= 0) {
                            I32 lv = lval_v[tsp - 2];
                            if (sc->vars[lv].type != res_t) {
                                sc->vars[lv].type = res_t;
                                changed = TRUE;
                            }
                        }
                        tsp -= 2;
                        if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                            tstk[tsp] = res_t;
                            lval_v[tsp] = -1;
                            tsp++;
                        }
                    }
                    break;
                case OP_BIT_AND: case OP_BIT_OR: case OP_BIT_XOR:
                case OP_NBIT_AND: case OP_NBIT_OR: case OP_NBIT_XOR:
                case OP_LEFT_SHIFT: case OP_RIGHT_SHIFT:
                    if (tsp >= 2) {
                        if ((op->op_flags & OPf_STACKED) && lval_v[tsp - 2] >= 0) {
                            I32 lv = lval_v[tsp - 2];
                            if (sc->vars[lv].type != JT_I64) {
                                sc->vars[lv].type = JT_I64;
                                changed = TRUE;
                            }
                        }
                        tsp -= 2;
                        if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                            tstk[tsp] = JT_I64;
                            lval_v[tsp] = -1;
                            tsp++;
                        }
                    }
                    break;
                case OP_COMPLEMENT:
                case OP_NCOMPLEMENT:
                    if (tsp >= 1) {
                        if ((op->op_flags & OPf_WANT) == OPf_WANT_VOID) {
                            tsp--;
                        }
                        else {
                            tstk[tsp - 1] = JT_I64;
                            lval_v[tsp - 1] = -1;
                        }
                    }
                    break;
                case OP_NEGATE:
                case OP_I_NEGATE:
                    if (tsp >= 1) {
                        JitType res_t = (t == OP_NEGATE && tstk[tsp - 1] == JT_F64)
                                        ? JT_F64 : JT_I64;
                        tstk[tsp - 1] = res_t;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_LT: case OP_LE: case OP_GT: case OP_GE: case OP_EQ: case OP_NE:
                case OP_I_LT: case OP_I_LE: case OP_I_GT: case OP_I_GE: case OP_I_EQ: case OP_I_NE:
                case OP_SEQ: case OP_SNE: case OP_SLT: case OP_SLE: case OP_SGT: case OP_SGE:
                    if (tsp >= 2) {
                        tsp -= 2;
                        tstk[tsp] = JT_BOOL;
                        lval_v[tsp] = -1;
                        tsp++;
                    }
                    break;
                case OP_NOT:
                case OP_DEFINED:
                    if (tsp >= 1) {
                        tstk[tsp - 1] = JT_BOOL;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_REF:
                    if (tsp >= 1) {
                        tstk[tsp - 1] = (op->op_private & OPpTRUEBOOL) ? JT_BOOL : JT_SV;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_ISA:
                    if (tsp >= 2) {
                        tsp -= 2;
                        tstk[tsp] = JT_BOOL;
                        lval_v[tsp] = -1;
                        tsp++;
                    }
                    break;
                case OP_BLESSED:
                case OP_REFTYPE:
                    if (tsp >= 1) {
                        tstk[tsp - 1] = JT_SV;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_LENGTH:
                case OP_ORD:
                    if (tsp >= 1) {
                        tstk[tsp - 1] = (t == OP_LENGTH && (op->op_private & OPpTRUEBOOL))
                                        ? JT_BOOL : JT_I64;
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_DOR:
                    if (tsp >= 1) {
                        OP *rhs = cLOGOPx(op)->op_other;
                        if (tstk[tsp - 1] == JT_SV && rhs && rhs->op_type == OP_PADSV) {
                            I32 rv = sub_find_var(sc, rhs->op_targ);
                            if (rv >= 0 && (sc->vars[rv].type == JT_I64 || sc->vars[rv].type == JT_F64)) {
                                tstk[tsp - 1] = sc->vars[rv].type;
                            }
                        }
                        lval_v[tsp - 1] = -1;
                    }
                    break;
                case OP_PADSV_STORE: {
                    I32 v = sub_find_var(sc, op->op_targ);
                    if (v >= 0 && tsp >= 1) {
                        JitType rt = tstk[tsp - 1];
                        if (sc->vars[v].type == JT_VOID) {
                            sc->vars[v].type = rt;
                            changed = TRUE;
                        }
                        else if (rt == JT_F64 && sc->vars[v].type == JT_I64) {
                            sc->vars[v].type = JT_F64;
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
                        JitType rt = tstk[tsp - 2];
                        I32 lv = lval_v[tsp - 1];
                        if (lv >= 0) {
                            if (sc->vars[lv].type == JT_VOID) {
                                sc->vars[lv].type = rt;
                                changed = TRUE;
                            }
                            else if (rt == JT_F64 && sc->vars[lv].type == JT_I64) {
                                sc->vars[lv].type = JT_F64;
                                changed = TRUE;
                            }
                        }
                        tsp -= 2;
                        if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                            tstk[tsp] = rt;
                            lval_v[tsp] = -1;
                            tsp++;
                        }
                    }
                    break;
                case OP_ENTERSUB:
                    if (tsp >= sc->argc) {
                        JitType rt = (sc->ret_type != JT_VOID) ? sc->ret_type : JT_I64;
                        tsp -= sc->argc;
                        tstk[tsp] = rt;
                        lval_v[tsp] = -1;
                        tsp++;
                    }
                    break;
                case OP_RETURN:
                case OP_LEAVESUB:
                    if (tsp >= 1) {
                        JitType rt = tstk[tsp - 1];
                        if (rt == JT_I64 || rt == JT_F64 || rt == JT_SV || rt == JT_BOOL) {
                            if (sc->ret_type == JT_VOID) {
                                sc->ret_type = rt;
                                changed = TRUE;
                            }
                            else if (rt == JT_F64 && sc->ret_type == JT_I64) {
                                sc->ret_type = JT_F64;
                                changed = TRUE;
                            }
                            else if (rt == JT_BOOL && sc->ret_type != JT_BOOL) {
                                return FALSE;
                            }
                            else if (sc->ret_type == JT_BOOL && rt != JT_BOOL) {
                                return FALSE;
                            }
                            else if (rt == JT_SV && sc->ret_type != JT_SV) {
                                /* Mixed SV and numeric return: if numeric, unbox SV on return */
                            }
                        }
                    }
                    terminated = TRUE;
                    break;
                default:
                    break;
                }
                if (terminated) {
                    break;
                }
            }
        }
    }

    if (changed) {
        return FALSE;
    }
    if (sc->ret_type != JT_I64 && sc->ret_type != JT_F64
        && sc->ret_type != JT_SV && sc->ret_type != JT_BOOL) {
        return FALSE;
    }
    for (i = 0; i < sc->num_vars; i++) {
        if (i >= sc->argc && i < JIT_SUB_MAX_ARGS) continue;
        if (sc->vars[i].type == JT_VOID) {
            return FALSE;
        }
    }
    return TRUE;
}

static ir_type
sub_jit_to_ir_type(JitType t)
{
    if (t == JT_I64) return IR_I64;
    if (t == JT_F64) return IR_DOUBLE;
    if (t == JT_BOOL) return IR_BOOL;
    return IR_ADDR;
}

static void
sub_sv_fail(ir_ctx *ctx, void *fail_ctx)
{
    (void)fail_ctx;
    ir_RETURN(ir_CONST_BOOL(0));
}

static JitSvEmit
sub_sv_emitter(ir_ctx *ctx, ir_ref thx_ref)
{
    JitSvEmit e;
    e.ctx       = ctx;
    e.thx_ref   = thx_ref;
    e.emit_fail = sub_sv_fail;
    e.fail_ctx  = NULL;
    return e;
}

static ir_ref
sub_emit_i64_to_f64_exact(ir_ctx *ctx, ir_ref iv)
{
    JitSvEmit e = sub_sv_emitter(ctx, IR_UNUSED);
    return jit_sv_emit_i64_to_f64_exact(&e, iv);
}

static bool
sub_emit_bail_if(ir_ctx *ctx, ir_ref cond)
{
    if (IR_IS_CONST_REF(cond)) {
        return ctx->ir_base[cond].val.b ? FALSE : TRUE;
    }
    {
        ir_ref if_bad = ir_IF(cond);
        ir_IF_TRUE_cold(if_bad);
        ir_RETURN(ir_CONST_BOOL(0));
        ir_IF_FALSE(if_bad);
    }
    return TRUE;
}

static ir_ref
sub_emit_unbox_iv(ir_ctx *ctx, ir_ref sv)
{
    JitSvEmit e = sub_sv_emitter(ctx, IR_UNUSED);
    return jit_sv_emit_unbox_iv(&e, sv);
}

static ir_ref
sub_emit_unbox_nv(ir_ctx *ctx, ir_ref sv)
{
    JitSvEmit e = sub_sv_emitter(ctx, IR_UNUSED);
    return jit_sv_emit_unbox_nv(&e, sv, TRUE, TRUE);
}

static ir_ref
sub_emit_sv_truthy(ir_ctx *ctx, ir_ref thx_ref, ir_ref sv)
{
    JitSvEmit e = sub_sv_emitter(ctx, thx_ref);
    return jit_sv_emit_truthy(&e, sv);
}

static ir_ref
sub_emit_rv_to_container(ir_ctx *ctx, ir_ref thx_ref, ir_ref sv, bool is_hv)
{
    JitSvEmit e = sub_sv_emitter(ctx, thx_ref);
    return jit_sv_emit_rv_to_container(&e, sv, is_hv, FALSE, TRUE);
}

static ir_ref
sub_emit_pad_container(ir_ctx *ctx, ir_ref sv, bool is_hv)
{
    JitSvEmit e = sub_sv_emitter(ctx, IR_UNUSED);
    return jit_sv_emit_pad_container(&e, sv, is_hv);
}

static ir_ref
sub_emit_hv_fetch_const(ir_ctx *ctx, ir_ref thx_ref, ir_ref hv, SV *ksv,
                        ir_ref scratch_sv_slot, bool is_exists)
{
    JitSvEmit e = sub_sv_emitter(ctx, thx_ref);
    return jit_sv_emit_hv_fetch_const(&e, hv, ksv, scratch_sv_slot, is_exists);
}

static ir_ref
sub_emit_av_fetch(ir_ctx *ctx, ir_ref thx_ref, ir_ref av, ir_ref idx)
{
    JitSvEmit e = sub_sv_emitter(ctx, thx_ref);
    return jit_sv_emit_av_fetch(&e, av, idx, FALSE, FALSE);
}

static ir_ref
sub_emit_cmp_i64(ir_ctx *ctx, OPCODE t, ir_ref a, ir_ref b)
{
    switch (t) {
    case OP_LT: case OP_I_LT: return ir_LT(a, b);
    case OP_LE: case OP_I_LE: return ir_LE(a, b);
    case OP_GT: case OP_I_GT: return ir_GT(a, b);
    case OP_GE: case OP_I_GE: return ir_GE(a, b);
    case OP_EQ: case OP_I_EQ: return ir_EQ(a, b);
    case OP_NE: case OP_I_NE: return ir_NE(a, b);
    default: return ir_CONST_BOOL(0);
    }
}

static ir_ref
sub_emit_cmp_f64(ir_ctx *ctx, OPCODE t, ir_ref a, ir_ref b)
{
    switch (t) {
    case OP_LT: return ir_LT(a, b);
    case OP_LE: return ir_LE(a, b);
    case OP_GT: return ir_GT(a, b);
    case OP_GE: return ir_GE(a, b);
    case OP_EQ: return ir_EQ(a, b);
    case OP_NE: return ir_NE(a, b);
    default: return ir_CONST_BOOL(0);
    }
}

static bool
sub_var_read_in_op(pTHX_ const OP *op, PADOFFSET padix)
{
    switch (op->op_type) {
    case OP_PADSV:
    case OP_AELEMFAST_LEX:
        return (op->op_targ == padix) ? TRUE : FALSE;
    case OP_MULTIDEREF: {
        JitSubMderefPlan mp;
        U16 s;
        if (!sub_decode_multideref(aTHX_ (OP *)op, &mp)) {
            return TRUE;
        }
        for (s = 0; s < mp.num_steps; s++) {
            if (mp.steps[s].root_padix == padix
                || mp.steps[s].idx_padix == padix) {
                return TRUE;
            }
        }
        return FALSE;
    }
    case OP_MULTICONCAT:
        return TRUE;
    default:
        return FALSE;
    }
}

static bool
sub_var_used_after(pTHX_ const SubCtx *sc, U16 b_idx, const OP *after_op,
                   PADOFFSET padix)
{
    bool vis[JIT_SUB_MAX_BLOCKS];
    U16  q[JIT_SUB_MAX_BLOCKS];
    U16  qh = 0, qt = 0;
    const OP *o;
    U8 k;

    for (o = after_op ? after_op->op_next : NULL; o != NULL; o = o->op_next) {
        if (sub_find_block(sc, o) >= 0) break;
        if (sub_var_read_in_op(aTHX_ o, padix)) return TRUE;
        if (o->op_type == OP_RETURN || o->op_type == OP_LEAVESUB) break;
    }

    memset(vis, 0, sizeof(vis));
    for (k = 0; k < sc->blocks[b_idx].num_succs; k++) {
        U16 nb = sc->blocks[b_idx].succ[k];
        if (nb < sc->num_blocks && !vis[nb]) {
            vis[nb] = TRUE;
            q[qt++] = nb;
        }
    }
    while (qh < qt) {
        U16 cur = q[qh++];
        const SubBlock *cb = &sc->blocks[cur];
        for (o = cb->leader_op; o != NULL; o = o->op_next) {
            if (o != cb->leader_op && sub_find_block(sc, o) >= 0) break;
            if (sub_var_read_in_op(aTHX_ o, padix)) return TRUE;
            if (o->op_type == OP_RETURN || o->op_type == OP_LEAVESUB) break;
        }
        for (k = 0; k < cb->num_succs; k++) {
            U16 nb = cb->succ[k];
            if (nb < sc->num_blocks && !vis[nb]) {
                vis[nb] = TRUE;
                q[qt++] = nb;
            }
        }
    }
    return FALSE;
}

static void *
sub_compile_inner(pTHX_ SubCtx *sc, JitRegion *reg, const U16 *rpo_rev, U16 rpo_cnt)
{
    ir_ctx ctx_s;
    ir_ctx *ctx = &ctx_s;
    ir_ref thx_ref = IR_UNUSED;
    ir_ref param_refs[JIT_SUB_MAX_ARGS];
    ir_ref argc_ref, depth_ref, out_ret_ref;
    ir_ref scratch_slot, rec_ret_slot = IR_UNUSED;
    ir_ref sig_v, if_stop;
    U16    pin_cursor = 0;
    U16    isa_pic_cursor = 0;
    uint32_t dom[JIT_SUB_MAX_BLOCKS];
    struct {
        U16    bb_id;
        U8     kind; /* 1=rv_hv, 2=rv_av, 3=hv_const */
        ir_ref op1;
        void  *key_sv;
        ir_ref res;
    } rcache[32];
    U16 n_rcache = 0;
    int p_num = 1;
    I32 r_i;
    U8 a_i;
    void *inner_fn;

    /* Compute dominator bitmasks over the acyclic RPO DAG */
    memset(dom, 0, sizeof(dom));
    dom[0] = 1U;
    for (r_i = (I32)rpo_cnt - 1; r_i >= 0; r_i--) {
        U16 b = rpo_rev[r_i];
        if (b == 0) continue;
        {
            const SubBlock *bb = &sc->blocks[b];
            uint32_t d = 0xFFFFFFFFU;
            U16 p_i;
            for (p_i = 0; p_i < bb->num_preds; p_i++) {
                d &= dom[bb->preds[p_i]];
            }
            dom[b] = d | (1U << b);
        }
    }

    ir_init(ctx, JIT_SUB_IR_FLAGS, 128, 512);
    ctx->mflags   = jit_codegen_cpu_mflags();
    ctx->ret_type = IR_BOOL;

    ir_START();
#ifdef MULTIPLICITY
    thx_ref = ir_PARAM(IR_ADDR, "thx", p_num++);
#endif
    for (a_i = 0; a_i < sc->argc; a_i++) {
        param_refs[a_i] = ir_PARAM(sub_jit_to_ir_type(sc->vars[a_i].type), "arg", p_num++);
    }
    argc_ref    = ir_PARAM(IR_I64, "argc", p_num++);
    depth_ref   = ir_PARAM(IR_I64, "depth_rem", p_num++);
    out_ret_ref = ir_PARAM(IR_ADDR, "out_ret", p_num++);
    (void)argc_ref;

    scratch_slot = ir_ALLOCA(ir_CONST_I32(8));
    if (sc->has_self_rec) {
        rec_ret_slot = ir_ALLOCA(ir_CONST_I32(8));
    }

    /* Depth & pending-signal check on entry */
    sig_v   = ir_LOAD_I32(JIT_SUB_PL_ADDR(thx_ref, sig_pending));
    if_stop = ir_IF(ir_OR_B(ir_LE(depth_ref, ir_CONST_I64(0)),
                            ir_NE(sig_v, ir_CONST_I32(0))));
    ir_IF_TRUE_cold(if_stop);
    ir_RETURN(ir_CONST_BOOL(0));
    ir_IF_FALSE(if_stop);

    for (r_i = (I32)rpo_cnt - 1; r_i >= 0; r_i--) {
        U16 b_idx = rpo_rev[r_i];
        SubBlock *bb = &sc->blocks[b_idx];
        ir_ref cur_vars[JIT_SUB_MAX_VARS];
        SubStk stk[JIT_SUB_MAX_STACK];
        int sp = 0;
        SubMark marks[JIT_SUB_MAX_MARKS];
        int mark_sp = 0;
        OP *op;
        U16 v;
        bool terminated = FALSE;
        U8 cur_shifts = sc->init_shifts;
        bool did_mem_write = FALSE;
        ir_ref written_root_sv = IR_UNUSED;

        for (v = 0; v < JIT_SUB_MAX_VARS; v++) {
            cur_vars[v] = IR_UNUSED;
        }

        if (b_idx == 0) {
            for (a_i = 0; a_i < sc->argc; a_i++) {
                cur_vars[a_i] = param_refs[a_i];
            }
            if (sc->has_outer_vars) {
                ir_ref curpad = ir_LOAD_A(JIT_SUB_PL_ADDR(thx_ref, curpad));
                for (v = JIT_SUB_MAX_ARGS; v < sc->num_vars; v++) {
                    if (sc->vars[v].is_outer) {
                        ir_ref osv = ir_LOAD_A(ir_ADD_OFFSET(
                            curpad, (intptr_t)(sc->vars[v].padix * sizeof(SV *))));
                        ir_ref if_null = ir_IF(ir_EQ(osv, ir_CONST_ADDR(NULL)));
                        ir_ref f, if_gmg;
                        ir_IF_TRUE_cold(if_null);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_null);
                        f = ir_LOAD_U32(ir_ADD_OFFSET(osv, (intptr_t)JIT_OFF_SV_FLAGS));
                        if_gmg = ir_IF(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVs_GMG)),
                                             ir_CONST_U32(0)));
                        ir_IF_TRUE_cold(if_gmg);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_gmg);
                        cur_vars[v] = osv;
                    }
                }
            }
        }
        else {
            ir_ref pred_ends[JIT_SUB_MAX_PREDS * 2];
            ir_ref pred_vals[JIT_SUB_MAX_PREDS * 2];
            U16    pred_blks[JIT_SUB_MAX_PREDS * 2];
            U16 n_in = 0;
            U16 p_i;
            bool all_have_val = (bb->in_val_type != JT_VOID);
            bool shifts_ok = TRUE;
            for (p_i = 0; p_i < bb->num_preds; p_i++) {
                U16 pid = bb->preds[p_i];
                const SubBlock *pb = &sc->blocks[pid];
                if (pb->num_succs == 1 && pb->succ[0] == b_idx) {
                    if (pb->out_end != IR_UNUSED && n_in < JIT_SUB_MAX_PREDS * 2) {
                        pred_ends[n_in] = pb->out_end;
                        pred_vals[n_in] = pb->out_val;
                        pred_blks[n_in] = pid;
                        if (pb->out_val == IR_UNUSED) all_have_val = FALSE;
                        n_in++;
                    }
                }
                else if (pb->num_succs == 2) {
                    U8 k;
                    for (k = 0; k < 2; k++) {
                        if (pb->succ[k] == b_idx && pb->out_branch_end[k] != IR_UNUSED
                            && n_in < JIT_SUB_MAX_PREDS * 2) {
                            pred_ends[n_in] = pb->out_branch_end[k];
                            pred_vals[n_in] = pb->out_branch_val[k];
                            pred_blks[n_in] = pid;
                            if (pb->out_branch_val[k] == IR_UNUSED) all_have_val = FALSE;
                            n_in++;
                        }
                    }
                }
            }
            if (n_in == 0) {
                ir_free(ctx);
                return NULL;
            }
            cur_shifts = sc->blocks[pred_blks[0]].out_shifts;
            mark_sp    = (int)sc->blocks[pred_blks[0]].out_mark_sp;
            for (p_i = 0; p_i < n_in; p_i++) {
                const SubBlock *pb = &sc->blocks[pred_blks[p_i]];
                if (pb->out_shifts != cur_shifts) shifts_ok = FALSE;
                if ((int)pb->out_mark_sp != mark_sp) {
                    ir_free(ctx);
                    return NULL;
                }
                if (pb->out_did_write) {
                    if (!did_mem_write) {
                        did_mem_write   = TRUE;
                        written_root_sv = pb->out_written_root;
                    }
                    else if (written_root_sv != pb->out_written_root) {
                        written_root_sv = IR_UNUSED;
                    }
                }
            }
            if (mark_sp == 1) {
                marks[0].stk_base    = 0;
                marks[0].is_return   = FALSE;
                marks[0].consumer_op = NULL;
            }
            else if (mark_sp != 0) {
                ir_free(ctx);
                return NULL;
            }
            if (!shifts_ok) {
                /* Disallow ambiguous shift offset across merge if shift/defav used later */
                cur_shifts = 255;
            }
            if (bb->in_val_type != JT_VOID && !all_have_val) {
                ir_free(ctx);
                return NULL;
            }
            if (n_in == 1) {
                U16 pid = pred_blks[0];
                ir_BEGIN(pred_ends[0]);
                for (v = 0; v < sc->num_vars; v++) {
                    if (v >= sc->argc && v < JIT_SUB_MAX_ARGS) continue;
                    cur_vars[v] = sc->blocks[pid].out_vars[v];
                }
                if (bb->in_val_type != JT_VOID) {
                    stk[0].ref      = pred_vals[0];
                    stk[0].type     = bb->in_val_type;
                    stk[0].is_lval  = FALSE;
                    stk[0].lval_var = -1;
                    sp = 1;
                }
            }
            else {
                ir_MERGE_N(n_in, pred_ends);
                for (v = 0; v < sc->num_vars; v++) {
                    ir_ref phi_in[JIT_SUB_MAX_PREDS * 2];
                    bool all_def = TRUE;
                    bool same = TRUE;
                    if (v >= sc->argc && v < JIT_SUB_MAX_ARGS) continue;
                    for (p_i = 0; p_i < n_in; p_i++) {
                        ir_ref pv = sc->blocks[pred_blks[p_i]].out_vars[v];
                        if (pv == IR_UNUSED) {
                            all_def = FALSE;
                            break;
                        }
                        phi_in[p_i] = pv;
                        if (p_i > 0 && pv != phi_in[0]) same = FALSE;
                    }
                    if (all_def) {
                        cur_vars[v] = same ? phi_in[0]
                            : ir_PHI_N(sub_jit_to_ir_type(sc->vars[v].type), n_in, phi_in);
                    }
                }
                if (bb->in_val_type != JT_VOID) {
                    bool same = TRUE;
                    for (p_i = 1; p_i < n_in; p_i++) {
                        if (pred_vals[p_i] != pred_vals[0]) { same = FALSE; break; }
                    }
                    stk[0].ref = same ? pred_vals[0]
                        : ir_PHI_N(sub_jit_to_ir_type(bb->in_val_type), n_in, pred_vals);
                    stk[0].type     = bb->in_val_type;
                    stk[0].is_lval  = FALSE;
                    stk[0].lval_var = -1;
                    sp = 1;
                }
            }
        }

        for (op = bb->leader_op; op != NULL; op = op->op_next) {
            OPCODE t;
            if (op != bb->leader_op && sub_find_block(sc, op) >= 0) {
                I32 tgt_b = sub_find_block(sc, op);
                JitType tgt_t = (tgt_b >= 0) ? sc->blocks[tgt_b].in_val_type : JT_VOID;
                if (mark_sp > 1 || (mark_sp == 1 && marks[0].stk_base != 0)) {
                    ir_free(ctx);
                    return NULL;
                }
                if (tgt_t != JT_VOID) {
                    ir_ref ov;
                    JitType ot;
                    if (sp != 1) {
                        ir_free(ctx);
                        return NULL;
                    }
                    ov = stk[0].ref;
                    ot = stk[0].type;
                    if (did_mem_write && ot != tgt_t) {
                        ir_free(ctx);
                        return NULL;
                    }
                    if (tgt_t == JT_BOOL) {
                        if (ot == JT_BOOL)     ;
                        else if (ot == JT_I64) ov = ir_NE(ov, ir_CONST_I64(0));
                        else if (ot == JT_F64) ov = ir_NE(ov, ir_CONST_DOUBLE(0.0));
                        else if (ot == JT_SV)  ov = sub_emit_sv_truthy(ctx, thx_ref, ov);
                        else { ir_free(ctx); return NULL; }
                    }
                    else if (tgt_t == JT_I64 && ot == JT_SV) {
                        ov = sub_emit_unbox_iv(ctx, ov);
                    }
                    else if (tgt_t == JT_F64 && ot == JT_SV) {
                        ov = sub_emit_unbox_nv(ctx, ov);
                    }
                    else if (tgt_t == JT_F64 && ot == JT_I64) {
                        ov = sub_emit_i64_to_f64_exact(ctx, ov);
                    }
                    else if (ot != tgt_t) {
                        ir_free(ctx);
                        return NULL;
                    }
                    bb->out_val = ov;
                }
                else {
                    if (sp != 0 && !sub_op_clears_stack(op)) {
                        ir_free(ctx);
                        return NULL;
                    }
                    bb->out_val = IR_UNUSED;
                }
                bb->out_end = ir_END();
                terminated = TRUE;
                break;
            }
            t = op->op_type;
            /* Atomicity: once a heap write occurred on this path, allow only infallible ops. */
            if (did_mem_write
                && t != OP_NULL && t != OP_NEXTSTATE && t != OP_ENTER
                && t != OP_LEAVE && t != OP_UNSTACK && t != OP_PUSHMARK
                && t != OP_CONST && t != OP_PADSV && t != OP_AELEMFAST
                && t != OP_UNDEF && t != OP_MULTIDEREF
                && t != OP_RETURN && t != OP_LEAVESUB) {
                ir_free(ctx);
                return NULL;
            }
            switch (t) {
            case OP_NULL:
            case OP_NEXTSTATE:
            case OP_ENTER:
            case OP_LEAVE:
            case OP_UNSTACK:
                sp = 0;
                break;

            case OP_CONST: {
                JitType ct = JT_I64;
                I64 iv = 0;
                double fv = 0.0;
                SV *sv = NULL;
                if (sp >= JIT_SUB_MAX_STACK
                    || !sub_const_info(aTHX_ op, &ct, &iv, &fv, &sv)) {
                    ir_free(ctx);
                    return NULL;
                }
                if (ct == JT_I64)      stk[sp].ref = ir_CONST_I64(iv);
                else if (ct == JT_F64) stk[sp].ref = ir_CONST_DOUBLE(fv);
                else                   stk[sp].ref = ir_CONST_ADDR(sv);
                stk[sp].type     = ct;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_PADSV: {
                I32 v_idx = sub_find_var(sc, op->op_targ);
                if (sp >= JIT_SUB_MAX_STACK || v_idx < 0 || cur_vars[v_idx] == IR_UNUSED) {
                    ir_free(ctx);
                    return NULL;
                }
                stk[sp].ref      = cur_vars[v_idx];
                stk[sp].type     = sc->vars[v_idx].type;
                stk[sp].is_lval  = (op->op_flags & OPf_MOD) ? TRUE : FALSE;
                stk[sp].lval_var = (op->op_flags & OPf_MOD) ? v_idx : -1;
                sp++;
                break;
            }

            case OP_PADSV_STORE: {
                I32 v_idx = sub_find_var(sc, op->op_targ);
                ir_ref rv;
                JitType rt, dt;
                if (sp < 1 || v_idx < 0) {
                    ir_free(ctx);
                    return NULL;
                }
                rv = stk[sp - 1].ref;
                rt = stk[sp - 1].type;
                dt = sc->vars[v_idx].type;
                if (dt == JT_I64 && rt == JT_SV) {
                    rv = sub_emit_unbox_iv(ctx, rv);
                    rt = JT_I64;
                }
                else if (dt == JT_F64 && rt == JT_SV) {
                    rv = sub_emit_unbox_nv(ctx, rv);
                    rt = JT_F64;
                }
                else if (dt == JT_F64 && rt == JT_I64) {
                    rv = sub_emit_i64_to_f64_exact(ctx, rv);
                    rt = JT_F64;
                }
                if (rt != dt) {
                    ir_free(ctx);
                    return NULL;
                }
                cur_vars[v_idx] = rv;
                if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                    stk[sp - 1].ref      = rv;
                    stk[sp - 1].type     = dt;
                    stk[sp - 1].is_lval  = FALSE;
                    stk[sp - 1].lval_var = -1;
                }
                else {
                    sp--;
                }
                break;
            }

            case OP_SASSIGN: {
                I32 lv;
                ir_ref rv;
                JitType rt, dt;
                if (sp < 2 || !stk[sp - 1].is_lval || stk[sp - 1].lval_var < 0) {
                    ir_free(ctx);
                    return NULL;
                }
                lv = stk[sp - 1].lval_var;
                if (sc->vars[lv].is_param || sc->vars[lv].is_outer) {
                    ir_free(ctx);
                    return NULL;
                }
                rv = stk[sp - 2].ref;
                rt = stk[sp - 2].type;
                dt = sc->vars[lv].type;
                if (dt == JT_I64 && rt == JT_SV)      { rv = sub_emit_unbox_iv(ctx, rv); rt = JT_I64; }
                else if (dt == JT_F64 && rt == JT_SV) { rv = sub_emit_unbox_nv(ctx, rv); rt = JT_F64; }
                else if (dt == JT_F64 && rt == JT_I64){ rv = sub_emit_i64_to_f64_exact(ctx, rv); rt = JT_F64; }
                if (rt != dt) {
                    ir_free(ctx);
                    return NULL;
                }
                cur_vars[lv] = rv;
                sp -= 2;
                if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                    stk[sp].ref      = rv;
                    stk[sp].type     = dt;
                    stk[sp].is_lval  = FALSE;
                    stk[sp].lval_var = -1;
                    sp++;
                }
                break;
            }

            case OP_MULTIDEREF: {
                JitSubMderefPlan mp;
                U16 s, fetch_steps;
                bool is_write;
                ir_ref cur_sv = IR_UNUSED;
                if (!sub_decode_multideref(aTHX_ op, &mp)) {
                    ir_free(ctx);
                    return NULL;
                }
                is_write = (mp.is_mod && !mp.is_defer) ? TRUE : FALSE;
                if (is_write) {
                    if (did_mem_write || sp < 1 || !op->op_next
                        || op->op_next->op_type != OP_SASSIGN
                        || sub_find_block(sc, op->op_next) >= 0) {
                        ir_free(ctx);
                        return NULL;
                    }
                }
                else if (sp >= JIT_SUB_MAX_STACK) {
                    ir_free(ctx);
                    return NULL;
                }
                if (did_mem_write) {
                    /* Only allow 1-step HV const read on the already-verified written root HV. */
                    bool ok_post = FALSE;
                    if (mp.num_steps == 2 && mp.steps[0].root_is_defgv
                        && mp.steps[1].kind == JIT_SMD_RV_HV && mp.steps[1].is_const_idx
                        && !mp.is_exists
                        && param_refs[mp.steps[0].av_const_idx] == written_root_sv) {
                        ok_post = TRUE;
                    }
                    else if (mp.num_steps == 1 && mp.steps[0].kind == JIT_SMD_RV_HV
                             && mp.steps[0].is_const_idx && !mp.is_exists
                             && mp.steps[0].root_padix != 0) {
                        I32 rv_v = sub_find_var(sc, mp.steps[0].root_padix);
                        if (rv_v >= 0 && cur_vars[rv_v] == written_root_sv) {
                            ok_post = TRUE;
                        }
                    }
                    if (!ok_post) {
                        ir_free(ctx);
                        return NULL;
                    }
                }
                fetch_steps = is_write ? (U16)(mp.num_steps - 1) : mp.num_steps;
                for (s = 0; s < fetch_steps; s++) {
                    const JitSubMdStep *st = &mp.steps[s];
                    bool is_hv = (st->kind == JIT_SMD_RV_HV || st->kind == JIT_SMD_PAD_HV);
                    bool is_pad_cont = (st->kind == JIT_SMD_PAD_HV || st->kind == JIT_SMD_PAD_AV);
                    bool is_last_exists = (mp.is_exists && s + 1 == mp.num_steps);
                    ir_ref rv_in, cont;
                    if (st->root_is_defgv) {
                        IV eff_idx = (IV)cur_shifts + st->av_const_idx;
                        if (eff_idx < 0 || eff_idx >= (IV)sc->argc
                            || sc->vars[eff_idx].type != JT_SV) {
                            ir_free(ctx);
                            return NULL;
                        }
                        cur_sv = param_refs[eff_idx];
                        continue;
                    }
                    if (st->root_padix != 0) {
                        I32 rv_v = sub_find_var(sc, st->root_padix);
                        if (rv_v < 0 || cur_vars[rv_v] == IR_UNUSED
                            || sc->vars[rv_v].type != JT_SV) {
                            ir_free(ctx);
                            return NULL;
                        }
                        rv_in = cur_vars[rv_v];
                    }
                    else {
                        rv_in = cur_sv;
                    }
                    {
                        U8 ck = is_pad_cont ? (is_hv ? 4 : 5) : (is_hv ? 1 : 2);
                        U16 ci;
                        cont = IR_UNUSED;
                        for (ci = 0; ci < n_rcache; ci++) {
                            if (rcache[ci].kind == ck && rcache[ci].op1 == rv_in
                                && (dom[b_idx] & (1U << rcache[ci].bb_id)) != 0) {
                                cont = rcache[ci].res;
                                break;
                            }
                        }
                        if (cont == IR_UNUSED) {
                            cont = is_pad_cont
                                ? sub_emit_pad_container(ctx, rv_in, is_hv)
                                : sub_emit_rv_to_container(ctx, thx_ref, rv_in, is_hv);
                            if (n_rcache < 32) {
                                rcache[n_rcache].bb_id  = b_idx;
                                rcache[n_rcache].kind   = ck;
                                rcache[n_rcache].op1    = rv_in;
                                rcache[n_rcache].key_sv = NULL;
                                rcache[n_rcache].res    = cont;
                                n_rcache++;
                            }
                        }
                    }
                    if (is_hv) {
                        if (!st->is_const_idx) {
                            I32 kv = sub_find_var(sc, st->idx_padix);
                            ir_ref ok_f, if_fail_f;
                            if (kv < 0 || cur_vars[kv] == IR_UNUSED
                                || sc->vars[kv].type != JT_SV) {
                                ir_free(ctx);
                                return NULL;
                            }
                            if (!is_last_exists) {
#ifdef MULTIPLICITY
                                ok_f = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                                                 thx_ref, cont, cur_vars[kv],
                                                 ir_CONST_U32(0), scratch_slot);
#else
                                ok_f = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                                                 cont, cur_vars[kv],
                                                 ir_CONST_U32(0), scratch_slot);
#endif
                                if_fail_f = ir_IF(ir_EQ(ok_f, ir_CONST_BOOL(0)));
                                ir_IF_TRUE_cold(if_fail_f);
                                ir_RETURN(ir_CONST_BOOL(0));
                                ir_IF_FALSE(if_fail_f);
                                cur_sv = ir_LOAD_A(scratch_slot);
                            }
                            else {
#ifdef MULTIPLICITY
                                ok_f = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                                                 thx_ref, cont, cur_vars[kv],
                                                 ir_CONST_U32(0), scratch_slot);
#else
                                ok_f = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                                                 cont, cur_vars[kv],
                                                 ir_CONST_U32(0), scratch_slot);
#endif
                                if_fail_f = ir_IF(ir_EQ(ok_f, ir_CONST_BOOL(0)));
                                ir_IF_TRUE_cold(if_fail_f);
                                ir_RETURN(ir_CONST_BOOL(0));
                                ir_IF_FALSE(if_fail_f);
                                cur_sv = ir_NE(ir_LOAD_I64(scratch_slot), ir_CONST_I64(0));
                            }
                        }
                        else if (!is_last_exists) {
                            U16 ci;
                            cur_sv = IR_UNUSED;
                            if (!sc->has_container_write) {
                                for (ci = 0; ci < n_rcache; ci++) {
                                    if (rcache[ci].kind == 3 && rcache[ci].op1 == cont
                                        && rcache[ci].key_sv == (void *)st->key_sv
                                        && (dom[b_idx] & (1U << rcache[ci].bb_id)) != 0) {
                                        cur_sv = rcache[ci].res;
                                        break;
                                    }
                                }
                            }
                            if (cur_sv == IR_UNUSED) {
                                cur_sv = sub_emit_hv_fetch_const(ctx, thx_ref, cont, st->key_sv,
                                                                 scratch_slot, FALSE);
                                if (!sc->has_container_write && n_rcache < 32) {
                                    rcache[n_rcache].bb_id  = b_idx;
                                    rcache[n_rcache].kind   = 3;
                                    rcache[n_rcache].op1    = cont;
                                    rcache[n_rcache].key_sv = (void *)st->key_sv;
                                    rcache[n_rcache].res    = cur_sv;
                                    n_rcache++;
                                }
                            }
                        }
                        else {
                            cur_sv = sub_emit_hv_fetch_const(ctx, thx_ref, cont, st->key_sv,
                                                             scratch_slot, TRUE);
                        }
                    }
                    else {
                        ir_ref idx_r;
                        if (st->is_const_idx) {
                            idx_r = ir_CONST_I64((I64)st->av_const_idx);
                        }
                        else {
                            I32 iv = sub_find_var(sc, st->idx_padix);
                            if (iv < 0 || cur_vars[iv] == IR_UNUSED) {
                                ir_free(ctx);
                                return NULL;
                            }
                            if (sc->vars[iv].type == JT_I64) {
                                idx_r = cur_vars[iv];
                            }
                            else if (sc->vars[iv].type == JT_SV) {
                                idx_r = sub_emit_unbox_iv(ctx, cur_vars[iv]);
                            }
                            else {
                                ir_free(ctx);
                                return NULL;
                            }
                        }
                        cur_sv = sub_emit_av_fetch(ctx, thx_ref, cont, idx_r);
                    }
                }
                if (is_write) {
                    const JitSubMdStep *st = &mp.steps[mp.num_steps - 1];
                    bool is_hv = (st->kind == JIT_SMD_RV_HV);
                    OP *sa_op = op->op_next;
                    ir_ref rv_in, cont, ok, if_fail;
                    ir_ref rhs_r = stk[sp - 1].ref;
                    JitType rhs_t = stk[sp - 1].type;
                    ir_ref key_ref = IR_UNUSED, hash_ref = IR_UNUSED, idx_r = IR_UNUSED;
                    I32 rv_v = -1;
                    if (st->root_padix != 0) {
                        rv_v = sub_find_var(sc, st->root_padix);
                        if (rv_v < 0 || cur_vars[rv_v] == IR_UNUSED
                            || sc->vars[rv_v].type != JT_SV) {
                            ir_free(ctx);
                            return NULL;
                        }
                        rv_in = cur_vars[rv_v];
                    }
                    else {
                        rv_in = cur_sv;
                    }
                    if (rhs_t != JT_I64 && rhs_t != JT_F64 && rhs_t != JT_SV) {
                        ir_free(ctx);
                        return NULL;
                    }
                    cont = sub_emit_rv_to_container(ctx, thx_ref, rv_in, is_hv);
                    if (is_hv) {
                        if (st->is_const_idx) {
                            HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(st->key_sv));
                            key_ref  = ir_CONST_ADDR(st->key_sv);
                            hash_ref = ir_CONST_U32(hek->hek_hash);
                        }
                        else {
                            I32 kv = sub_find_var(sc, st->idx_padix);
                            if (kv < 0 || cur_vars[kv] == IR_UNUSED
                                || sc->vars[kv].type != JT_SV) {
                                ir_free(ctx);
                                return NULL;
                            }
                            key_ref  = cur_vars[kv];
                            hash_ref = ir_CONST_U32(0);
                        }
                    }
                    else {
                        if (st->is_const_idx) {
                            idx_r = ir_CONST_I64((I64)st->av_const_idx);
                        }
                        else {
                            I32 iv = sub_find_var(sc, st->idx_padix);
                            if (iv < 0 || cur_vars[iv] == IR_UNUSED) {
                                ir_free(ctx);
                                return NULL;
                            }
                            if (sc->vars[iv].type == JT_I64) {
                                idx_r = cur_vars[iv];
                            }
                            else if (sc->vars[iv].type == JT_SV) {
                                idx_r = sub_emit_unbox_iv(ctx, cur_vars[iv]);
                            }
                            else {
                                ir_free(ctx);
                                return NULL;
                            }
                        }
                    }
                    /*
                     * Snapshot any live borrowed JT_SV lexical variable (locals
                     * and copied params with padix != 0) that is still read
                     * after this store. Without this, patterns like
                     * `my $old = $self->{$k}; $self->{$k} = $v; return $old`
                     * (e.g. HTTP::Message::_elem) alias HeVAL(he) and return
                     * the overwritten value instead of the pre-write copy.
                     */
                    {
                        U16 sv_i;
                        for (sv_i = 0; sv_i < sc->num_vars; sv_i++) {
                            if (sv_i >= sc->argc && sv_i < JIT_SUB_MAX_ARGS) continue;
                            if ((I32)sv_i == rv_v) continue; /* SvROK($self) cannot be mutated in-place (store_*_safe rejects SvROK) */
                            if (sc->vars[sv_i].type != JT_SV
                                || cur_vars[sv_i] == IR_UNUSED
                                || sc->vars[sv_i].is_outer
                                || sc->vars[sv_i].padix == 0) {
                                continue;
                            }
                            if (!sub_var_used_after(aTHX_ sc, b_idx, sa_op,
                                                    sc->vars[sv_i].padix)) {
                                continue;
                            }
                            {
                                ir_ref snap, if_bad;
#ifdef MULTIPLICITY
                                snap = ir_CALL_2(IR_ADDR,
                                                 ir_CONST_ADDR(jit_sv_mortalcopy_nomagic),
                                                 thx_ref, cur_vars[sv_i]);
#else
                                snap = ir_CALL_1(IR_ADDR,
                                                 ir_CONST_ADDR(jit_sv_mortalcopy_nomagic),
                                                 cur_vars[sv_i]);
#endif
                                if_bad = ir_IF(ir_EQ(snap, ir_CONST_ADDR(NULL)));
                                ir_IF_TRUE_cold(if_bad);
                                ir_RETURN(ir_CONST_BOOL(0));
                                ir_IF_FALSE(if_bad);
                                cur_vars[sv_i] = snap;
                            }
                        }
                    }
                    if (is_hv) {
                        void *helper = (rhs_t == JT_F64) ? (void *)jit_hv_store_nv
                                     : ((rhs_t == JT_SV) ? (void *)jit_hv_store_sv
                                                         : (void *)jit_hv_store_iv);
#ifdef MULTIPLICITY
                        ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(helper),
                                       thx_ref, cont, key_ref, hash_ref, rhs_r);
#else
                        ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(helper),
                                       cont, key_ref, hash_ref, rhs_r);
#endif
                    }
                    else {
                        void *helper = (rhs_t == JT_F64) ? (void *)jit_av_store_nv
                                     : ((rhs_t == JT_SV) ? (void *)jit_av_store_sv
                                                         : (void *)jit_av_store_iv);
#ifdef MULTIPLICITY
                        ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(helper),
                                       thx_ref, cont, idx_r, rhs_r, ir_CONST_ADDR(NULL));
#else
                        ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(helper),
                                       cont, idx_r, rhs_r, ir_CONST_ADDR(NULL));
#endif
                    }
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ir_RETURN(ir_CONST_BOOL(0));
                    ir_IF_FALSE(if_fail);
                    did_mem_write = TRUE;
                    written_root_sv = is_hv
                        ? ((rv_v >= 0) ? cur_vars[rv_v] : rv_in)
                        : IR_UNUSED;
                    if ((sa_op->op_flags & OPf_WANT) == OPf_WANT_VOID) {
                        sp--;
                    }
                    else {
                        stk[sp - 1].is_lval  = FALSE;
                        stk[sp - 1].lval_var = -1;
                    }
                    op = sa_op;
                    break;
                }
                stk[sp].ref      = cur_sv;
                stk[sp].type     = mp.is_exists ? JT_BOOL : JT_SV;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_AELEMFAST: {
                I8 idx = (I8)op->op_private;
                int eff_idx = (int)cur_shifts + (int)idx;
                if (sp >= JIT_SUB_MAX_STACK || idx < 0 || eff_idx >= (int)sc->argc
                    || sc->vars[eff_idx].type != JT_SV) {
                    ir_free(ctx);
                    return NULL;
                }
                stk[sp].ref      = param_refs[eff_idx];
                stk[sp].type     = JT_SV;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_SHIFT: {
                if (sp >= JIT_SUB_MAX_STACK || cur_shifts >= sc->argc
                    || sc->vars[cur_shifts].type != JT_SV) {
                    ir_free(ctx);
                    return NULL;
                }
                stk[sp].ref      = param_refs[cur_shifts++];
                stk[sp].type     = JT_SV;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_AELEMFAST_LEX: {
                I32 v = sub_find_var(sc, op->op_targ);
                ir_ref av, elem;
                if (did_mem_write || sp >= JIT_SUB_MAX_STACK || v < 0
                    || cur_vars[v] == IR_UNUSED) {
                    ir_free(ctx);
                    return NULL;
                }
                av   = sub_emit_pad_container(ctx, cur_vars[v], FALSE);
                elem = sub_emit_av_fetch(ctx, thx_ref, av,
                                         ir_CONST_I64((I64)(I8)op->op_private));
                stk[sp].ref      = elem;
                stk[sp].type     = JT_SV;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_PADAV: {
                I32 v = sub_find_var(sc, op->op_targ);
                ir_ref av;
                if (did_mem_write || sp >= JIT_SUB_MAX_STACK || v < 0
                    || cur_vars[v] == IR_UNUSED) {
                    ir_free(ctx);
                    return NULL;
                }
                av = sub_emit_pad_container(ctx, cur_vars[v], FALSE);
                if (op->op_flags & OPf_REF) {
                    stk[sp].ref  = av;
                    stk[sp].type = JT_AV;
                }
                else {
                    ir_ref fill = ir_LOAD_I64(ir_ADD_OFFSET(
                        ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_ANY)),
                        (intptr_t)JIT_OFF_XPVAV_FILL));
                    if (op->op_private & OPpTRUEBOOL) {
                        stk[sp].ref  = ir_GE(fill, ir_CONST_I64(0));
                        stk[sp].type = JT_BOOL;
                    }
                    else {
                        stk[sp].ref  = ir_ADD_I64(fill, ir_CONST_I64(1));
                        stk[sp].type = JT_I64;
                    }
                }
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_RV2AV: {
                OP *kid = (op->op_flags & OPf_KIDS) ? cUNOPx(op)->op_first : NULL;
                bool is_defgv = (kid != NULL && kid->op_type == OP_GV
                                 && OpSIBLING(kid) == NULL
                                 && cGVOPx_gv(kid) == PL_defgv);
                if (is_defgv) {
                    if (sp >= JIT_SUB_MAX_STACK || cur_shifts >= 255) {
                        ir_free(ctx);
                        return NULL;
                    }
                    if (op->op_flags & OPf_REF) {
                        stk[sp].ref  = IR_UNUSED;
                        stk[sp].type = JT_AV;
                    }
                    else if (op->op_private & OPpTRUEBOOL) {
                        stk[sp].ref  = ir_GT(argc_ref, ir_CONST_I64((I64)cur_shifts));
                        stk[sp].type = JT_BOOL;
                    }
                    else {
                        ir_ref rem = (cur_shifts > 0)
                                     ? ir_SUB_I64(argc_ref, ir_CONST_I64((I64)cur_shifts))
                                     : argc_ref;
                        ir_ref if_neg = ir_IF(ir_LT(rem, ir_CONST_I64(0)));
                        ir_ref ends[2], vals[2];
                        ir_IF_TRUE(if_neg);
                        ends[0] = ir_END();
                        vals[0] = ir_CONST_I64(0);
                        ir_IF_FALSE(if_neg);
                        ends[1] = ir_END();
                        vals[1] = rem;
                        ir_MERGE_2(ends[0], ends[1]);
                        stk[sp].ref  = ir_PHI_2(IR_I64, vals[0], vals[1]);
                        stk[sp].type = JT_I64;
                    }
                    stk[sp].is_lval  = FALSE;
                    stk[sp].lval_var = -1;
                    sp++;
                    break;
                }
                if (did_mem_write || sp < 1 || stk[sp - 1].type != JT_SV) {
                    ir_free(ctx);
                    return NULL;
                }
                {
                    ir_ref av = sub_emit_rv_to_container(ctx, thx_ref, stk[sp - 1].ref, FALSE);
                    if (op->op_flags & OPf_REF) {
                        stk[sp - 1].ref  = av;
                        stk[sp - 1].type = JT_AV;
                    }
                    else {
                        ir_ref fill = ir_LOAD_I64(ir_ADD_OFFSET(
                            ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_ANY)),
                            (intptr_t)JIT_OFF_XPVAV_FILL));
                        if (op->op_private & OPpTRUEBOOL) {
                            stk[sp - 1].ref  = ir_GE(fill, ir_CONST_I64(0));
                            stk[sp - 1].type = JT_BOOL;
                        }
                        else {
                            stk[sp - 1].ref  = ir_ADD_I64(fill, ir_CONST_I64(1));
                            stk[sp - 1].type = JT_I64;
                        }
                    }
                    stk[sp - 1].is_lval  = FALSE;
                    stk[sp - 1].lval_var = -1;
                }
                break;
            }

            case OP_RV2HV: {
                ir_ref hv;
                if (did_mem_write || sp < 1 || stk[sp - 1].type != JT_SV) {
                    ir_free(ctx);
                    return NULL;
                }
                hv = sub_emit_rv_to_container(ctx, thx_ref, stk[sp - 1].ref, TRUE);
                stk[sp - 1].ref      = hv;
                stk[sp - 1].type     = JT_HV;
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_AV2ARYLEN: {
                ir_ref fill;
                if (sp < 1 || stk[sp - 1].type != JT_AV
                    || stk[sp - 1].ref == IR_UNUSED) {
                    ir_free(ctx);
                    return NULL;
                }
                fill = ir_LOAD_I64(ir_ADD_OFFSET(
                    ir_LOAD_A(ir_ADD_OFFSET(stk[sp - 1].ref, (intptr_t)JIT_OFF_SV_ANY)),
                    (intptr_t)JIT_OFF_XPVAV_FILL));
                stk[sp - 1].ref      = fill;
                stk[sp - 1].type     = JT_I64;
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_AELEM: {
                if (did_mem_write || sp < 2 || stk[sp - 2].type != JT_AV) {
                    ir_free(ctx);
                    return NULL;
                }
                if (stk[sp - 2].ref == IR_UNUSED) {
                    OP *iop = cBINOPx(op)->op_last;
                    JitType ct = JT_VOID;
                    I64 iv = 0;
                    int eff_idx;
                    if (!iop || iop->op_type != OP_CONST
                        || !sub_const_info(aTHX_ iop, &ct, &iv, NULL, NULL)
                        || ct != JT_I64 || iv < 0 || cur_shifts >= 255) {
                        ir_free(ctx);
                        return NULL;
                    }
                    eff_idx = (int)cur_shifts + (int)iv;
                    if (eff_idx >= (int)sc->argc || sc->vars[eff_idx].type != JT_SV) {
                        ir_free(ctx);
                        return NULL;
                    }
                    sp--;
                    stk[sp - 1].ref = param_refs[eff_idx];
                }
                else {
                    ir_ref idx_r, elem;
                    if (stk[sp - 1].type == JT_I64) {
                        idx_r = stk[sp - 1].ref;
                    }
                    else if (stk[sp - 1].type == JT_SV) {
                        idx_r = sub_emit_unbox_iv(ctx, stk[sp - 1].ref);
                    }
                    else {
                        ir_free(ctx);
                        return NULL;
                    }
                    elem = sub_emit_av_fetch(ctx, thx_ref, stk[sp - 2].ref, idx_r);
                    sp--;
                    stk[sp - 1].ref = elem;
                }
                stk[sp - 1].type     = JT_SV;
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_HELEM: {
                OP *kop;
                ir_ref elem;
                if (did_mem_write || sp < 2 || stk[sp - 2].type != JT_HV
                    || stk[sp - 1].type != JT_SV) {
                    ir_free(ctx);
                    return NULL;
                }
                kop = cBINOPx(op)->op_last;
                if (kop && kop->op_type == OP_CONST && cSVOPx_sv(kop)
                    && SvIsCOW_shared_hash(cSVOPx_sv(kop))) {
                    elem = sub_emit_hv_fetch_const(ctx, thx_ref, stk[sp - 2].ref,
                                                   cSVOPx_sv(kop), scratch_slot, FALSE);
                }
                else {
                    ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                    ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                                   thx_ref, stk[sp - 2].ref, stk[sp - 1].ref,
                                   ir_CONST_U32(0), scratch_slot);
#else
                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                                   stk[sp - 2].ref, stk[sp - 1].ref,
                                   ir_CONST_U32(0), scratch_slot);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ir_RETURN(ir_CONST_BOOL(0));
                    ir_IF_FALSE(if_fail);
                    elem = ir_LOAD_A(scratch_slot);
                }
                sp--;
                stk[sp - 1].ref      = elem;
                stk[sp - 1].type     = JT_SV;
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_UNDEF:
                if (sp >= JIT_SUB_MAX_STACK) { ir_free(ctx); return NULL; }
                stk[sp].ref      = JIT_SUB_PL_ADDR(thx_ref, sv_undef);
                stk[sp].type     = JT_SV;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;

            case OP_UC:
            case OP_LC: {
                ir_ref ok, if_fail;
                SV *targ_sv;
                if (sp < 1 || stk[sp - 1].type != JT_SV
                    || !reg->pinned_svs || pin_cursor >= reg->num_pinned_svs) {
                    ir_free(ctx);
                    return NULL;
                }
                targ_sv = reg->pinned_svs[pin_cursor++];
#ifdef MULTIPLICITY
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_sv_case_fold),
                               thx_ref, stk[sp - 1].ref,
                               ir_CONST_BOOL(t == OP_UC ? 1 : 0),
                               ir_CONST_ADDR(targ_sv), scratch_slot);
#else
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_case_fold),
                               stk[sp - 1].ref,
                               ir_CONST_BOOL(t == OP_UC ? 1 : 0),
                               ir_CONST_ADDR(targ_sv), scratch_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ir_RETURN(ir_CONST_BOOL(0));
                ir_IF_FALSE(if_fail);
                stk[sp - 1].ref      = ir_LOAD_A(scratch_slot);
                stk[sp - 1].type     = JT_SV;
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_TRANS:
            case OP_TRANSR: {
                U16 ti, found = sc->num_trans_specs;
                JitTransSpec *spec;
                bool is_r = (t == OP_TRANSR) ? TRUE : FALSE;
                bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
                bool want_cnt;
                I32 target_v = -1;
                ir_ref src_ref, cnt_ptr, ok, if_fail;

                for (ti = 0; ti < sc->num_trans_specs; ti++) {
                    if (sc->trans_ops[ti] == op) {
                        found = ti;
                        break;
                    }
                }
                if (found >= sc->num_trans_specs || !reg->trans_specs) {
                    ir_free(ctx);
                    return NULL;
                }
                spec = &reg->trans_specs[found];
                want_cnt = (spec->flags & JIT_TRANS_WANT_COUNT) ? TRUE : FALSE;

                if (is_stacked) {
                    if (sp < 1 || stk[sp - 1].type != JT_SV) {
                        ir_free(ctx);
                        return NULL;
                    }
                    src_ref = stk[--sp].ref;
                }
                else {
                    target_v = sub_find_var(sc, op->op_targ);
                    if (target_v < 0 || cur_vars[target_v] == IR_UNUSED
                        || sc->vars[target_v].type != JT_SV) {
                        ir_free(ctx);
                        return NULL;
                    }
                    src_ref = cur_vars[target_v];
                }

                cnt_ptr = want_cnt ? scratch_slot : ir_CONST_ADDR(NULL);
#ifdef MULTIPLICITY
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_trans_ascii),
                               thx_ref, src_ref, ir_CONST_ADDR(spec), cnt_ptr);
#else
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_trans_ascii),
                               src_ref, ir_CONST_ADDR(spec), cnt_ptr);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ir_RETURN(ir_CONST_BOOL(0));
                ir_IF_FALSE(if_fail);

                if (!is_r && (spec->flags & JIT_TRANS_IS_R) && target_v >= 0) {
                    cur_vars[target_v] = ir_CONST_ADDR(spec->out_sv);
                }
                if (is_r) {
                    if (sp >= JIT_SUB_MAX_STACK) { ir_free(ctx); return NULL; }
                    stk[sp].ref      = ir_CONST_ADDR(spec->out_sv);
                    stk[sp].type     = JT_SV;
                    stk[sp].is_lval  = FALSE;
                    stk[sp].lval_var = -1;
                    sp++;
                }
                else if (want_cnt) {
                    if (sp >= JIT_SUB_MAX_STACK) { ir_free(ctx); return NULL; }
                    stk[sp].ref      = ir_LOAD_I64(scratch_slot);
                    stk[sp].type     = JT_I64;
                    stk[sp].is_lval  = FALSE;
                    stk[sp].lval_var = -1;
                    sp++;
                }
                break;
            }

            case OP_SUBST: {
                U16 si, found = sc->num_subst_specs;
                JitSubstSpec *spec;
                bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
                I32 target_v = -1;
                ir_ref repl_ref, src_ref, out_sv_p, out_b_p, ok, if_fail;

                for (si = 0; si < sc->num_subst_specs; si++) {
                    if (sc->subst_ops[si] == op) {
                        found = si;
                        break;
                    }
                }
                if (found >= sc->num_subst_specs || !reg->subst_specs) {
                    ir_free(ctx);
                    return NULL;
                }
                spec = &reg->subst_specs[found];

                if (sp < 1 || stk[sp - 1].type != JT_SV) {
                    ir_free(ctx);
                    return NULL;
                }
                repl_ref = stk[--sp].ref;

                if (is_stacked) {
                    if (sp < 1 || stk[sp - 1].type != JT_SV) {
                        ir_free(ctx);
                        return NULL;
                    }
                    src_ref = stk[--sp].ref;
                }
                else {
                    target_v = sub_find_var(sc, op->op_targ);
                    if (target_v < 0 || cur_vars[target_v] == IR_UNUSED
                        || sc->vars[target_v].type != JT_SV) {
                        ir_free(ctx);
                        return NULL;
                    }
                    src_ref = cur_vars[target_v];
                }

                out_sv_p = (spec->ret_mode == JIT_SUBST_RET_SV_R)
                           ? scratch_slot : ir_CONST_ADDR(NULL);
                out_b_p  = (spec->ret_mode == JIT_SUBST_RET_BOOL)
                           ? scratch_slot : ir_CONST_ADDR(NULL);
#ifdef MULTIPLICITY
                ok = ir_CALL_6(IR_BOOL, ir_CONST_ADDR(jit_sv_subst_ascii),
                               thx_ref, src_ref, repl_ref,
                               ir_CONST_ADDR(spec), out_sv_p, out_b_p);
#else
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_sv_subst_ascii),
                               src_ref, repl_ref,
                               ir_CONST_ADDR(spec), out_sv_p, out_b_p);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ir_RETURN(ir_CONST_BOOL(0));
                ir_IF_FALSE(if_fail);

                if (spec->ret_mode != JIT_SUBST_RET_SV_R && target_v >= 0) {
                    cur_vars[target_v] = ir_CONST_ADDR(spec->out_sv);
                }
                if (spec->ret_mode == JIT_SUBST_RET_SV_R) {
                    if (sp >= JIT_SUB_MAX_STACK) { ir_free(ctx); return NULL; }
                    stk[sp].ref      = ir_LOAD_A(scratch_slot);
                    stk[sp].type     = JT_SV;
                    stk[sp].is_lval  = FALSE;
                    stk[sp].lval_var = -1;
                    sp++;
                }
                else if (spec->ret_mode == JIT_SUBST_RET_BOOL) {
                    if (sp >= JIT_SUB_MAX_STACK) { ir_free(ctx); return NULL; }
                    stk[sp].ref      = ir_NE(ir_LOAD_I64(scratch_slot), ir_CONST_I64(0));
                    stk[sp].type     = JT_BOOL;
                    stk[sp].is_lval  = FALSE;
                    stk[sp].lval_var = -1;
                    sp++;
                }
                break;
            }

            case OP_SUBSTR:
            case OP_SUBSTR_LEFT: {
                int argc = sub_listop_argc(op);
                ir_ref off_r, len_r = ir_CONST_I64(0), ok, if_fail;
                bool has_len = FALSE;
                ir_ref cargs[7];
                uint32_t na = 0;
                SV *targ_sv;
                if (sp < argc || (argc != 2 && argc != 3)
                    || stk[sp - argc].type != JT_SV
                    || !reg->pinned_svs || pin_cursor >= reg->num_pinned_svs) {
                    ir_free(ctx);
                    return NULL;
                }
                targ_sv = reg->pinned_svs[pin_cursor++];
                if (t == OP_SUBSTR_LEFT) {
                    off_r   = ir_CONST_I64(0);
                    has_len = TRUE;
                    if (stk[sp - 1].type == JT_I64)      len_r = stk[sp - 1].ref;
                    else if (stk[sp - 1].type == JT_SV)  len_r = sub_emit_unbox_iv(ctx, stk[sp - 1].ref);
                    else { ir_free(ctx); return NULL; }
                }
                else {
                    if (stk[sp - argc + 1].type == JT_I64)     off_r = stk[sp - argc + 1].ref;
                    else if (stk[sp - argc + 1].type == JT_SV) off_r = sub_emit_unbox_iv(ctx, stk[sp - argc + 1].ref);
                    else { ir_free(ctx); return NULL; }
                    if (argc == 3) {
                        has_len = TRUE;
                        if (stk[sp - 1].type == JT_I64)      len_r = stk[sp - 1].ref;
                        else if (stk[sp - 1].type == JT_SV)  len_r = sub_emit_unbox_iv(ctx, stk[sp - 1].ref);
                        else { ir_free(ctx); return NULL; }
                    }
                }
#ifdef MULTIPLICITY
                cargs[na++] = thx_ref;
#endif
                cargs[na++] = stk[sp - argc].ref;
                cargs[na++] = off_r;
                cargs[na++] = len_r;
                cargs[na++] = ir_CONST_BOOL(has_len ? 1 : 0);
                cargs[na++] = ir_CONST_ADDR(targ_sv);
                cargs[na++] = scratch_slot;
                ok = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(jit_sv_substr), na, cargs);
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ir_RETURN(ir_CONST_BOOL(0));
                ir_IF_FALSE(if_fail);
                sp -= argc;
                stk[sp].ref      = ir_LOAD_A(scratch_slot);
                stk[sp].type     = JT_SV;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_INDEX: {
                int argc = sub_listop_argc(op);
                ir_ref off_r = ir_CONST_I64(0), ok, if_fail, pos_r;
                bool has_off = FALSE;
                ir_ref cargs[6];
                uint32_t na = 0;
                if (sp < argc || (argc != 2 && argc != 3)
                    || stk[sp - argc].type != JT_SV || stk[sp - argc + 1].type != JT_SV) {
                    ir_free(ctx);
                    return NULL;
                }
                if (argc == 3) {
                    has_off = TRUE;
                    if (stk[sp - 1].type == JT_I64)     off_r = stk[sp - 1].ref;
                    else if (stk[sp - 1].type == JT_SV) off_r = sub_emit_unbox_iv(ctx, stk[sp - 1].ref);
                    else { ir_free(ctx); return NULL; }
                }
#ifdef MULTIPLICITY
                cargs[na++] = thx_ref;
#endif
                cargs[na++] = stk[sp - argc].ref;
                cargs[na++] = stk[sp - argc + 1].ref;
                cargs[na++] = off_r;
                cargs[na++] = ir_CONST_BOOL(has_off ? 1 : 0);
                cargs[na++] = scratch_slot;
                ok = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(jit_sv_index), na, cargs);
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ir_RETURN(ir_CONST_BOOL(0));
                ir_IF_FALSE(if_fail);
                pos_r = ir_LOAD_I64(scratch_slot);
                sp -= argc;
                if (op->op_private & OPpTRUEBOOL) {
                    stk[sp].ref  = (op->op_private & OPpINDEX_BOOLNEG)
                                   ? ir_LT(pos_r, ir_CONST_I64(0))
                                   : ir_GE(pos_r, ir_CONST_I64(0));
                    stk[sp].type = JT_BOOL;
                }
                else {
                    stk[sp].ref  = pos_r;
                    stk[sp].type = JT_I64;
                }
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_ADD: case OP_SUBTRACT: case OP_MULTIPLY: case OP_DIVIDE:
            case OP_I_ADD: case OP_I_SUBTRACT: case OP_I_MULTIPLY:
            case OP_I_DIVIDE: case OP_I_MODULO: {
                bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
                bool is_i_op = (t == OP_I_ADD || t == OP_I_SUBTRACT
                                || t == OP_I_MULTIPLY || t == OP_I_DIVIDE
                                || t == OP_I_MODULO);
                bool use_f64;
                ir_ref lv, rv, res;
                JitType lt, rt, res_t;
                I32 lval_idx = -1;

                if (sp < 2) { ir_free(ctx); return NULL; }
                lv = stk[sp - 2].ref; lt = stk[sp - 2].type;
                rv = stk[sp - 1].ref; rt = stk[sp - 1].type;
                if (is_stacked) {
                    if (!stk[sp - 2].is_lval || stk[sp - 2].lval_var < 0
                        || sc->vars[stk[sp - 2].lval_var].is_param) {
                        ir_free(ctx);
                        return NULL;
                    }
                    lval_idx = stk[sp - 2].lval_var;
                }
                use_f64 = !is_i_op && (t == OP_DIVIDE || lt == JT_F64 || rt == JT_F64
                                       || (lval_idx >= 0 && sc->vars[lval_idx].type == JT_F64));
                if (use_f64) {
                    if (lt == JT_SV)  { lv = sub_emit_unbox_nv(ctx, lv); lt = JT_F64; }
                    if (rt == JT_SV)  { rv = sub_emit_unbox_nv(ctx, rv); rt = JT_F64; }
                    if (lt == JT_I64) { lv = ir_INT2FP(IR_DOUBLE, lv);   lt = JT_F64; }
                    if (rt == JT_I64) { rv = ir_INT2FP(IR_DOUBLE, rv);   rt = JT_F64; }
                    if (lt != JT_F64 || rt != JT_F64) { ir_free(ctx); return NULL; }
                    if (t == OP_ADD)           res = ir_ADD_D(lv, rv);
                    else if (t == OP_SUBTRACT) res = ir_SUB_D(lv, rv);
                    else if (t == OP_MULTIPLY) res = ir_MUL_D(lv, rv);
                    else {
                        ir_ref if_z = ir_IF(ir_EQ(rv, ir_CONST_DOUBLE(0.0)));
                        ir_IF_TRUE_cold(if_z);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_z);
                        res = ir_DIV_D(lv, rv);
                    }
                    res_t = JT_F64;
                }
                else {
                    if (lt == JT_SV) { lv = sub_emit_unbox_iv(ctx, lv); lt = JT_I64; }
                    if (rt == JT_SV) { rv = sub_emit_unbox_iv(ctx, rv); rt = JT_I64; }
                    if (lt != JT_I64 || rt != JT_I64) { ir_free(ctx); return NULL; }
                    if (t == OP_ADD) {
                        ir_ref ovf, if_ov;
                        res   = ir_ADD_OV_I64(lv, rv);
                        ovf   = ir_OVERFLOW(res);
                        if_ov = ir_IF(ovf);
                        ir_IF_TRUE_cold(if_ov);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_ov);
                    }
                    else if (t == OP_SUBTRACT) {
                        ir_ref ovf, if_ov;
                        res   = ir_SUB_OV_I64(lv, rv);
                        ovf   = ir_OVERFLOW(res);
                        if_ov = ir_IF(ovf);
                        ir_IF_TRUE_cold(if_ov);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_ov);
                    }
                    else if (t == OP_MULTIPLY) {
                        ir_ref ovf, if_ov;
                        res   = ir_MUL_OV_I64(lv, rv);
                        ovf   = ir_OVERFLOW(res);
                        if_ov = ir_IF(ovf);
                        ir_IF_TRUE_cold(if_ov);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_ov);
                    }
                    else if (t == OP_I_ADD)      res = ir_ADD_I64(lv, rv);
                    else if (t == OP_I_SUBTRACT) res = ir_SUB_I64(lv, rv);
                    else if (t == OP_I_MULTIPLY) res = ir_MUL_I64(lv, rv);
                    else {
                        ir_ref bad = ir_OR_B(ir_EQ(rv, ir_CONST_I64(0)),
                                             ir_AND_B(ir_EQ(lv, ir_CONST_I64(IV_MIN)),
                                                      ir_EQ(rv, ir_CONST_I64(-1))));
                        ir_ref if_bad = ir_IF(bad);
                        ir_IF_TRUE_cold(if_bad);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_bad);
                        res = (t == OP_I_MODULO) ? ir_MOD_I64(lv, rv) : ir_DIV_I64(lv, rv);
                    }
                    res_t = JT_I64;
                }
                if (lval_idx >= 0) {
                    cur_vars[lval_idx] = res;
                }
                sp -= 2;
                if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                    stk[sp].ref      = res;
                    stk[sp].type     = res_t;
                    stk[sp].is_lval  = FALSE;
                    stk[sp].lval_var = -1;
                    sp++;
                }
                break;
            }

            case OP_BIT_AND: case OP_BIT_OR: case OP_BIT_XOR:
            case OP_NBIT_AND: case OP_NBIT_OR: case OP_NBIT_XOR:
            case OP_LEFT_SHIFT: case OP_RIGHT_SHIFT: {
                bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
                bool use_int    = (op->op_private & OPpUSEINT) ? TRUE : FALSE;
                I32 lval_idx = -1;
                ir_ref lv, rv, res;
                JitType lt, rt;
                if (sp < 2) { ir_free(ctx); return NULL; }
                lv = stk[sp - 2].ref; lt = stk[sp - 2].type;
                rv = stk[sp - 1].ref; rt = stk[sp - 1].type;
                if (is_stacked) {
                    if (!stk[sp - 2].is_lval || stk[sp - 2].lval_var < 0
                        || sc->vars[stk[sp - 2].lval_var].is_param
                        || sc->vars[stk[sp - 2].lval_var].is_outer) {
                        ir_free(ctx);
                        return NULL;
                    }
                    lval_idx = stk[sp - 2].lval_var;
                }
                if (lt == JT_SV) { lv = sub_emit_unbox_iv(ctx, lv); lt = JT_I64; }
                if (rt == JT_SV) { rv = sub_emit_unbox_iv(ctx, rv); rt = JT_I64; }
                if (lt != JT_I64 || rt != JT_I64) { ir_free(ctx); return NULL; }
                if (t == OP_LEFT_SHIFT) {
                    if (use_int) {
                        if (!sub_emit_bail_if(ctx, ir_UGE(rv, ir_CONST_I64(64)))) {
                            ir_free(ctx);
                            return NULL;
                        }
                    }
                    else {
                        ir_ref bad_range = ir_OR_B(ir_LT(lv, ir_CONST_I64(0)),
                                                   ir_UGE(rv, ir_CONST_I64(63)));
                        ir_ref hi_bits;
                        if (!sub_emit_bail_if(ctx, bad_range)) {
                            ir_free(ctx);
                            return NULL;
                        }
                        hi_bits = ir_SHR_I64(lv, ir_SUB_I64(ir_CONST_I64(63), rv));
                        if (!sub_emit_bail_if(ctx, ir_NE(hi_bits, ir_CONST_I64(0)))) {
                            ir_free(ctx);
                            return NULL;
                        }
                    }
                    res = ir_SHL_I64(lv, rv);
                }
                else if (t == OP_RIGHT_SHIFT) {
                    if (use_int) {
                        if (!sub_emit_bail_if(ctx, ir_UGE(rv, ir_CONST_I64(64)))) {
                            ir_free(ctx);
                            return NULL;
                        }
                        res = ir_SAR_I64(lv, rv);
                    }
                    else {
                        ir_ref bad = ir_OR_B(ir_LT(lv, ir_CONST_I64(0)),
                                             ir_UGE(rv, ir_CONST_I64(64)));
                        if (!sub_emit_bail_if(ctx, bad)) {
                            ir_free(ctx);
                            return NULL;
                        }
                        res = ir_SHR_I64(lv, rv);
                    }
                }
                else {
                    if (!use_int) {
                        if (!sub_emit_bail_if(ctx, ir_LT(ir_OR_I64(lv, rv), ir_CONST_I64(0)))) {
                            ir_free(ctx);
                            return NULL;
                        }
                    }
                    if (t == OP_BIT_AND || t == OP_NBIT_AND)      res = ir_AND_I64(lv, rv);
                    else if (t == OP_BIT_OR || t == OP_NBIT_OR)   res = ir_OR_I64(lv, rv);
                    else                                          res = ir_XOR_I64(lv, rv);
                }
                if (lval_idx >= 0) {
                    cur_vars[lval_idx] = res;
                }
                sp -= 2;
                if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                    stk[sp].ref      = res;
                    stk[sp].type     = JT_I64;
                    stk[sp].is_lval  = FALSE;
                    stk[sp].lval_var = -1;
                    sp++;
                }
                break;
            }

            case OP_COMPLEMENT:
            case OP_NCOMPLEMENT: {
                ir_ref v_r;
                JitType vt;
                if (sp < 1 || !(op->op_private & OPpUSEINT)) {
                    ir_free(ctx);
                    return NULL;
                }
                v_r = stk[sp - 1].ref;
                vt  = stk[sp - 1].type;
                if (vt == JT_SV) {
                    v_r = sub_emit_unbox_iv(ctx, v_r);
                    vt  = JT_I64;
                }
                if (vt != JT_I64) { ir_free(ctx); return NULL; }
                if ((op->op_flags & OPf_WANT) == OPf_WANT_VOID) {
                    sp--;
                }
                else {
                    stk[sp - 1].ref      = ir_XOR_I64(v_r, ir_CONST_I64(-1));
                    stk[sp - 1].type     = JT_I64;
                    stk[sp - 1].is_lval  = FALSE;
                    stk[sp - 1].lval_var = -1;
                }
                break;
            }

            case OP_NEGATE:
            case OP_I_NEGATE: {
                ir_ref v_r;
                JitType vt;
                if (sp < 1) { ir_free(ctx); return NULL; }
                v_r = stk[sp - 1].ref;
                vt  = stk[sp - 1].type;
                if (vt == JT_SV) {
                    v_r = sub_emit_unbox_iv(ctx, v_r);
                    vt  = JT_I64;
                }
                if (vt == JT_F64) {
                    stk[sp - 1].ref = ir_NEG_D(v_r);
                    stk[sp - 1].type = JT_F64;
                }
                else if (vt == JT_I64) {
                    if (t == OP_NEGATE) {
                        ir_ref if_min = ir_IF(ir_EQ(v_r, ir_CONST_I64(IV_MIN)));
                        ir_IF_TRUE_cold(if_min);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_min);
                    }
                    stk[sp - 1].ref = ir_NEG_I64(v_r);
                    stk[sp - 1].type = JT_I64;
                }
                else {
                    ir_free(ctx);
                    return NULL;
                }
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_LT: case OP_LE: case OP_GT: case OP_GE: case OP_EQ: case OP_NE:
            case OP_I_LT: case OP_I_LE: case OP_I_GT: case OP_I_GE: case OP_I_EQ: case OP_I_NE: {
                bool is_i_op = (t == OP_I_LT || t == OP_I_LE || t == OP_I_GT
                                || t == OP_I_GE || t == OP_I_EQ || t == OP_I_NE);
                ir_ref lv, rv, cres;
                JitType lt, rt;
                if (sp < 2) { ir_free(ctx); return NULL; }
                lv = stk[sp - 2].ref; lt = stk[sp - 2].type;
                rv = stk[sp - 1].ref; rt = stk[sp - 1].type;
                if (!is_i_op && (lt == JT_F64 || rt == JT_F64)) {
                    if (lt == JT_SV)  { lv = sub_emit_unbox_nv(ctx, lv); lt = JT_F64; }
                    if (rt == JT_SV)  { rv = sub_emit_unbox_nv(ctx, rv); rt = JT_F64; }
                    if (lt == JT_I64) { lv = sub_emit_i64_to_f64_exact(ctx, lv); lt = JT_F64; }
                    if (rt == JT_I64) { rv = sub_emit_i64_to_f64_exact(ctx, rv); rt = JT_F64; }
                    if (lt != JT_F64 || rt != JT_F64) { ir_free(ctx); return NULL; }
                    cres = sub_emit_cmp_f64(ctx, t, lv, rv);
                }
                else {
                    if (lt == JT_SV) { lv = sub_emit_unbox_iv(ctx, lv); lt = JT_I64; }
                    if (rt == JT_SV) { rv = sub_emit_unbox_iv(ctx, rv); rt = JT_I64; }
                    if (lt != JT_I64 || rt != JT_I64) { ir_free(ctx); return NULL; }
                    cres = sub_emit_cmp_i64(ctx, t, lv, rv);
                }
                sp -= 2;
                stk[sp].ref      = cres;
                stk[sp].type     = JT_BOOL;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_SEQ: case OP_SNE: case OP_SLT: case OP_SLE: case OP_SGT: case OP_SGE: {
                ir_ref ok, if_fail, cmp_v, cres;
                if (sp < 2 || stk[sp - 2].type != JT_SV || stk[sp - 1].type != JT_SV) {
                    ir_free(ctx);
                    return NULL;
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                               thx_ref, stk[sp - 2].ref, stk[sp - 1].ref, scratch_slot);
#else
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                               stk[sp - 2].ref, stk[sp - 1].ref, scratch_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ir_RETURN(ir_CONST_BOOL(0));
                ir_IF_FALSE(if_fail);
                cmp_v = ir_LOAD_I64(scratch_slot);
                if (t == OP_SEQ)      cres = ir_EQ(cmp_v, ir_CONST_I64(0));
                else if (t == OP_SNE) cres = ir_NE(cmp_v, ir_CONST_I64(0));
                else if (t == OP_SLT) cres = ir_LT(cmp_v, ir_CONST_I64(0));
                else if (t == OP_SLE) cres = ir_LE(cmp_v, ir_CONST_I64(0));
                else if (t == OP_SGT) cres = ir_GT(cmp_v, ir_CONST_I64(0));
                else                  cres = ir_GE(cmp_v, ir_CONST_I64(0));
                sp -= 2;
                stk[sp].ref      = cres;
                stk[sp].type     = JT_BOOL;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_NOT: {
                ir_ref bv;
                if (sp < 1) { ir_free(ctx); return NULL; }
                if (stk[sp - 1].type == JT_BOOL)     bv = stk[sp - 1].ref;
                else if (stk[sp - 1].type == JT_I64) bv = ir_NE(stk[sp - 1].ref, ir_CONST_I64(0));
                else if (stk[sp - 1].type == JT_F64) bv = ir_NE(stk[sp - 1].ref, ir_CONST_DOUBLE(0.0));
                else if (stk[sp - 1].type == JT_SV)  bv = sub_emit_sv_truthy(ctx, thx_ref, stk[sp - 1].ref);
                else { ir_free(ctx); return NULL; }
                stk[sp - 1].ref      = ir_EQ(bv, ir_CONST_BOOL(0));
                stk[sp - 1].type     = JT_BOOL;
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_DEFINED: {
                ir_ref bv;
                if (sp < 1) { ir_free(ctx); return NULL; }
                if (stk[sp - 1].type == JT_SV) {
                    ir_ref sv = stk[sp - 1].ref;
                    ir_ref if_u = ir_IF(ir_EQ(sv, JIT_SUB_PL_ADDR(thx_ref, sv_undef)));
                    ir_ref ends[2], vals[2];
                    ir_IF_TRUE(if_u);
                    ends[0] = ir_END();
                    vals[0] = ir_CONST_BOOL(0);
                    ir_IF_FALSE(if_u);
                    {
                        ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref bad = ir_OR_B(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)),
                                             ir_UGT(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK)),
                                                    ir_CONST_U32(SVt_PVMG)));
                        ir_ref if_bad = ir_IF(bad);
                        ir_IF_TRUE_cold(if_bad);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_bad);
                        vals[1] = ir_NE(ir_AND_U32(f, ir_CONST_U32(SVf_OK)), ir_CONST_U32(0));
                        ends[1] = ir_END();
                    }
                    ir_MERGE_2(ends[0], ends[1]);
                    bv = ir_PHI_2(IR_BOOL, vals[0], vals[1]);
                }
                else {
                    bv = ir_CONST_BOOL(1);
                }
                stk[sp - 1].ref      = bv;
                stk[sp - 1].type     = JT_BOOL;
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_REF: {
                if (sp < 1) { ir_free(ctx); return NULL; }
                if (op->op_private & OPpTRUEBOOL) {
                    ir_ref bv;
                    if (stk[sp - 1].type == JT_SV) {
                        ir_ref sv = stk[sp - 1].ref;
                        ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref if_g = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)));
                        ir_IF_TRUE_cold(if_g);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_g);
                        bv = ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK)), ir_CONST_U32(0));
                    }
                    else {
                        bv = ir_CONST_BOOL(0);
                    }
                    stk[sp - 1].ref  = bv;
                    stk[sp - 1].type = JT_BOOL;
                }
                else {
                    SV *targ_sv;
                    if (!reg->pinned_svs || pin_cursor >= reg->num_pinned_svs) {
                        ir_free(ctx);
                        return NULL;
                    }
                    targ_sv = reg->pinned_svs[pin_cursor++];
                    if (stk[sp - 1].type == JT_SV) {
                        ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                        ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_ref_str),
                                       thx_ref, stk[sp - 1].ref,
                                       ir_CONST_ADDR(targ_sv), scratch_slot);
#else
                        ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_ref_str),
                                       stk[sp - 1].ref,
                                       ir_CONST_ADDR(targ_sv), scratch_slot);
#endif
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_fail);
                        stk[sp - 1].ref = ir_LOAD_A(scratch_slot);
                    }
                    else {
                        stk[sp - 1].ref = JIT_SUB_PL_ADDR(thx_ref, sv_no);
                    }
                    stk[sp - 1].type = JT_SV;
                }
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_ISA: {
                ir_ref bv;
                if (sp < 2) { ir_free(ctx); return NULL; }
                if (stk[sp - 2].type != JT_SV) {
                    bv = ir_CONST_BOOL(0);
                }
                else {
                    JitSvEmit se;
                    ir_ref ic_ref = IR_UNUSED;
                    const OP *cls_op = (op->op_flags & OPf_KIDS)
                                       ? OpSIBLING(cUNOPx(op)->op_first) : NULL;
                    if (stk[sp - 1].type != JT_SV) { ir_free(ctx); return NULL; }
                    if (cls_op && cls_op->op_type == OP_CONST
                        && reg->isa_pics && isa_pic_cursor < reg->num_isa_pics) {
                        SV *csv = cSVOPx_sv(cls_op);
                        if (csv && SvPOK(csv) && !SvGMAGICAL(csv)) {
                            ic_ref = ir_CONST_ADDR(&reg->isa_pics[isa_pic_cursor++]);
                        }
                    }
                    se = sub_sv_emitter(ctx, thx_ref);
                    bv = jit_sv_emit_isa(&se, stk[sp - 2].ref, stk[sp - 1].ref,
                                         scratch_slot, ic_ref);
                }
                sp -= 2;
                stk[sp].ref      = bv;
                stk[sp].type     = JT_BOOL;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_BLESSED:
            case OP_REFTYPE: {
                SV *targ_sv;
                if (sp < 1 || !reg->pinned_svs || pin_cursor >= reg->num_pinned_svs) {
                    ir_free(ctx);
                    return NULL;
                }
                targ_sv = reg->pinned_svs[pin_cursor++];
                /* M22: fuse defined(blessed($x)) -> inline is_blessed */
                if (t == OP_BLESSED && op->op_next && op->op_next->op_type == OP_DEFINED
                    && sub_find_block(sc, op->op_next) < 0) {
                    if (stk[sp - 1].type == JT_SV) {
                        JitSvEmit se = sub_sv_emitter(ctx, thx_ref);
                        stk[sp - 1].ref = jit_sv_emit_is_blessed(&se, stk[sp - 1].ref);
                    }
                    else {
                        stk[sp - 1].ref = ir_CONST_BOOL(0);
                    }
                    stk[sp - 1].type     = JT_BOOL;
                    stk[sp - 1].is_lval  = FALSE;
                    stk[sp - 1].lval_var = -1;
                    op = op->op_next;
                    break;
                }
                /* M22: fuse reftype($x) eq/ne 'HASH'|... -> inline svtype compare */
                if (t == OP_REFTYPE && stk[sp - 1].type == JT_SV
                    && op->op_next && op->op_next->op_type == OP_CONST
                    && op->op_next->op_next
                    && (op->op_next->op_next->op_type == OP_SEQ
                        || op->op_next->op_next->op_type == OP_SNE)
                    && sub_find_block(sc, op->op_next) < 0
                    && sub_find_block(sc, op->op_next->op_next) < 0) {
                    U32 target_svt = 0;
                    if (jit_classify_reftype_const(aTHX_ cSVOPx_sv(op->op_next), &target_svt)) {
                        OP *cmp_op = op->op_next->op_next;
                        JitSvEmit se = sub_sv_emitter(ctx, thx_ref);
                        stk[sp - 1].ref = jit_sv_emit_reftype_eq(
                            &se, stk[sp - 1].ref, target_svt,
                            (cmp_op->op_type == OP_SNE) ? TRUE : FALSE, NULL);
                        stk[sp - 1].type     = JT_BOOL;
                        stk[sp - 1].is_lval  = FALSE;
                        stk[sp - 1].lval_var = -1;
                        op = cmp_op;
                        break;
                    }
                }
                if (stk[sp - 1].type == JT_SV) {
                    JitSvEmit se = sub_sv_emitter(ctx, thx_ref);
                    if (t == OP_BLESSED) {
                        stk[sp - 1].ref = jit_sv_emit_blessed(&se, stk[sp - 1].ref,
                                                              ir_CONST_ADDR(targ_sv));
                    }
                    else {
                        stk[sp - 1].ref = jit_sv_emit_reftype(&se, stk[sp - 1].ref,
                                                              ir_CONST_ADDR(targ_sv));
                    }
                }
                else {
                    stk[sp - 1].ref = JIT_SUB_PL_ADDR(thx_ref, sv_undef);
                }
                stk[sp - 1].type     = JT_SV;
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_LENGTH:
            case OP_ORD: {
                void *helper = (t == OP_LENGTH) ? (void *)jit_sv_length : (void *)jit_sv_ord;
                ir_ref ok, if_fail, iv;
                if (sp < 1 || stk[sp - 1].type != JT_SV) { ir_free(ctx); return NULL; }
#ifdef MULTIPLICITY
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(helper), thx_ref, stk[sp - 1].ref, scratch_slot);
#else
                ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(helper), stk[sp - 1].ref, scratch_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ir_RETURN(ir_CONST_BOOL(0));
                ir_IF_FALSE(if_fail);
                iv = ir_LOAD_I64(scratch_slot);
                if (t == OP_LENGTH && (op->op_private & OPpTRUEBOOL)) {
                    stk[sp - 1].ref  = ir_NE(iv, ir_CONST_I64(0));
                    stk[sp - 1].type = JT_BOOL;
                }
                else {
                    stk[sp - 1].ref  = iv;
                    stk[sp - 1].type = JT_I64;
                }
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_DOR: {
                OP *rhs = cLOGOPx(op)->op_other;
                if (sp < 1 || !rhs || rhs->op_next != op->op_next) {
                    ir_free(ctx);
                    return NULL;
                }
                if (stk[sp - 1].type == JT_SV) {
                    ir_ref lhs = stk[sp - 1].ref;
                    ir_ref if_u = ir_IF(ir_EQ(lhs, JIT_SUB_PL_ADDR(thx_ref, sv_undef)));
                    ir_ref ends[3], vals[3];
                    JitType res_t = JT_SV;
                    ir_ref rhs_r = IR_UNUSED;
                    if (rhs->op_type == OP_CONST) {
                        rhs_r = ir_CONST_ADDR(cSVOPx_sv(rhs));
                        res_t = JT_SV;
                    }
                    else if (rhs->op_type == OP_PADSV) {
                        I32 rv = sub_find_var(sc, rhs->op_targ);
                        if (rv < 0 || cur_vars[rv] == IR_UNUSED) { ir_free(ctx); return NULL; }
                        rhs_r = cur_vars[rv];
                        res_t = sc->vars[rv].type;
                    }
                    else {
                        ir_free(ctx);
                        return NULL;
                    }
                    ir_IF_TRUE(if_u);
                    ends[0] = ir_END();
                    vals[0] = rhs_r;
                    ir_IF_FALSE(if_u);
                    {
                        ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(lhs, (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref bad = ir_OR_B(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)),
                                             ir_UGT(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK)),
                                                    ir_CONST_U32(SVt_PVMG)));
                        ir_ref if_bad = ir_IF(bad);
                        ir_ref if_def;
                        ir_IF_TRUE_cold(if_bad);
                        ir_RETURN(ir_CONST_BOOL(0));
                        ir_IF_FALSE(if_bad);
                        if_def = ir_IF(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVf_OK)), ir_CONST_U32(0)));
                        ir_IF_TRUE(if_def);
                        if (res_t == JT_I64)      vals[1] = sub_emit_unbox_iv(ctx, lhs);
                        else if (res_t == JT_F64) vals[1] = sub_emit_unbox_nv(ctx, lhs);
                        else                      vals[1] = lhs;
                        ends[1] = ir_END();
                        ir_IF_FALSE(if_def);
                        ends[2] = ir_END();
                        vals[2] = rhs_r;
                    }
                    ir_MERGE_N(3, ends);
                    stk[sp - 1].ref  = ir_PHI_N(sub_jit_to_ir_type(res_t), 3, vals);
                    stk[sp - 1].type = res_t;
                }
                stk[sp - 1].is_lval  = FALSE;
                stk[sp - 1].lval_var = -1;
                break;
            }

            case OP_PUSHMARK:
                if (mark_sp >= JIT_SUB_MAX_MARKS) { ir_free(ctx); return NULL; }
                marks[mark_sp].stk_base    = sp;
                marks[mark_sp].is_return   = FALSE;
                marks[mark_sp].consumer_op = NULL;
                mark_sp++;
                break;

            case OP_GV:
                if (cGVOPx_gv(op) == PL_defgv && op->op_next && op->op_next->op_type == OP_RV2AV) {
                    break;
                }
                if (mark_sp <= 0 || !op->op_next || op->op_next->op_type != OP_ENTERSUB) {
                    ir_free(ctx);
                    return NULL;
                }
                marks[mark_sp - 1].consumer_op = op->op_next;
                break;

            case OP_ENTERSUB: {
                SubMark mf;
                ir_ref call_args[JIT_SUB_MAX_ARGS + 4];
                uint32_t na = 0;
                ir_ref fn_ptr, ok, if_fail, res_v;
                if (mark_sp <= 0 || !sc->has_self_rec || rec_ret_slot == IR_UNUSED) {
                    ir_free(ctx);
                    return NULL;
                }
                mf = marks[--mark_sp];
                if (mf.consumer_op != op || sp != mf.stk_base + (int)sc->argc) {
                    ir_free(ctx);
                    return NULL;
                }
#ifdef MULTIPLICITY
                call_args[na++] = thx_ref;
#endif
                for (a_i = 0; a_i < sc->argc; a_i++) {
                    SubStk *as = &stk[mf.stk_base + a_i];
                    JitType pt = sc->vars[a_i].type;
                    ir_ref av = as->ref;
                    if (pt == JT_I64 && as->type == JT_SV)      av = sub_emit_unbox_iv(ctx, av);
                    else if (pt == JT_F64 && as->type == JT_SV) av = sub_emit_unbox_nv(ctx, av);
                    else if (pt == JT_F64 && as->type == JT_I64) av = sub_emit_i64_to_f64_exact(ctx, av);
                    else if (as->type != pt) { ir_free(ctx); return NULL; }
                    call_args[na++] = av;
                }
                call_args[na++] = ir_CONST_I64((I64)sc->argc);
                call_args[na++] = ir_SUB_I64(depth_ref, ir_CONST_I64(1));
                call_args[na++] = rec_ret_slot;

                fn_ptr = ir_LOAD_A(ir_CONST_ADDR(&reg->sub_inner_fn));
                ok     = ir_CALL_N(IR_BOOL, fn_ptr, na, call_args);
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ir_RETURN(ir_CONST_BOOL(0));
                ir_IF_FALSE(if_fail);

                if (sc->ret_type == JT_I64)      res_v = ir_LOAD_I64(rec_ret_slot);
                else if (sc->ret_type == JT_F64) res_v = ir_LOAD_D(rec_ret_slot);
                else if (sc->ret_type == JT_BOOL) res_v = ir_NE(ir_LOAD_I64(rec_ret_slot), ir_CONST_I64(0));
                else                             res_v = ir_LOAD_A(rec_ret_slot);

                sp = mf.stk_base;
                stk[sp].ref      = res_v;
                stk[sp].type     = sc->ret_type;
                stk[sp].is_lval  = FALSE;
                stk[sp].lval_var = -1;
                sp++;
                break;
            }

            case OP_RETURN:
            case OP_LEAVESUB: {
                ir_ref ret_v;
                JitType rt;
                if (t == OP_RETURN) {
                    if (mark_sp != 1 || sp != marks[0].stk_base + 1 || marks[0].stk_base != 0) {
                        ir_free(ctx);
                        return NULL;
                    }
                    mark_sp--;
                }
                else if (mark_sp != 0 || sp != 1) {
                    ir_free(ctx);
                    return NULL;
                }
                ret_v = stk[sp - 1].ref;
                rt    = stk[sp - 1].type;
                if (did_mem_write && rt != sc->ret_type) {
                    ir_free(ctx);
                    return NULL;
                }
                if (sc->ret_type == JT_I64 && rt == JT_SV)      ret_v = sub_emit_unbox_iv(ctx, ret_v);
                else if (sc->ret_type == JT_F64 && rt == JT_SV) ret_v = sub_emit_unbox_nv(ctx, ret_v);
                else if (sc->ret_type == JT_F64 && rt == JT_I64) ret_v = sub_emit_i64_to_f64_exact(ctx, ret_v);
                else if (sc->ret_type == JT_BOOL && rt == JT_BOOL) ret_v = ir_ZEXT_I64(ret_v);
                else if (rt != sc->ret_type) { ir_free(ctx); return NULL; }
                ir_STORE(out_ret_ref, ret_v);
                ir_RETURN(ir_CONST_BOOL(1));
                terminated = TRUE;
                break;
            }

            case OP_AND:
            case OP_OR:
            case OP_COND_EXPR: {
                ir_ref bv, if_n, lhs_ref;
                JitType lhs_t;
                OP *nxt = op->op_next;
                I32 b_nxt = nxt ? sub_find_block(sc, nxt) : -1;
                if (sp != 1 || mark_sp > 1 || (mark_sp == 1 && marks[0].stk_base != 0)
                    || bb->num_succs != 2) {
                    ir_free(ctx);
                    return NULL;
                }
                lhs_ref = stk[0].ref;
                lhs_t   = stk[0].type;
                if (lhs_t == JT_BOOL)     bv = lhs_ref;
                else if (lhs_t == JT_I64) bv = ir_NE(lhs_ref, ir_CONST_I64(0));
                else if (lhs_t == JT_F64) bv = ir_NE(lhs_ref, ir_CONST_DOUBLE(0.0));
                else if (lhs_t == JT_SV)  bv = sub_emit_sv_truthy(ctx, thx_ref, lhs_ref);
                else { ir_free(ctx); return NULL; }
                sp = 0;

                bb->out_branch_val[0] = IR_UNUSED;
                bb->out_branch_val[1] = IR_UNUSED;

                if_n = ir_IF(bv);
                ir_IF_TRUE(if_n);
                if (t == OP_OR && b_nxt >= 0 && sc->blocks[b_nxt].in_val_type != JT_VOID) {
                    JitType tgt_t = sc->blocks[b_nxt].in_val_type;
                    ir_ref sv_out;
                    if (tgt_t == JT_BOOL) {
                        sv_out = ir_CONST_BOOL(1);
                    }
                    else if (tgt_t == JT_I64 && lhs_t == JT_SV) {
                        sv_out = sub_emit_unbox_iv(ctx, lhs_ref);
                    }
                    else if (tgt_t == JT_F64 && lhs_t == JT_SV) {
                        sv_out = sub_emit_unbox_nv(ctx, lhs_ref);
                    }
                    else if (tgt_t == JT_F64 && lhs_t == JT_I64) {
                        sv_out = sub_emit_i64_to_f64_exact(ctx, lhs_ref);
                    }
                    else if (lhs_t == tgt_t) {
                        sv_out = lhs_ref;
                    }
                    else {
                        ir_free(ctx);
                        return NULL;
                    }
                    bb->out_branch_val[0] = sv_out;
                }
                bb->out_branch_end[0] = ir_END();
                ir_IF_FALSE(if_n);
                if (t == OP_AND && b_nxt >= 0 && sc->blocks[b_nxt].in_val_type != JT_VOID) {
                    JitType tgt_t = sc->blocks[b_nxt].in_val_type;
                    ir_ref sv_out;
                    if (tgt_t == JT_BOOL) {
                        sv_out = ir_CONST_BOOL(0);
                    }
                    else if (tgt_t == JT_I64 && lhs_t == JT_SV) {
                        sv_out = sub_emit_unbox_iv(ctx, lhs_ref);
                    }
                    else if (tgt_t == JT_F64 && lhs_t == JT_SV) {
                        sv_out = sub_emit_unbox_nv(ctx, lhs_ref);
                    }
                    else if (tgt_t == JT_F64 && lhs_t == JT_I64) {
                        sv_out = sub_emit_i64_to_f64_exact(ctx, lhs_ref);
                    }
                    else if (lhs_t == tgt_t) {
                        sv_out = lhs_ref;
                    }
                    else {
                        ir_free(ctx);
                        return NULL;
                    }
                    bb->out_branch_val[1] = sv_out;
                }
                bb->out_branch_end[1] = ir_END();
                terminated = TRUE;
                break;
            }

            default:
                ir_free(ctx);
                return NULL;
            }

            if (terminated) break;
        }

        if (!terminated) {
            ir_free(ctx);
            return NULL;
        }
        bb->out_shifts       = cur_shifts;
        bb->out_mark_sp      = (U8)mark_sp;
        bb->out_did_write    = did_mem_write;
        bb->out_written_root = written_root_sv;
        for (v = 0; v < sc->num_vars; v++) {
            bb->out_vars[v] = cur_vars[v];
        }
    }

    {
        char lbl[224];
        GV *cgv = (sc->cv && !CvNAMED(sc->cv)) ? CvGV(sc->cv) : NULL;
        const char *sname = (cgv && isGV_with_GP(cgv)) ? GvNAME(cgv) : "__ANON__";
        HV *gst = (cgv && isGV_with_GP(cgv)) ? GvSTASH(cgv) : NULL;
        const char *pname = (gst && HvNAME_HEK(gst)) ? HvNAME_get(gst) : "";
        snprintf(lbl, sizeof(lbl), "sub:%s%s%s@%s:%ld",
                 pname, *pname ? "::" : "", sname ? sname : "__ANON__",
                 jit_cop_file(PL_curcop),
                 PL_curcop ? (long)CopLINE(PL_curcop) : 0L);
        inner_fn = jit_codegen_emit_ir(ctx, lbl);
    }
    ir_free(ctx);
    return inner_fn;
}

static void *
sub_compile_wrapper(pTHX_ const SubCtx *sc, JitRegion *reg, void *inner_fn)
{
    ir_ctx ctx_s;
    ir_ctx *ctx = &ctx_s;
    ir_ref thx_ref = IR_UNUSED;
    ir_ref perldb, dis_thr, cond_raw, if_raw, bail_raw;
#ifdef PERL_RC_STACK
    ir_ref curstack, cs_flags, cs_info, nonrc_base, if_rc_f, if_rc_b;
#endif
    ir_ref arg_buf, ret_slot, depth_slot, argc_slot, chk_ok, if_chk;
    ir_ref call_args[JIT_SUB_MAX_ARGS + 4];
    uint32_t na = 0;
    U8 a_i;
    ir_ref ok, if_ok, ret_val, ret_op, bail_op;
    void *ret_helper;
    void *wrap_fn;

    ir_init(ctx, JIT_SUB_IR_FLAGS, 64, 256);
    ctx->mflags   = jit_codegen_cpu_mflags();
    ctx->ret_type = IR_ADDR;

    ir_START();
#ifdef MULTIPLICITY
    thx_ref = ir_PARAM(IR_ADDR, "thx", 1);
#else
    (void)thx_ref;
#endif
    arg_buf    = ir_ALLOCA(ir_CONST_I32((int32_t)(JIT_SUB_MAX_ARGS * sizeof(JitValue))));
    ret_slot   = ir_ALLOCA(ir_CONST_I32(8));
    depth_slot = ir_ALLOCA(ir_CONST_I32(8));
    argc_slot  = ir_ALLOCA(ir_CONST_I32(8));

    /* Fast prologue bypass (no deopt_count bump) */
    perldb   = ir_LOAD_U32(JIT_SUB_PL_ADDR(thx_ref, perldb));
    dis_thr  = ir_LOAD_U32(ir_CONST_ADDR(jit_runtime_disabled_threads_addr()));
    cond_raw = ir_OR_U32(perldb, dis_thr);
    cond_raw = ir_OR_U32(cond_raw, ir_BITCAST_U32(ir_LOAD_I32(JIT_SUB_PL_ADDR(thx_ref, sig_pending))));
#ifndef NO_TAINT_SUPPORT
    cond_raw = ir_OR_U32(cond_raw, ir_ZEXT_U32(ir_LOAD_U8(JIT_SUB_PL_ADDR(thx_ref, tainting))));
#endif
    if_raw = ir_IF(ir_NE(cond_raw, ir_CONST_U32(0)));
    ir_IF_TRUE_cold(if_raw);
#ifdef MULTIPLICITY
    bail_raw = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(reg->orig_ppaddr), thx_ref);
#else
    bail_raw = ir_CALL(IR_ADDR, ir_CONST_ADDR(reg->orig_ppaddr));
#endif
    ir_RETURN(bail_raw);
    ir_IF_FALSE(if_raw);

#ifdef PERL_RC_STACK
    curstack = ir_LOAD_A(JIT_SUB_PL_ADDR(thx_ref, curstack));
    cs_flags = ir_LOAD_U32(ir_ADD_OFFSET(curstack, (intptr_t)JIT_OFF_SV_FLAGS));
    if_rc_f  = ir_IF(ir_EQ(ir_AND_U32(cs_flags, ir_CONST_U32(SVpav_REAL)), ir_CONST_U32(0)));
    ir_IF_TRUE_cold(if_rc_f);
#  ifdef MULTIPLICITY
    ir_RETURN(ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), thx_ref, ir_CONST_ADDR(reg)));
#  else
    ir_RETURN(ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), ir_CONST_ADDR(reg)));
#  endif
    ir_IF_FALSE(if_rc_f);

    cs_info    = ir_LOAD_A(JIT_SUB_PL_ADDR(thx_ref, curstackinfo));
    nonrc_base = ir_LOAD_I32(ir_ADD_OFFSET(cs_info, (intptr_t)JIT_OFF_SI_NONRC_BASE));
    if_rc_b    = ir_IF(ir_NE(nonrc_base, ir_CONST_I32(0)));
    ir_IF_TRUE_cold(if_rc_b);
#  ifdef MULTIPLICITY
    ir_RETURN(ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), thx_ref, ir_CONST_ADDR(reg)));
#  else
    ir_RETURN(ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), ir_CONST_ADDR(reg)));
#  endif
    ir_IF_FALSE(if_rc_b);
#endif

    /* Entry guard & argument extraction */
#ifdef MULTIPLICITY
    chk_ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_sub_entry_check),
                       thx_ref, ir_CONST_ADDR(reg), arg_buf, depth_slot, argc_slot);
#else
    chk_ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sub_entry_check),
                       ir_CONST_ADDR(reg), arg_buf, depth_slot, argc_slot);
#endif
    if_chk = ir_IF(ir_EQ(chk_ok, ir_CONST_BOOL(0)));
    ir_IF_TRUE_cold(if_chk);
#ifdef MULTIPLICITY
    ir_RETURN(ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), thx_ref, ir_CONST_ADDR(reg)));
#else
    ir_RETURN(ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), ir_CONST_ADDR(reg)));
#endif
    ir_IF_FALSE(if_chk);

#ifdef MULTIPLICITY
    call_args[na++] = thx_ref;
#endif
    for (a_i = 0; a_i < sc->argc; a_i++) {
        ir_ref slot = ir_ADD_OFFSET(arg_buf, (intptr_t)(a_i * sizeof(JitValue)));
        if (sc->vars[a_i].type == JT_I64)      call_args[na++] = ir_LOAD_I64(slot);
        else if (sc->vars[a_i].type == JT_F64) call_args[na++] = ir_LOAD_D(slot);
        else                                   call_args[na++] = ir_LOAD_A(slot);
    }
    call_args[na++] = ir_LOAD_I64(argc_slot);
    call_args[na++] = ir_LOAD_I64(depth_slot);
    call_args[na++] = ret_slot;

    ok    = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(inner_fn), na, call_args);
    if_ok = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
    ir_IF_TRUE_cold(if_ok);
    {
        /* Do not charge pending signals against deopt_count (P2-3). */
        ir_ref sig_now = ir_LOAD_I32(JIT_SUB_PL_ADDR(thx_ref, sig_pending));
        ir_ref if_sig  = ir_IF(ir_NE(sig_now, ir_CONST_I32(0)));
        ir_IF_TRUE_cold(if_sig);
#ifdef MULTIPLICITY
        ir_RETURN(ir_CALL_1(IR_ADDR, ir_CONST_ADDR(reg->orig_ppaddr), thx_ref));
#else
        ir_RETURN(ir_CALL(IR_ADDR, ir_CONST_ADDR(reg->orig_ppaddr)));
#endif
        ir_IF_FALSE(if_sig);
#ifdef MULTIPLICITY
        bail_op = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), thx_ref, ir_CONST_ADDR(reg));
#else
        bail_op = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), ir_CONST_ADDR(reg));
#endif
        ir_RETURN(bail_op);
    }
    ir_IF_FALSE(if_ok);

    if (sc->ret_type == JT_I64) {
        ret_val    = ir_LOAD_I64(ret_slot);
        ret_helper = (void *)jit_sub_return_iv;
    }
    else if (sc->ret_type == JT_F64) {
        ret_val    = ir_LOAD_D(ret_slot);
        ret_helper = (void *)jit_sub_return_nv;
    }
    else if (sc->ret_type == JT_BOOL) {
        ret_val    = ir_LOAD_I64(ret_slot);
        ret_helper = (void *)jit_sub_return_bool;
    }
    else {
        ret_val    = ir_LOAD_A(ret_slot);
        ret_helper = (void *)jit_sub_return_sv;
    }
#ifdef MULTIPLICITY
    ret_op = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(ret_helper), thx_ref, ret_val);
#else
    ret_op = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(ret_helper), ret_val);
#endif
    ir_RETURN(ret_op);

    {
        char lbl[224];
        GV *cgv = (sc->cv && !CvNAMED(sc->cv)) ? CvGV(sc->cv) : NULL;
        const char *sname = (cgv && isGV_with_GP(cgv)) ? GvNAME(cgv) : "__ANON__";
        HV *gst = (cgv && isGV_with_GP(cgv)) ? GvSTASH(cgv) : NULL;
        const char *pname = (gst && HvNAME_HEK(gst)) ? HvNAME_get(gst) : "";
        snprintf(lbl, sizeof(lbl), "sub_wrap:%s%s%s@%s:%ld",
                 pname, *pname ? "::" : "", sname ? sname : "__ANON__",
                 jit_cop_file(PL_curcop),
                 PL_curcop ? (long)CopLINE(PL_curcop) : 0L);
        wrap_fn = jit_codegen_emit_ir(ctx, lbl);
    }
    ir_free(ctx);
    return wrap_fn;
}

JitRegion *
jit_compile_sub_entry(pTHX_ JitEntry *entry)
{
    SubCtx sc;
    U16 rpo_rev[JIT_SUB_MAX_BLOCKS];
    U16 rpo_cnt = 0;
    PERL_CONTEXT *cx;
    CV *cv;
    JitRegion *reg;
    void *inner_fn, *wrap_fn;
    U8 i;
    JitRejectInfo rej;

    memset(&rej, 0, sizeof(rej));
    rej.stage  = "sub";
    rej.reason = "sub_unsupported";
    rej.bad_op = entry->entry_op->op_type;
    if (PL_curcop) {
        rej.file = CopFILE(PL_curcop);
        rej.line = (I32)CopLINE(PL_curcop);
    }

    if (cxstack_ix < 0) {
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }
    cx = CX_CUR();
    if (CxTYPE(cx) != CXt_SUB || CxMULTICALL(cx) || !CxHASARGS(cx)) {
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }
    cv = cx->blk_sub.cv;
    if (!cv || SvTYPE((SV *)cv) != SVt_PVCV || CvISXSUB(cv)
        || CvCLONE(cv) || CvLVALUE(cv) || CvCONST(cv) || !CvROOT(cv)) {
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }

    memset(&sc, 0, sizeof(sc));
    sc.is_cloned = CvCLONED(cv) ? TRUE : FALSE;
    if (!sub_parse_prologue(aTHX_ &sc, entry->entry_op, cv)) {
        rej.reason = "sub_prologue";
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }
    if (!sub_discover_and_validate(aTHX_ &sc)) {
        rej.reason = "sub_discover";
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }
    if (!sub_build_cfg_and_rpo(&sc, rpo_rev, &rpo_cnt)) {
        rej.reason = "sub_cfg";
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }
    if (!sub_infer_types(aTHX_ &sc, rpo_rev, rpo_cnt)) {
        rej.reason = "sub_infer";
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }

    reg = (JitRegion *)calloc(1, sizeof(JitRegion));
    if (!reg) return NULL;
    reg->refcnt       = 1;
    reg->sub_alive    = 1;
    reg->entry_op     = entry->entry_op;
    reg->orig_ppaddr  = entry->orig_ppaddr;
    reg->sub_cv       = cv;
    reg->sub_cv_root  = CvROOT(cv);
    reg->sub_self_gv  = sc.self_gv;
    reg->sub_gen      = PL_sub_generation;
    reg->sub_argc     = sc.argc;
    reg->sub_min_argc = sc.min_argc;
    reg->sub_flags    = (U8)((sc.is_variadic ? JIT_SUB_VARIADIC : 0)
                             | (sc.has_container_write ? JIT_SUB_HAS_MEM_WRITE : 0)
                             | (sc.has_scratch_sv ? JIT_SUB_HAS_SCRATCH_SV : 0)
                             | (sc.is_cloned ? JIT_SUB_CLONED_OK : 0)
                             | (sc.has_outer_vars ? JIT_SUB_HAS_OUTER : 0));
    reg->sub_ret_type = (U8)sc.ret_type;
    for (i = 0; i < sc.argc; i++) {
        reg->sub_param_types[i] = (U8)sc.vars[i].type;
    }

    if (sc.num_trans_specs > 0) {
        reg->trans_specs = (JitTransSpec *)calloc(sc.num_trans_specs, sizeof(JitTransSpec));
        if (!reg->trans_specs) {
            free(reg);
            return NULL;
        }
        memcpy(reg->trans_specs, sc.trans_specs,
               (size_t)sc.num_trans_specs * sizeof(JitTransSpec));
        reg->num_trans_specs = sc.num_trans_specs;
    }

    if (sc.num_subst_specs > 0) {
        reg->subst_specs = (JitSubstSpec *)calloc(sc.num_subst_specs, sizeof(JitSubstSpec));
        if (!reg->subst_specs) {
            free(reg->trans_specs);
            free(reg);
            return NULL;
        }
        memcpy(reg->subst_specs, sc.subst_specs,
               (size_t)sc.num_subst_specs * sizeof(JitSubstSpec));
        reg->num_subst_specs = sc.num_subst_specs;
    }

    /* M22: allocate 2-entry inline caches for OP_ISA sites */
    {
        U16 oi, n_isa = 0;
        for (oi = 0; oi < sc.num_ops; oi++) {
            if (sc.ops[oi]->op_type == OP_ISA) {
                n_isa++;
            }
        }
        if (n_isa > 0) {
            reg->isa_pics = (JitIsaPic *)calloc(n_isa, sizeof(JitIsaPic));
            if (!reg->isa_pics) {
                free(reg->subst_specs);
                free(reg->trans_specs);
                free(reg);
                return NULL;
            }
            reg->num_isa_pics = n_isa;
        }
    }

    if (sc.has_scratch_sv) {
        U16 n_pin = 0, oi, ti, si, pi = 0;
        for (oi = 0; oi < sc.num_ops; oi++) {
            OPCODE ot = sc.ops[oi]->op_type;
            if (ot == OP_UC || ot == OP_LC || ot == OP_SUBSTR || ot == OP_SUBSTR_LEFT
                || (ot == OP_REF && !(sc.ops[oi]->op_private & OPpTRUEBOOL))
                || ot == OP_BLESSED || ot == OP_REFTYPE) {
                n_pin++;
            }
        }
        for (ti = 0; ti < reg->num_trans_specs; ti++) {
            if (reg->trans_specs[ti].flags & JIT_TRANS_IS_R) {
                n_pin++;
            }
        }
        n_pin = (U16)(n_pin + reg->num_subst_specs);
        if (n_pin > 0) {
            reg->pinned_svs = (SV **)calloc(n_pin, sizeof(SV *));
            if (!reg->pinned_svs) {
                free(reg->subst_specs);
                free(reg->trans_specs);
                free(reg);
                return NULL;
            }
            for (oi = 0; oi < sc.num_ops; oi++) {
                OPCODE ot = sc.ops[oi]->op_type;
                if (ot == OP_UC || ot == OP_LC || ot == OP_SUBSTR || ot == OP_SUBSTR_LEFT
                    || (ot == OP_REF && !(sc.ops[oi]->op_private & OPpTRUEBOOL))
                    || ot == OP_BLESSED || ot == OP_REFTYPE) {
                    reg->pinned_svs[pi++] = newSV(0);
                }
            }
            for (ti = 0; ti < reg->num_trans_specs; ti++) {
                if (reg->trans_specs[ti].flags & JIT_TRANS_IS_R) {
                    SV *s = newSVpvn("", 0);
                    reg->pinned_svs[pi++]       = s;
                    reg->trans_specs[ti].out_sv = s;
                }
            }
            for (si = 0; si < reg->num_subst_specs; si++) {
                SV *s = newSVpvn("", 0);
                reg->pinned_svs[pi++]       = s;
                reg->subst_specs[si].out_sv = s;
            }
            reg->num_pinned_svs = pi;
        }
    }

    inner_fn = sub_compile_inner(aTHX_ &sc, reg, rpo_rev, rpo_cnt);
    if (!inner_fn) {
        if (!PL_dirty && reg->pinned_svs) {
            U16 oi;
            for (oi = 0; oi < reg->num_pinned_svs; oi++) {
                if (reg->pinned_svs[oi]) SvREFCNT_dec(reg->pinned_svs[oi]);
            }
        }
        free(reg->subst_specs);
        free(reg->trans_specs);
        free(reg->pinned_svs);
        free(reg);
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }
    reg->sub_inner_fn = inner_fn;

    wrap_fn = sub_compile_wrapper(aTHX_ &sc, reg, inner_fn);
    if (!wrap_fn) {
        if (!PL_dirty && reg->pinned_svs) {
            U16 oi;
            for (oi = 0; oi < reg->num_pinned_svs; oi++) {
                if (reg->pinned_svs[oi]) SvREFCNT_dec(reg->pinned_svs[oi]);
            }
        }
        free(reg->subst_specs);
        free(reg->trans_specs);
        free(reg->pinned_svs);
        free(reg);
        jit_runtime_record_reject(aTHX_ &rej);
        return NULL;
    }
    reg->code_fn = (JitPpFn)wrap_fn;
    return reg;
}

static void
sub_slot_adapter_fail(ir_ctx *ctx, void *fctx_v)
{
    ir_ref *fail_list = (ir_ref *)fctx_v;
    ir_END_list(*fail_list);
}

JitStatefulSubFn
jit_sub_compile_slot_adapter(pTHX_ JitRegion *sub_reg)
{
    ir_ctx ctx_s;
    ir_ctx *ctx = &ctx_s;
    ir_ref thx_ref = IR_UNUSED;
    ir_ref ret_ref;
    ir_ref fail_list = IR_UNUSED;
    ir_ref out_slot, argc_r, if_argc;
    ir_ref call_args[JIT_SUB_MAX_ARGS + 4];
    uint32_t na = 0;
    ir_ref ok, if_fail, want_r, if_void;
    JitSvEmit se;
    U8 i;
    void *fn_ptr;
    int p_num = 1;

    if (!sub_reg || !sub_reg->sub_inner_fn || !sub_reg->sub_alive
        || (sub_reg->sub_flags & (JIT_SUB_IS_STATEFUL | JIT_SUB_HAS_OUTER | JIT_SUB_VARIADIC))
        || sub_reg->sub_argc > JIT_SUB_MAX_ARGS
        || sub_reg->sub_min_argc != sub_reg->sub_argc) {
        return NULL;
    }

    ir_init(ctx, JIT_SUB_IR_FLAGS, 128, 512);
    ctx->mflags   = jit_codegen_cpu_mflags();
    ctx->ret_type = IR_I32;

    ir_START();
#ifdef MULTIPLICITY
    thx_ref = ir_PARAM(IR_ADDR, "thx", p_num++);
#endif
    ret_ref = ir_PARAM(IR_ADDR, "ret", p_num++);

    se.ctx       = ctx;
    se.thx_ref   = thx_ref;
    se.emit_fail = sub_slot_adapter_fail;
    se.fail_ctx  = &fail_list;

    out_slot = ir_ALLOCA(ir_CONST_I32(8));

    argc_r  = ir_LOAD_U8(ir_ADD_OFFSET(ret_ref, (intptr_t)offsetof(JitStatefulRet, argc)));
    if_argc = ir_IF(ir_NE(argc_r, ir_CONST_U8(sub_reg->sub_argc)));
    ir_IF_TRUE_cold(if_argc);
    ir_END_list(fail_list);
    ir_IF_FALSE(if_argc);

#ifdef MULTIPLICITY
    call_args[na++] = thx_ref;
#endif
    for (i = 0; i < sub_reg->sub_argc; i++) {
        U8 pt = sub_reg->sub_param_types[i];
        ir_ref at = ir_LOAD_U8(ir_ADD_OFFSET(ret_ref,
                        (intptr_t)(offsetof(JitStatefulRet, arg_types) + i)));
        ir_ref ap = ir_ADD_OFFSET(ret_ref,
                        (intptr_t)(offsetof(JitStatefulRet, args)
                                   + (size_t)i * sizeof(JitValue)));
        if (pt == JT_SV) {
            ir_ref if_not_sv = ir_IF(ir_NE(at, ir_CONST_U8(4)));
            ir_IF_TRUE_cold(if_not_sv);
            ir_END_list(fail_list);
            ir_IF_FALSE(if_not_sv);
            call_args[na++] = ir_LOAD_A(ap);
        }
        else if (pt == JT_I64) {
            ir_ref if_sv = ir_IF(ir_EQ(at, ir_CONST_U8(4)));
            ir_ref v_sv, e_sv, v_iv, e_iv, ends[2], vals[2];
            ir_IF_TRUE(if_sv);
            v_sv = jit_sv_emit_unbox_iv(&se, ir_LOAD_A(ap));
            e_sv = ir_END();
            ir_IF_FALSE(if_sv);
            {
                ir_ref ok_iv = ir_OR_B(ir_EQ(at, ir_CONST_U8(1)),
                                       ir_EQ(at, ir_CONST_U8(3)));
                ir_ref if_bad = ir_IF(ir_EQ(ok_iv, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_bad);
                ir_END_list(fail_list);
                ir_IF_FALSE(if_bad);
                v_iv = ir_LOAD_I64(ap);
                e_iv = ir_END();
            }
            ends[0] = e_sv; vals[0] = v_sv;
            ends[1] = e_iv; vals[1] = v_iv;
            ir_MERGE_2(ends[0], ends[1]);
            call_args[na++] = ir_PHI_2(IR_I64, vals[0], vals[1]);
        }
        else if (pt == JT_F64) {
            ir_ref if_f = ir_IF(ir_EQ(at, ir_CONST_U8(2)));
            ir_ref v0, e0, v1, e1, v2, e2, ends[3], vals[3];
            ir_IF_TRUE(if_f);
            v0 = ir_LOAD_D(ap);
            e0 = ir_END();
            ir_IF_FALSE(if_f);
            {
                ir_ref if_i = ir_IF(ir_EQ(at, ir_CONST_U8(1)));
                ir_IF_TRUE(if_i);
                v1 = jit_sv_emit_i64_to_f64_exact(&se, ir_LOAD_I64(ap));
                e1 = ir_END();
                ir_IF_FALSE(if_i);
                {
                    ir_ref if_not_sv = ir_IF(ir_NE(at, ir_CONST_U8(4)));
                    ir_IF_TRUE_cold(if_not_sv);
                    ir_END_list(fail_list);
                    ir_IF_FALSE(if_not_sv);
                    v2 = jit_sv_emit_unbox_nv(&se, ir_LOAD_A(ap), TRUE, TRUE);
                    e2 = ir_END();
                }
            }
            ends[0] = e0; vals[0] = v0;
            ends[1] = e1; vals[1] = v1;
            ends[2] = e2; vals[2] = v2;
            ir_MERGE_N(3, ends);
            call_args[na++] = ir_PHI_N(IR_DOUBLE, 3, vals);
        }
        else {
            ir_free(ctx);
            return NULL;
        }
    }

    call_args[na++] = ir_CONST_I64((I64)sub_reg->sub_argc);
    call_args[na++] = ir_CONST_I64(1024);
    call_args[na++] = out_slot;

    ok = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(sub_reg->sub_inner_fn), na, call_args);
    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
    ir_IF_TRUE_cold(if_fail);
    ir_END_list(fail_list);
    ir_IF_FALSE(if_fail);

    want_r  = ir_LOAD_U8(ir_ADD_OFFSET(ret_ref, (intptr_t)offsetof(JitStatefulRet, want)));
    if_void = ir_IF(ir_EQ(want_r, ir_CONST_U8(0)));
    ir_IF_TRUE_cold(if_void);
    ir_RETURN(ir_CONST_I32(2));
    ir_IF_FALSE(if_void);

    {
        ir_ref rsv;
        if (sub_reg->sub_ret_type == JT_I64) {
            ir_ref rv = ir_LOAD_I64(out_slot);
#ifdef MULTIPLICITY
            rsv = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_iv), thx_ref, rv);
#else
            rsv = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_iv), rv);
#endif
        }
        else if (sub_reg->sub_ret_type == JT_F64) {
            ir_ref rv = ir_LOAD_D(out_slot);
#ifdef MULTIPLICITY
            rsv = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_nv), thx_ref, rv);
#else
            rsv = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_nv), rv);
#endif
        }
        else if (sub_reg->sub_ret_type == JT_BOOL) {
            ir_ref rv = ir_NE(ir_LOAD_I64(out_slot), ir_CONST_I64(0));
            rsv = ir_COND(IR_ADDR, rv,
                          JIT_SUB_PL_ADDR(thx_ref, sv_yes),
                          JIT_SUB_PL_ADDR(thx_ref, sv_no));
        }
        else {
            ir_ref raw = ir_LOAD_A(out_slot);
            rsv = ir_COND(IR_ADDR, ir_NE(raw, ir_CONST_ADDR(NULL)),
                          raw, JIT_SUB_PL_ADDR(thx_ref, sv_undef));
            if (sub_reg->sub_flags & JIT_SUB_HAS_SCRATCH_SV) {
#ifdef MULTIPLICITY
                rsv = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_mortalcopy_nomagic), thx_ref, rsv);
#else
                rsv = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_mortalcopy_nomagic), rsv);
#endif
            }
        }
        ir_STORE(ir_ADD_OFFSET(ret_ref, (intptr_t)offsetof(JitStatefulRet, sv)), rsv);
        ir_RETURN(ir_CONST_I32(1));
    }

    if (fail_list != IR_UNUSED) {
        ir_MERGE_list(fail_list);
        ir_RETURN(ir_CONST_I32(0));
    }

    fn_ptr = jit_codegen_emit_ir(ctx, "sub_slot_adapter");
    ir_free(ctx);
    return (JitStatefulSubFn)fn_ptr;
}
