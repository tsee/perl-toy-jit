#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_runtime.h"
#include "jit_ir.h"
#include "jit_ir_sv.h"
#include "jit_codegen_ir.h"
#include "jit_sub_common.h"
#include "jit_stateful_sub.h"

#include "ir.h"
#include "ir_builder.h"

#define SSUB_MAX_OPS    128
#define SSUB_MAX_BLOCKS 32
#define SSUB_MAX_PREDS  8
#define SSUB_MAX_STACK  24
#define SSUB_MAX_LOCALS 16
#define SSUB_MAX_CALLS  16
#define SSUB_MAX_CCLASS 8
#define SSUB_MAX_SUBSTR 8
#define SSUB_MAX_REFS   8
#define SSUB_MAX_MDEREF 16
#define SSUB_MAX_LOOPS  8

#define SSUB_IR_FLAGS \
    (IR_FUNCTION | IR_USE_FRAME_POINTER | IR_OPT_FOLDING | IR_OPT_CFG | IR_OPT_CODEGEN)

#ifdef MULTIPLICITY
#  define SSUB_PL_ADDR(thx, field) \
       ir_ADD_OFFSET((thx), (intptr_t)JIT_PL_FIELD_OFFSET(field))
#else
#  define SSUB_PL_ADDR(thx, field) \
       ir_CONST_ADDR(&PL_##field)
#endif

typedef struct {
    OP  *gv_op;        /* OP_GV or OP_METHOD_NAMED */
    OP  *entersub_op;
    SV  *dispatch_sv;
    CV  *callee_cv;
    OP  *callee_first_op;
    COP *call_cop;
    U8   want_val;
    bool is_method;
    bool is_tail_return;
} SsubCall;

typedef JitSubMdStepKind SsubMdStepKind;
typedef JitSubMdStep     SsubMdStep;
typedef JitSubMderefPlan SsubMderef;

#define SMSTEP_RV_HV  JIT_SMD_RV_HV
#define SMSTEP_PAD_HV JIT_SMD_PAD_HV
#define SMSTEP_RV_AV  JIT_SMD_RV_AV
#define SMSTEP_PAD_AV JIT_SMD_PAD_AV

typedef struct {
    OP           *match_op;
    JitCclassSpec spec;
} SsubCclass;

typedef struct {
    OP *leader_op;
    COP *in_cop;
    U8   in_bdepth;
    bool bdepth_set;
    U8   in_shifts;
    bool shifts_set;
    U8   in_mark_sp;
    U8   in_mark_base[4];
    bool mark_set;
    bool is_cold;
    bool has_in_val;
    bool in_val_is_lval;
    U8   in_val_type; /* JT_BOOL or JT_SV */
    U16  num_preds;
    U16  preds[SSUB_MAX_PREDS];
    U8   num_succs;
    U16  succ[2];
    ir_ref out_end;
    ir_ref out_branch_end[2];
    ir_ref out_val;
    ir_ref out_branch_val[2];
    U8     out_val_type;
    U8     out_branch_val_type[2];
} SsubBlock;

typedef struct {
    ir_ref    ref;
    U8        type; /* JT_SV, JT_I64, JT_BOOL */
    bool      is_lval;
    bool      is_outer;
    bool      is_scratch;
    bool      is_const;
    PADOFFSET padix;
    SV       *outer_sv;
} SsubVal;

typedef struct {
    CV        *cv;
    OP        *first_op;
    OP        *body_start;
    PADNAMELIST *pnl;
    SV       **pad1;

    PADOFFSET  param_padix[JIT_STATEFUL_MAX_ARGS];
    PADOFFSET  slurp_hv_padix;
    U8         num_params;
    U8         min_params;
    U8         prologue_shifted;
    bool       is_exact_arity;

    OP        *ops[SSUB_MAX_OPS];
    U16        num_ops;

    SsubBlock  blocks[SSUB_MAX_BLOCKS];
    U16        num_blocks;

    PADOFFSET  locals[SSUB_MAX_LOCALS];
    U16        num_locals;

    SV        *outer_svs[32];
    U16        num_outer_svs;

    SsubCall   calls[SSUB_MAX_CALLS];
    U16        num_calls;

    SsubCclass cclasses[SSUB_MAX_CCLASS];
    U16        num_cclasses;

    OP        *substr_ops[SSUB_MAX_SUBSTR];
    U16        num_substrs;

    OP        *ref_ops[SSUB_MAX_REFS];
    U16        num_refs;

    SsubMderef mderefs[SSUB_MAX_MDEREF];
    U16        num_mderefs;

    OP        *enterloop_ops[SSUB_MAX_LOOPS];
    U16        num_enterloops;

    bool       has_enterloop;
    bool       uses_raw_defav;
} SsubCtx;

static ir_ref
ssub_emit_store_iv_fast(ir_ctx *ctx, ir_ref thx_ref, ir_ref dst_sv, ir_ref iv_val)
{
    return jit_sv_emit_store_iv_fast(ctx, thx_ref, dst_sv, iv_val);
}

static ir_ref
ssub_emit_store_nv_fast(ir_ctx *ctx, ir_ref thx_ref, ir_ref dst_sv, ir_ref nv_val)
{
#ifdef MULTIPLICITY
    return ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_store_nv_safe),
                     thx_ref, dst_sv, nv_val);
#else
    (void)thx_ref;
    return ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_store_nv_safe),
                     dst_sv, nv_val);
#endif
}

static ir_ref
ssub_unbox_f64(const JitSvEmit *se, const SsubVal *v)
{
    ir_ctx *ctx = se->ctx;
    if (v->type == JT_F64) return v->ref;
    if (v->type == JT_I64) return ir_INT2FP(IR_DOUBLE, v->ref);
    if (v->type == JT_SV)  return jit_sv_emit_unbox_nv(se, v->ref, TRUE, TRUE);
    return IR_UNUSED;
}

static ir_ref
ssub_emit_store_sv_fast(ir_ctx *ctx, ir_ref thx_ref, ir_ref dst_sv, ir_ref src_sv)
{
    return jit_sv_emit_store_sv_fast(ctx, thx_ref, dst_sv, src_sv);
}

static I32
jit_stateful_leave_pad(pTHX_ CV *cv, PAD *old_comppad, SV **old_curpad, I32 old_depth,
                       const PADOFFSET *locals, U16 num_locals, bool is_throw)
{
    PADLIST *pl = CvPADLIST(cv);
    I32 my_d = old_depth + 1;
    PAD *my_pad = (pl && my_d >= 1 && my_d <= PadlistMAX(pl))
                  ? PadlistARRAY(pl)[my_d] : NULL;
    SV **callee_pad = my_pad ? PadARRAY(my_pad) : NULL;
    if (!is_throw) {
        I32 cjr = callee_pad
                  ? jit_stateful_clear_locals(aTHX_ callee_pad, locals, num_locals) : 0;
        if (UNLIKELY(cjr != 0)) {
            if (CvDEPTH(cv) > old_depth) {
                CvDEPTH(cv) = old_depth;
            }
            if (my_pad && PL_comppad == my_pad) {
                PL_comppad = old_comppad;
                PL_curpad  = old_curpad;
            }
            return cjr;
        }
        CvDEPTH(cv) = old_depth;
        PL_comppad  = old_comppad;
        PL_curpad   = old_curpad;
        return 0;
    }
    if (CvDEPTH(cv) > old_depth) {
        CvDEPTH(cv) = old_depth;
    }
    if (my_pad && PL_comppad == my_pad) {
        PL_comppad = old_comppad;
        PL_curpad  = old_curpad;
    }
    return callee_pad ? jit_stateful_clear_locals(aTHX_ callee_pad, locals, num_locals) : 0;
}

static I32
jit_stateful_run_loop_nolocals(pTHX_ JitStatefulLoopSite *site, JitStatefulRet *ret)
{
    CV *cv = (ret && ret->callee_cv) ? ret->callee_cv : site->cv;
    PAD *saved_comppad = PL_comppad;
    SV **saved_curpad  = PL_curpad;
    I32  saved_depth   = CvDEPTH(cv);
    PADLIST *pl = CvPADLIST(cv);
    I32 new_d = saved_depth + 1;
    if (!pl || new_d > PadlistMAX(pl) || !PadlistARRAY(pl)[new_d]) {
        return jit_stateful_sub_deopt(aTHX_ cv, site->enterloop_op,
                                      site->cur_cop ? site->cur_cop : PL_curcop,
                                      saved_comppad, saved_curpad, saved_depth,
                                      site->bdepth, site->prologue_shifted,
                                      NULL, 0, NULL, NULL, 0, NULL, 0, ret);
    }
    CvDEPTH(cv) = new_d;
    PL_comppad  = PadlistARRAY(pl)[new_d];
    PL_curpad   = PadARRAY(PL_comppad);
    return jit_stateful_run_loop(aTHX_ site, saved_comppad, saved_curpad,
                                 saved_depth, ret);
}

static bool
ssub_is_outer_sigil_padix(const SsubCtx *sc, PADOFFSET padix, char sigil, SV **out_sv)
{
    if (!jit_sub_padname_is_outer(sc->pnl, padix, sigil)) {
        return FALSE;
    }
    {
        SV *sv = sc->pad1[padix];
        if (!sv || SvPADTMP(sv)) {
            return FALSE;
        }
        if (out_sv) *out_sv = sv;
        return TRUE;
    }
}

static bool
ssub_is_outer_padix(const SsubCtx *sc, PADOFFSET padix, SV **out_sv)
{
    return ssub_is_outer_sigil_padix(sc, padix, '$', out_sv);
}

static bool
ssub_is_local_scalar_padix(const SsubCtx *sc, PADOFFSET padix)
{
    return jit_sub_padname_is_local(sc->pnl, padix, '$');
}

static bool
ssub_add_local(SsubCtx *sc, PADOFFSET padix)
{
    U16 i;
    for (i = 0; i < sc->num_locals; i++) {
        if (sc->locals[i] == padix) {
            return TRUE;
        }
    }
    if (sc->num_locals >= SSUB_MAX_LOCALS) {
        return FALSE;
    }
    sc->locals[sc->num_locals++] = padix;
    return TRUE;
}

static bool
ssub_record_outer_sv(SsubCtx *sc, SV *sv)
{
    U16 i;
    if (!sv) return FALSE;
    for (i = 0; i < sc->num_outer_svs; i++) {
        if (sc->outer_svs[i] == sv) return TRUE;
    }
    if (sc->num_outer_svs >= 32) {
        return FALSE;
    }
    sc->outer_svs[sc->num_outer_svs++] = sv;
    return TRUE;
}

static bool
ssub_has_op(const SsubCtx *sc, const OP *op)
{
    U16 i;
    for (i = 0; i < sc->num_ops; i++) {
        if (sc->ops[i] == op) return TRUE;
    }
    return FALSE;
}

static I32
ssub_find_block(const SsubCtx *sc, const OP *op)
{
    U16 i;
    for (i = 0; i < sc->num_blocks; i++) {
        if (sc->blocks[i].leader_op == op) return (I32)i;
    }
    return -1;
}

static I32
ssub_add_block(SsubCtx *sc, OP *leader, bool is_cold)
{
    I32 idx = ssub_find_block(sc, leader);
    if (idx >= 0) {
        if (!is_cold) {
            sc->blocks[idx].is_cold = FALSE;
        }
        return idx;
    }
    if (sc->num_blocks >= SSUB_MAX_BLOCKS) {
        return -1;
    }
    idx = (I32)sc->num_blocks++;
    memset(&sc->blocks[idx], 0, sizeof(SsubBlock));
    sc->blocks[idx].leader_op = leader;
    sc->blocks[idx].is_cold   = is_cold;
    return idx;
}

static bool
ssub_add_edge(SsubCtx *sc, U16 from, U16 to)
{
    SsubBlock *bf = &sc->blocks[from];
    SsubBlock *bt = &sc->blocks[to];
    U16 i;
    if (bf->num_succs >= 2) {
        return FALSE;
    }
    bf->succ[bf->num_succs++] = to;
    for (i = 0; i < bt->num_preds; i++) {
        if (bt->preds[i] == from) return TRUE;
    }
    if (bt->num_preds >= SSUB_MAX_PREDS) {
        return FALSE;
    }
    bt->preds[bt->num_preds++] = from;
    return TRUE;
}

static I32
ssub_find_call_by_entersub(const SsubCtx *sc, const OP *op)
{
    U16 i;
    for (i = 0; i < sc->num_calls; i++) {
        if (sc->calls[i].entersub_op == op) return (I32)i;
    }
    return -1;
}

static I32
ssub_find_cclass(const SsubCtx *sc, const OP *op)
{
    U16 i;
    for (i = 0; i < sc->num_cclasses; i++) {
        if (sc->cclasses[i].match_op == op) return (I32)i;
    }
    return -1;
}

static I32
ssub_find_substr(const SsubCtx *sc, const OP *op)
{
    U16 i;
    for (i = 0; i < sc->num_substrs; i++) {
        if (sc->substr_ops[i] == op) return (I32)i;
    }
    return -1;
}

static I32
ssub_find_ref(const SsubCtx *sc, const OP *op)
{
    U16 i;
    for (i = 0; i < sc->num_refs; i++) {
        if (sc->ref_ops[i] == op) return (I32)i;
    }
    return -1;
}

static I32
ssub_find_mderef(const SsubCtx *sc, const OP *op)
{
    U16 i;
    for (i = 0; i < sc->num_mderefs; i++) {
        if (sc->mderefs[i].op == op) return (I32)i;
    }
    return -1;
}

static I32
ssub_find_enterloop(const SsubCtx *sc, const OP *op)
{
    U16 i;
    for (i = 0; i < sc->num_enterloops; i++) {
        if (sc->enterloop_ops[i] == op) return (I32)i;
    }
    return -1;
}

static bool
ssub_decode_multideref(pTHX_ SsubCtx *sc, OP *op, SsubMderef *plan)
{
    U8 s;
    IV max_defgv = (IV)JIT_STATEFUL_MAX_ARGS - (IV)sc->prologue_shifted;
    if (!jit_sub_decode_multideref(aTHX_ op, plan, max_defgv, TRUE, TRUE)) {
        return FALSE;
    }
    for (s = 0; s < plan->num_steps; s++) {
        const SsubMdStep *st = &plan->steps[s];
        if (st->root_padix != 0) {
            SV *osv = NULL;
            char sigil = (st->kind == SMSTEP_PAD_HV) ? '%'
                       : ((st->kind == SMSTEP_PAD_AV) ? '@' : '$');
            if (ssub_is_outer_sigil_padix(sc, st->root_padix, sigil, &osv)) {
                if (!ssub_record_outer_sv(sc, osv)) return FALSE;
            }
            else if (sigil == '$' && ssub_is_local_scalar_padix(sc, st->root_padix)) {
                if (!ssub_add_local(sc, st->root_padix)) return FALSE;
            }
            else if (sigil == '%' && sc->slurp_hv_padix != 0
                     && st->root_padix == sc->slurp_hv_padix) {
                /* Already registered in sc->locals by ssub_parse_prologue */
            }
            else {
                return FALSE;
            }
        }
        if (!st->is_const_idx && st->idx_padix != 0) {
            SV *osv = NULL;
            if (ssub_is_outer_padix(sc, st->idx_padix, &osv)) {
                if (!ssub_record_outer_sv(sc, osv)) return FALSE;
            }
            else if (ssub_is_local_scalar_padix(sc, st->idx_padix)) {
                if (!ssub_add_local(sc, st->idx_padix)) return FALSE;
            }
            else {
                return FALSE;
            }
        }
    }
    return TRUE;
}

static bool
ssub_parse_prologue(pTHX_ SsubCtx *sc)
{
    OP *op = sc->first_op;
    U8 i;
    PERL_UNUSED_CONTEXT;
    if (!op) return FALSE;

    /* 1. Perl 5.44 signatures: sub foo ($a, $b = 10, ...) */
    if (op->op_type == OP_MULTIPARAM) {
        struct op_multiparam_aux *aux =
            (struct op_multiparam_aux *)cUNOP_AUXx(op)->op_aux;
        if (!aux || aux->n_named != 0 || aux->slurpy != 0
            || aux->min_args > aux->n_positional
            || aux->n_positional < 1 || aux->n_positional > JIT_STATEFUL_MAX_ARGS
            || !op->op_next) {
            return FALSE;
        }
        for (i = 0; i < (U8)aux->n_positional; i++) {
            PADOFFSET pix = aux->param_padix[i];
            if (!ssub_is_local_scalar_padix(sc, pix) || !ssub_add_local(sc, pix)) {
                return FALSE;
            }
            sc->param_padix[i] = pix;
        }
        sc->num_params       = (U8)aux->n_positional;
        sc->min_params       = (U8)aux->min_args;
        sc->prologue_shifted = 0;
        sc->is_exact_arity   = TRUE;
        sc->body_start       = op->op_next;
        return TRUE;
    }

    /* 2. Classic list unpack: my ($self, $x, ...) = @_; or my ($class, %args) = @_; */
    if (op->op_type == OP_PADRANGE
        && (op->op_private & OPpLVAL_INTRO)
        && (op->op_flags & OPf_SPECIAL)) {
        U8 cnt = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
        OP *aassign = op->op_next;
        bool has_slurp_hv = FALSE;
        U8 n_scalar;
        if (cnt < 1 || cnt > JIT_STATEFUL_MAX_ARGS + 1 || op->op_targ == 0
            || !aassign || aassign->op_type != OP_AASSIGN
            || (aassign->op_flags & OPf_MOD)
            || (aassign->op_flags & OPf_WANT) != OPf_WANT_VOID
            || !aassign->op_next) {
            return FALSE;
        }
        if (jit_sub_padname_is_local(sc->pnl, op->op_targ + (cnt - 1), '%')) {
            has_slurp_hv = TRUE;
            n_scalar = (U8)(cnt - 1);
            if (n_scalar > JIT_STATEFUL_MAX_ARGS) {
                return FALSE;
            }
        }
        else {
            if (cnt > JIT_STATEFUL_MAX_ARGS
                || (aassign->op_private & OPpASSIGN_COMMON_AGG)) {
                return FALSE;
            }
            n_scalar = cnt;
        }
        for (i = 0; i < n_scalar; i++) {
            PADOFFSET pix = op->op_targ + i;
            if (!ssub_is_local_scalar_padix(sc, pix) || !ssub_add_local(sc, pix)) {
                return FALSE;
            }
            sc->param_padix[i] = pix;
        }
        if (has_slurp_hv) {
            PADOFFSET hpix = op->op_targ + n_scalar;
            if (!ssub_add_local(sc, hpix)) {
                return FALSE;
            }
            sc->slurp_hv_padix = hpix;
        }
        sc->num_params       = n_scalar;
        sc->min_params       = 0;
        sc->prologue_shifted = 0;
        sc->is_exact_arity   = FALSE;
        sc->body_start       = aassign->op_next;
        return TRUE;
    }

    /* 3. Leading shift unpack: my $self = shift; [my ($a, $b) = @_; | my %args = @_;] */
    if (op->op_type == OP_SHIFT) {
        OP *cur = op;
        U8 cnt = 0;
        while (cur && cur->op_type == OP_SHIFT) {
            OP *st = cur->op_next;
            if ((cur->op_flags & (OPf_KIDS | OPf_MOD))
                || !st || st->op_type != OP_PADSV_STORE
                || !(st->op_private & OPpLVAL_INTRO)
                || cnt >= JIT_STATEFUL_MAX_ARGS
                || !ssub_is_local_scalar_padix(sc, st->op_targ)
                || !ssub_add_local(sc, st->op_targ)) {
                if (cnt > 0) {
                    break;
                }
                return FALSE;
            }
            sc->param_padix[cnt++] = st->op_targ;
            cur = st->op_next;
            while (cur && (cur->op_type == OP_NEXTSTATE || cur->op_type == OP_NULL)) {
                if (cur->op_type == OP_NEXTSTATE
                    && (CopHINTS_get((const COP *)cur) & (HINT_BYTES | HINT_LOCALE))) {
                    return FALSE;
                }
                cur = cur->op_next;
            }
        }
        if (cnt == 0 || !cur) {
            return FALSE;
        }
        sc->prologue_shifted = cnt;
        /* M24/M29: support mixed `my $self = shift; my ($a, $b) = @_;` and `my %args = @_;` */
        if (cur->op_type == OP_PADRANGE
            && (cur->op_private & OPpLVAL_INTRO)
            && (cur->op_flags & OPf_SPECIAL)) {
            U8 cnt2 = (U8)(cur->op_private & OPpPADRANGE_COUNTMASK);
            OP *aassign = cur->op_next;
            bool slurp2 = (cnt2 >= 1 && cur->op_targ != 0
                           && jit_sub_padname_is_local(sc->pnl, cur->op_targ + (cnt2 - 1), '%'))
                          ? TRUE : FALSE;
            U8 n_sc2 = slurp2 ? (U8)(cnt2 - 1) : cnt2;
            if (cnt2 >= 1 && (U8)(cnt + n_sc2) <= JIT_STATEFUL_MAX_ARGS
                && cur->op_targ != 0
                && aassign && aassign->op_type == OP_AASSIGN
                && !(aassign->op_flags & OPf_MOD)
                && (slurp2 || !(aassign->op_private & OPpASSIGN_COMMON_AGG))
                && (aassign->op_flags & OPf_WANT) == OPf_WANT_VOID
                && aassign->op_next) {
                bool ok2 = TRUE;
                for (i = 0; i < n_sc2; i++) {
                    PADOFFSET pix = cur->op_targ + i;
                    if (!ssub_is_local_scalar_padix(sc, pix)) {
                        ok2 = FALSE;
                        break;
                    }
                }
                if (ok2) {
                    for (i = 0; i < n_sc2; i++) {
                        PADOFFSET pix = cur->op_targ + i;
                        if (!ssub_add_local(sc, pix)) {
                            return FALSE;
                        }
                        sc->param_padix[cnt + i] = pix;
                    }
                    if (slurp2) {
                        PADOFFSET hpix = cur->op_targ + n_sc2;
                        if (!ssub_add_local(sc, hpix)) {
                            return FALSE;
                        }
                        sc->slurp_hv_padix = hpix;
                    }
                    cnt = (U8)(cnt + n_sc2);
                    cur = aassign->op_next;
                }
            }
        }
        sc->num_params       = cnt;
        sc->min_params       = 0;
        sc->is_exact_arity   = FALSE;
        sc->body_start       = cur;
        return TRUE;
    }

    /* 4. 0-arg sub (or direct $_[k] access) */
    sc->num_params       = 0;
    sc->min_params       = 0;
    sc->prologue_shifted = 0;
    sc->is_exact_arity   = FALSE;
    sc->body_start       = op;
    return TRUE;
}

/* Check if a linear span starting at `start_op` (up to a branch/return/enterloop)
 * consists only of supported ops. Records discovered ops in sc->ops[]. */
typedef struct {
    U16 num_ops;
    U16 num_locals;
    U16 num_outer_svs;
    U16 num_calls;
    U16 num_cclasses;
    U16 num_substrs;
    U16 num_refs;
    U16 num_mderefs;
    U16 num_enterloops;
    bool has_enterloop;
} SsubSave;

static void
ssub_save(const SsubCtx *sc, SsubSave *s)
{
    s->num_ops        = sc->num_ops;
    s->num_locals     = sc->num_locals;
    s->num_outer_svs  = sc->num_outer_svs;
    s->num_calls      = sc->num_calls;
    s->num_cclasses   = sc->num_cclasses;
    s->num_substrs    = sc->num_substrs;
    s->num_refs       = sc->num_refs;
    s->num_mderefs    = sc->num_mderefs;
    s->num_enterloops = sc->num_enterloops;
    s->has_enterloop  = sc->has_enterloop;
}

static void
ssub_restore(SsubCtx *sc, const SsubSave *s)
{
    sc->num_ops        = s->num_ops;
    sc->num_locals     = s->num_locals;
    sc->num_outer_svs  = s->num_outer_svs;
    sc->num_calls      = s->num_calls;
    sc->num_cclasses   = s->num_cclasses;
    sc->num_substrs    = s->num_substrs;
    sc->num_refs       = s->num_refs;
    sc->num_mderefs    = s->num_mderefs;
    sc->num_enterloops = s->num_enterloops;
    sc->has_enterloop  = s->has_enterloop;
}

static bool
ssub_discover_from(pTHX_ SsubCtx *sc, OP *op, COP *cur_cop, U16 depth,
                   OP **cold_targets, U16 *num_cold)
{
    if (depth > 32) {
        return FALSE;
    }
    while (op) {
        OPCODE t;
        if (ssub_has_op(sc, op)) {
            return TRUE;
        }
        if (sc->num_ops >= SSUB_MAX_OPS) {
            return FALSE;
        }
        t = op->op_type;

        if (t == OP_NEXTSTATE) {
            if (CopHINTS_get((const COP *)op) & (HINT_BYTES | HINT_LOCALE)) {
                return FALSE;
            }
            cur_cop = (COP *)op;
            sc->ops[sc->num_ops++] = op;
            op = op->op_next;
            continue;
        }
        if (t == OP_NULL || t == OP_ENTER || t == OP_LEAVE || t == OP_UNSTACK) {
            sc->ops[sc->num_ops++] = op;
            op = op->op_next;
            continue;
        }
        if (t == OP_RETURN || t == OP_LEAVESUB) {
            if (t == OP_RETURN && (op->op_flags & OPf_WANT) == OPf_WANT_LIST) {
                return FALSE;
            }
            sc->ops[sc->num_ops++] = op;
            return TRUE;
        }
        if (t == OP_ENTERLOOP) {
            OP *ll = cLOOPx(op)->op_lastop;
            if (!ll || ll->op_type != OP_LEAVELOOP
                || (op->op_flags & ~(OPf_WANT | OPf_PARENS)) != 0
                || sc->num_enterloops >= SSUB_MAX_LOOPS) {
                return FALSE;
            }
            sc->enterloop_ops[sc->num_enterloops++] = op;
            sc->has_enterloop = TRUE;
            sc->ops[sc->num_ops++] = op;
            return TRUE;
        }

        if (t == OP_AND || t == OP_OR || t == OP_DOR || t == OP_COND_EXPR
            || t == OP_DORASSIGN || t == OP_ORASSIGN || t == OP_PARAMTEST) {
            OP *oth = cLOGOPx(op)->op_other;
            OP *nxt = op->op_next;
            bool ok_o = FALSE, ok_n = FALSE;
            SsubSave sv_o, sv_n;
            if (!oth || !nxt) return FALSE;
            if (t == OP_PARAMTEST) {
                bool found_p = FALSE;
                U8 pi;
                for (pi = 0; pi < sc->num_params; pi++) {
                    if (sc->param_padix[pi] == op->op_targ) {
                        found_p = TRUE;
                        break;
                    }
                }
                if (!found_p) return FALSE;
            }
            sc->ops[sc->num_ops++] = op;

            ssub_save(sc, &sv_o);
            ok_o = ssub_discover_from(aTHX_ sc, oth, cur_cop, (U16)(depth + 1),
                                      cold_targets, num_cold);
            if (!ok_o) {
                ssub_restore(sc, &sv_o);
            }

            ssub_save(sc, &sv_n);
            ok_n = ssub_discover_from(aTHX_ sc, nxt, cur_cop, (U16)(depth + 1),
                                      cold_targets, num_cold);
            if (!ok_n) {
                ssub_restore(sc, &sv_n);
            }

            if (!ok_o && !ok_n) {
                return FALSE;
            }
            if (!ok_o) {
                if (*num_cold >= SSUB_MAX_BLOCKS) return FALSE;
                cold_targets[(*num_cold)++] = oth;
            }
            if (!ok_n) {
                if (*num_cold >= SSUB_MAX_BLOCKS) return FALSE;
                cold_targets[(*num_cold)++] = nxt;
            }
            return TRUE;
        }

        switch (t) {
        case OP_PUSHMARK:
            /* Allow pushmark for direct/method calls, `return ...;`, or `($a, $b) = (c1, c2);` */
            sc->ops[sc->num_ops++] = op;
            op = op->op_next;
            continue;
        case OP_GV:
            /* Allow `*_` feeding `OP_RV2AV` (`scalar(@_)`) */
            if (op->op_next && op->op_next->op_type == OP_RV2AV
                && cGVOPx_gv(op) == PL_defgv) {
                sc->ops[sc->num_ops++] = op;
                op = op->op_next;
                continue;
            }
            /* fall through */
        case OP_METHOD_NAMED: {
            OP *es = op->op_next;
            U8 want;
            bool is_tail = FALSE;
            bool is_meth = (t == OP_METHOD_NAMED) ? TRUE : FALSE;
            SV *dsv = NULL;
            CV *ccv = NULL;
            OP *fop = NULL;
            if (!es || es->op_type != OP_ENTERSUB
                || !(es->op_flags & OPf_STACKED) || (es->op_flags & OPf_MOD)) {
                return FALSE;
            }
            want = (es->op_flags & OPf_WANT);
            if (want == OPf_WANT_LIST) return FALSE;
            if (want == 0) { /* runtime-inherited GIMME_V (tail return) */
                OP *enxt = es->op_next;
                if (!enxt
                    || !((enxt->op_type == OP_RETURN
                          && (enxt->op_flags & OPf_WANT) != OPf_WANT_LIST)
                         || enxt->op_type == OP_LEAVESUB)) {
                    return FALSE;
                }
                is_tail = TRUE;
            }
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
                fop = ccv ? jit_cv_first_op(ccv) : NULL;
            }
            if (sc->num_calls >= SSUB_MAX_CALLS || sc->num_ops + 2 > SSUB_MAX_OPS) {
                return FALSE;
            }
            {
                SsubCall *c = &sc->calls[sc->num_calls++];
                c->gv_op           = op;
                c->entersub_op     = es;
                c->dispatch_sv     = dsv;
                c->callee_cv       = ccv;
                c->callee_first_op = fop;
                c->call_cop        = cur_cop;
                c->want_val        = (want == OPf_WANT_VOID) ? 0 : 1;
                c->is_method       = is_meth;
                c->is_tail_return  = is_tail;
            }
            sc->ops[sc->num_ops++] = op;
            sc->ops[sc->num_ops++] = es;
            op = es->op_next;
            continue;
        }
        case OP_CONST:
            if ((op->op_flags & OPf_WANT) == OPf_WANT_LIST) return FALSE;
            break;
        case OP_PADSV: {
            SV *osv = NULL;
            if (op->op_private & OPpPAD_STATE) return FALSE;
            if (op->op_private & OPpLVAL_INTRO) {
                if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID
                    || !ssub_is_local_scalar_padix(sc, op->op_targ)
                    || !ssub_add_local(sc, op->op_targ)) {
                    return FALSE;
                }
            }
            else if (ssub_is_outer_padix(sc, op->op_targ, &osv)) {
                if (!ssub_record_outer_sv(sc, osv)) return FALSE;
            }
            else if (ssub_is_local_scalar_padix(sc, op->op_targ)) {
                if (!ssub_add_local(sc, op->op_targ)) return FALSE;
            }
            else {
                return FALSE;
            }
            break;
        }
        case OP_PADSV_STORE: {
            SV *osv = NULL;
            if (op->op_private & OPpPAD_STATE) return FALSE;
            if (op->op_private & OPpLVAL_INTRO) {
                if (!ssub_is_local_scalar_padix(sc, op->op_targ)
                    || !ssub_add_local(sc, op->op_targ)) {
                    return FALSE;
                }
            }
            else if (ssub_is_outer_padix(sc, op->op_targ, &osv)) {
                if (!ssub_record_outer_sv(sc, osv)) return FALSE;
            }
            else if (ssub_is_local_scalar_padix(sc, op->op_targ)) {
                if (!ssub_add_local(sc, op->op_targ)) return FALSE;
            }
            else {
                return FALSE;
            }
            break;
        }
        case OP_PADRANGE: {
            U8 cnt = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
            U8 k;
            if (cnt == 0 || cnt > 4 || op->op_targ == 0) return FALSE;
            if ((op->op_private & OPpLVAL_INTRO)
                && (op->op_flags & OPf_WANT) == OPf_WANT_VOID) {
                for (k = 0; k < cnt; k++) {
                    if (!ssub_is_local_scalar_padix(sc, op->op_targ + k)
                        || !ssub_add_local(sc, op->op_targ + k)) {
                        return FALSE;
                    }
                }
            }
            else if (!(op->op_private & OPpLVAL_INTRO)
                     && op->op_next && op->op_next->op_type == OP_AASSIGN
                     && (op->op_next->op_flags & OPf_WANT) == OPf_WANT_VOID
                     && !(op->op_next->op_private & (OPpASSIGN_COMMON_AGG | OPpASSIGN_COMMON_SCALAR))) {
                for (k = 0; k < cnt; k++) {
                    SV *osv = NULL;
                    if (ssub_is_outer_padix(sc, op->op_targ + k, &osv)) {
                        if (!ssub_record_outer_sv(sc, osv)) return FALSE;
                    }
                    else if (ssub_is_local_scalar_padix(sc, op->op_targ + k)) {
                        if (!ssub_add_local(sc, op->op_targ + k)) return FALSE;
                    }
                    else {
                        return FALSE;
                    }
                }
            }
            else if (!(op->op_private & OPpLVAL_INTRO)
                     && !(op->op_flags & OPf_SPECIAL)
                     && op->op_next && op->op_next->op_type != OP_AASSIGN) {
                /* Call argument-list fusion: pushmark + consecutive padsvs */
                for (k = 0; k < cnt; k++) {
                    SV *osv = NULL;
                    if (ssub_is_outer_padix(sc, op->op_targ + k, &osv)) {
                        if (!ssub_record_outer_sv(sc, osv)) return FALSE;
                    }
                    else if (ssub_is_local_scalar_padix(sc, op->op_targ + k)) {
                        if (!ssub_add_local(sc, op->op_targ + k)) return FALSE;
                    }
                    else {
                        return FALSE;
                    }
                }
            }
            else {
                return FALSE;
            }
            break;
        }
        case OP_AASSIGN:
            if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID
                || (op->op_private & (OPpASSIGN_COMMON_AGG | OPpASSIGN_COMMON_SCALAR))) {
                return FALSE;
            }
            break;
        case OP_SASSIGN:
            break;
        case OP_LINESEQ:
            break;
        case OP_PARAMSTORE:
            if (op->op_targ == 0 || !ssub_is_local_scalar_padix(sc, op->op_targ)
                || !ssub_add_local(sc, op->op_targ)) {
                return FALSE;
            }
            break;
        case OP_SHIFT:
            if ((op->op_flags & (OPf_KIDS | OPf_MOD))
                || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR) {
                return FALSE;
            }
            sc->uses_raw_defav = TRUE;
            break;
        case OP_GVSV: {
            GV *gv = cGVOPx_gv(op);
            if (!gv || !isGV(gv) || (op->op_private & OPpLVAL_INTRO)) return FALSE;
            break;
        }
        case OP_UNDEF:
            if (op->op_private & OPpTARGET_MY) {
                SV *osv = NULL;
                if (op->op_private & OPpLVAL_INTRO) return FALSE;
                if (ssub_is_outer_padix(sc, op->op_targ, &osv)) {
                    if (!ssub_record_outer_sv(sc, osv)) return FALSE;
                }
                else if (ssub_is_local_scalar_padix(sc, op->op_targ)) {
                    if (!ssub_add_local(sc, op->op_targ)) return FALSE;
                }
                else {
                    return FALSE;
                }
            }
            else if (op->op_flags & OPf_KIDS) {
                return FALSE;
            }
            break;
        case OP_AELEMFAST: {
            I8 idx = (I8)op->op_private;
            if ((op->op_flags & OPf_MOD) || !cGVOPx_gv(op) || cGVOPx_gv(op) != PL_defgv
                || idx < 0 || (int)sc->prologue_shifted + (int)idx >= JIT_STATEFUL_MAX_ARGS) {
                return FALSE;
            }
            sc->uses_raw_defav = TRUE;
            break;
        }
        case OP_MULTIDEREF: {
            if (sc->num_mderefs >= SSUB_MAX_MDEREF) return FALSE;
            if (!ssub_decode_multideref(aTHX_ sc, op, &sc->mderefs[sc->num_mderefs])) {
                return FALSE;
            }
            if (sc->mderefs[sc->num_mderefs].steps[0].root_is_defgv) {
                sc->uses_raw_defav = TRUE;
            }
            sc->num_mderefs++;
            break;
        }
        case OP_RV2AV: {
            OP *kid;
            if ((op->op_flags & OPf_MOD) || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_KIDS)
                || (op->op_private & (OPpLVAL_INTRO | OPpOUR_INTRO | OPpSLICE))) {
                return FALSE;
            }
            kid = cUNOPx(op)->op_first;
            if (kid && kid->op_type == OP_GV && OpSIBLING(kid) == NULL) {
                if (cGVOPx_gv(kid) != PL_defgv || (op->op_flags & OPf_REF)) {
                    return FALSE;
                }
            }
            break;
        }
        case OP_AV2ARYLEN:
            if ((op->op_flags & OPf_MOD) || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR) {
                return FALSE;
            }
            break;
        case OP_RV2HV:
            if ((op->op_flags & OPf_MOD) || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
                || !(op->op_flags & OPf_REF) || !(op->op_flags & OPf_KIDS)
                || (op->op_private & (OPpLVAL_INTRO | OPpOUR_INTRO | OPpSLICE | OPpMAYBE_LVSUB))) {
                return FALSE;
            }
            break;
        case OP_HELEM:
        case OP_AELEM:
            if ((op->op_flags & OPf_MOD) || (op->op_private & (OPpLVAL_INTRO | OPpLVAL_DEFER))
                || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR) {
                return FALSE;
            }
            break;
        case OP_EXISTS: {
            OP *kid;
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)
                || (op->op_flags & OPf_WANT) == OPf_WANT_LIST) {
                return FALSE;
            }
            kid = cUNOPx(op)->op_first;
            if (!kid || kid->op_type != OP_NULL || kid->op_targ != OP_HELEM) {
                return FALSE;
            }
            break;
        }
        case OP_REF:
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)
                || sc->num_refs >= SSUB_MAX_REFS) {
                return FALSE;
            }
            sc->ref_ops[sc->num_refs++] = op;
            break;
        case OP_ISA:
        case OP_BLESSED:
        case OP_REFTYPE:
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)
                || (op->op_flags & OPf_WANT) != OPf_WANT_SCALAR) {
                return FALSE;
            }
            break;
        case OP_MULTIPLY:
        case OP_DIVIDE:
        case OP_POW:
            if ((op->op_private & OPpTARGET_MY) || (op->op_flags & (OPf_MOD | OPf_STACKED))) {
                return FALSE;
            }
            break;
        case OP_SQRT:
        case OP_NEGATE:
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)
                || (op->op_private & OPpTARGET_MY)) {
                return FALSE;
            }
            break;
        case OP_EMPTYAVHV:
            if ((op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO | OPpTARGET_MY))
                || (op->op_flags & OPf_MOD)) {
                return FALSE;
            }
            break;
        case OP_PADHV: {
            SV *osv = NULL;
            if ((op->op_private & (OPpLVAL_INTRO | OPpOUR_INTRO | OPpPAD_STATE))
                || !(op->op_flags & OPf_REF)
                || !op->op_next || op->op_next->op_type != OP_SREFGEN) {
                return FALSE;
            }
            if (sc->slurp_hv_padix != 0 && op->op_targ == sc->slurp_hv_padix) {
                /* Local slurped hash %args */
            }
            else if (ssub_is_outer_sigil_padix(sc, op->op_targ, '%', &osv)) {
                if (!ssub_record_outer_sv(sc, osv)) return FALSE;
            }
            else {
                return FALSE;
            }
            break;
        }
        case OP_SREFGEN:
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)) {
                return FALSE;
            }
            break;
        case OP_ANONHASH:
        case OP_ANONLIST:
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_SPECIAL)) {
                return FALSE;
            }
            break;
        case OP_BLESS:
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)
                || (op->op_private & OPpARG2_MASK) != 2) {
                return FALSE;
            }
            break;
        case OP_LENGTH:
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)
                || (op->op_private & OPpTARGET_MY)) {
                return FALSE;
            }
            break;
        case OP_DEFINED:
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)) return FALSE;
            break;
        case OP_NOT:
        case OP_SEQ: case OP_SNE: case OP_SLT: case OP_SLE: case OP_SGT: case OP_SGE:
        case OP_GT:  case OP_LT:  case OP_GE:  case OP_LE:  case OP_EQ:  case OP_NE:
            break;
        case OP_PREINC: case OP_PREDEC: case OP_POSTINC: case OP_POSTDEC:
            if (op->op_flags & OPf_MOD) return FALSE;
            break;
        case OP_ADD:
        case OP_SUBTRACT:
            if ((op->op_private & OPpTARGET_MY) || (op->op_flags & OPf_MOD)) return FALSE;
            if ((op->op_flags & OPf_STACKED) && t != OP_ADD) return FALSE;
            break;
        case OP_BIT_AND:
        case OP_BIT_OR:
        case OP_BIT_XOR:
        case OP_NBIT_AND:
        case OP_NBIT_OR:
        case OP_NBIT_XOR:
            if ((op->op_private & OPpTARGET_MY) || (op->op_flags & (OPf_MOD | OPf_STACKED))) {
                return FALSE;
            }
            break;
        case OP_SUBSTR: {
            int argc = 0;
            OP *k;
            if ((op->op_flags & OPf_MOD) || !(op->op_flags & OPf_KIDS)
                || (op->op_private & (OPpSUBSTR_REPL_FIRST | OPpTARGET_MY))
                || sc->num_substrs >= SSUB_MAX_SUBSTR) {
                return FALSE;
            }
            k = cLISTOPx(op)->op_first;
            if (k && (k->op_type == OP_PUSHMARK
                      || (k->op_type == OP_NULL && k->op_targ == OP_PUSHMARK))) {
                k = OpSIBLING(k);
            }
            for (; k; k = OpSIBLING(k)) argc++;
            if (argc != 3 || (op->op_private & OPpARG4_MASK) != 3) return FALSE;
            sc->substr_ops[sc->num_substrs++] = op;
            break;
        }
        case OP_MATCH: {
            PMOP *pm = cPMOPx(op);
            REGEXP *rx = PM_GETRE(pm);
            U64 lo = 0, hi = 0;
            U8 flags = 0;
            SV *osv = NULL;
            if (!rx || !(op->op_flags & OPf_STACKED ? 0 : 1)
                || (pm->op_pmflags & (PMf_GLOBAL | PMf_KEEP | PMf_CONTINUE | PMf_ONCE))
                || (op->op_flags & OPf_WANT) == OPf_WANT_LIST
                || op->op_targ == 0
                || sc->num_cclasses >= SSUB_MAX_CCLASS) {
                return FALSE;
            }
            if (ssub_is_outer_padix(sc, op->op_targ, &osv)) {
                if (!ssub_record_outer_sv(sc, osv)) return FALSE;
            }
            else if (ssub_is_local_scalar_padix(sc, op->op_targ)) {
                if (!ssub_add_local(sc, op->op_targ)) return FALSE;
            }
            else {
                return FALSE;
            }
            if (!jit_analyze_cclass_rx(aTHX_ rx, &lo, &hi, &flags)) {
                return FALSE;
            }
            {
                SsubCclass *cc = &sc->cclasses[sc->num_cclasses++];
                memset(cc, 0, sizeof(*cc));
                cc->match_op         = op;
                cc->spec.lo_mask     = lo;
                cc->spec.hi_mask     = hi;
                cc->spec.flags       = flags;
                cc->spec.pm_op       = pm;
                cc->spec.expected_rx = rx;
            }
            break;
        }
        default:
            return FALSE;
        }

        sc->ops[sc->num_ops++] = op;
        op = op->op_next;
    }
    return FALSE;
}

static bool
ssub_op_is_void_boundary(const OP *op)
{
    if (!op) return FALSE;
    switch (op->op_type) {
    case OP_NEXTSTATE:
    case OP_LEAVE:
    case OP_UNSTACK:
    case OP_ENTER:
    case OP_PUSHMARK:
        return TRUE;
    default:
        return FALSE;
    }
}

static bool
ssub_op_consumes_in_val(const OP *op)
{
    if (!op) return FALSE;
    switch (op->op_type) {
    case OP_AND:
    case OP_OR:
    case OP_DOR:
    case OP_DORASSIGN:
    case OP_ORASSIGN:
    case OP_COND_EXPR:
    case OP_NOT:
    case OP_DEFINED:
    case OP_PADSV_STORE:
    case OP_PARAMSTORE:
    case OP_SASSIGN:
    case OP_RETURN:
    case OP_LEAVESUB:
        return TRUE;
    default:
        return FALSE;
    }
}

static bool
ssub_build_cfg(SsubCtx *sc, OP *const *cold_targets, U16 num_cold)
{
    U16 i, j;
    U16 indeg[SSUB_MAX_OPS];
    U8  num_succs[SSUB_MAX_BLOCKS];
    U16 succs[SSUB_MAX_BLOCKS][2];

    if (ssub_add_block(sc, sc->body_start, FALSE) < 0) return FALSE;
    for (i = 0; i < num_cold; i++) {
        if (!ssub_has_op(sc, cold_targets[i])) {
            if (ssub_add_block(sc, cold_targets[i], TRUE) < 0) return FALSE;
        }
    }
    for (i = 0; i < sc->num_ops; i++) {
        OP *op = sc->ops[i];
        if (op->op_type == OP_AND || op->op_type == OP_OR
            || op->op_type == OP_DOR || op->op_type == OP_COND_EXPR
            || op->op_type == OP_DORASSIGN || op->op_type == OP_ORASSIGN
            || op->op_type == OP_PARAMTEST) {
            OP *oth = cLOGOPx(op)->op_other;
            OP *nxt = op->op_next;
            if (ssub_add_block(sc, oth, !ssub_has_op(sc, oth)) < 0) return FALSE;
            if (ssub_add_block(sc, nxt, !ssub_has_op(sc, nxt)) < 0) return FALSE;
        }
    }
    memset(indeg, 0, sizeof(indeg));
    for (i = 0; i < sc->num_ops; i++) {
        OP *op = sc->ops[i];
        OP *t1 = NULL, *t2 = NULL;
        if (op->op_type == OP_RETURN || op->op_type == OP_LEAVESUB
            || op->op_type == OP_ENTERLOOP) {
            continue;
        }
        t1 = op->op_next;
        if (op->op_type == OP_AND || op->op_type == OP_OR
            || op->op_type == OP_DOR || op->op_type == OP_COND_EXPR
            || op->op_type == OP_DORASSIGN || op->op_type == OP_ORASSIGN
            || op->op_type == OP_PARAMTEST) {
            t2 = cLOGOPx(op)->op_other;
        }
        for (j = 0; j < sc->num_ops; j++) {
            if (sc->ops[j] == t1 || sc->ops[j] == t2) {
                indeg[j]++;
            }
        }
    }
    for (j = 0; j < sc->num_ops; j++) {
        if (indeg[j] >= 2) {
            if (ssub_add_block(sc, sc->ops[j], FALSE) < 0) return FALSE;
        }
    }

    /* Wire block edges */
    for (i = 0; i < sc->num_blocks; i++) {
        OP *op = sc->blocks[i].leader_op;
        if (sc->blocks[i].is_cold) {
            continue;
        }
        while (op) {
            OPCODE t = op->op_type;
            if (op != sc->blocks[i].leader_op) {
                I32 tb = ssub_find_block(sc, op);
                if (tb >= 0) {
                    if (!ssub_add_edge(sc, i, (U16)tb)) return FALSE;
                    break;
                }
            }
            if (t == OP_RETURN || t == OP_LEAVESUB || t == OP_ENTERLOOP) {
                break;
            }
            if (t == OP_AND || t == OP_OR || t == OP_DOR || t == OP_COND_EXPR
                || t == OP_DORASSIGN || t == OP_ORASSIGN || t == OP_PARAMTEST) {
                I32 bo = ssub_find_block(sc, cLOGOPx(op)->op_other);
                I32 bn = ssub_find_block(sc, op->op_next);
                if (bo < 0 || bn < 0) return FALSE;
                if (!ssub_add_edge(sc, i, (U16)bo)) return FALSE;
                if (!ssub_add_edge(sc, i, (U16)bn)) return FALSE;
                break;
            }
            op = op->op_next;
        }
    }

    /* Verify strict DAG (no backedges in prologue CFG) via shared CFG helper */
    {
        bool has_native_term = FALSE;
        for (i = 0; i < sc->num_blocks; i++) {
            num_succs[i] = sc->blocks[i].num_succs;
            succs[i][0]  = sc->blocks[i].succ[0];
            succs[i][1]  = sc->blocks[i].succ[1];
            if (!sc->blocks[i].is_cold && sc->blocks[i].num_succs == 0) {
                has_native_term = TRUE;
            }
        }
        if (!has_native_term) {
            return FALSE;
        }
    }
    return jit_sub_cfg_verify_dag_rpo(sc->num_blocks, num_succs, succs,
                                      NULL, NULL, NULL);
}

static void
ssub_dfs_rpo(const SsubCtx *sc, U16 b, U8 *vis, U16 *rpo_rev, U16 *cnt)
{
    U8 s;
    if (vis[b]) return;
    vis[b] = 1;
    for (s = 0; s < sc->blocks[b].num_succs; s++) {
        ssub_dfs_rpo(sc, sc->blocks[b].succ[s], vis, rpo_rev, cnt);
    }
    rpo_rev[(*cnt)++] = b;
}

/* Emit a cold deopt call returning I32 status directly from the stateful sub,
 * materializing any live expression stack values onto PL_stack_sp before resuming. */
static ir_ref
ssub_emit_pad_sv(ir_ctx *ctx, const SsubCtx *sc, bool is_cloned,
                 ir_ref curpad_ref, PADOFFSET padix, char sigil)
{
    SV *osv = NULL;
    if (!is_cloned && ssub_is_outer_sigil_padix(sc, padix, sigil, &osv)) {
        return ir_CONST_ADDR(osv);
    }
    return ir_LOAD_A(ir_ADD_OFFSET(curpad_ref, (intptr_t)(padix * sizeof(SV *))));
}

typedef struct JitStatefulDeoptBuf {
    JitStatefulDeoptArgs args;
    JitValue             stk_vals[SSUB_MAX_STACK];
} JitStatefulDeoptBuf;

static void
ssub_emit_cold_deopt(ir_ctx *ctx, ir_ref thx_ref, ir_ref cv_ref, OP *deopt_op, COP *deopt_cop,
                     bool has_locals, ir_ref old_comppad_slot, ir_ref old_curpad_slot,
                     ir_ref old_depth_slot, U8 bdepth, U8 prologue_shifted,
                     const JitRegion *reg,
                     ir_ref deopt_val_buf, ir_ref deopt_type_buf, ir_ref deopt_mark_buf,
                     const SsubVal *stk, int sp,
                     const int *mark_base, int mark_sp,
                     ir_ref out_ret_ref)
{
    ir_ref rc;
    ir_ref stk_vals_ref = ir_ADD_OFFSET(deopt_val_buf,
                              (intptr_t)offsetof(JitStatefulDeoptBuf, stk_vals));
    U8 n_stk = (sp > 0 && sp <= SSUB_MAX_STACK) ? (U8)sp : 0;
    U8 n_marks = (mark_sp > 0 && mark_sp <= 4 && mark_base) ? (U8)mark_sp : 0;
    U8 si, mi;
    for (si = 0; si < n_stk; si++) {
        ir_ref vslot = ir_ADD_OFFSET(stk_vals_ref, (intptr_t)(si * sizeof(JitValue)));
        ir_ref tslot = ir_ADD_OFFSET(deopt_type_buf, (intptr_t)si);
        ir_ref vv    = stk[si].ref;
        if (stk[si].type == JT_BOOL) {
            vv = ir_ZEXT_I64(vv);
        }
        ir_STORE(vslot, vv);
        ir_STORE(tslot, ir_CONST_U8(stk[si].type));
    }
    for (mi = 0; mi < n_marks; mi++) {
        ir_ref mslot = ir_ADD_OFFSET(deopt_mark_buf, (intptr_t)mi);
        ir_STORE(mslot, ir_CONST_U8((U8)mark_base[mi]));
    }
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, cv)),
             cv_ref);
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, deopt_op)),
             ir_CONST_ADDR(deopt_op));
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, deopt_cop)),
             ir_CONST_ADDR(deopt_cop));
    if (has_locals) {
        ir_ref oc = ir_LOAD_A(old_comppad_slot);
        ir_ref op = ir_LOAD_A(old_curpad_slot);
        ir_ref od = ir_LOAD_I32(old_depth_slot);
        ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, saved_comppad)),
                 oc);
        ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, saved_curpad)),
                 op);
        ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, saved_depth)),
                 od);
        ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, locals)),
                 ir_CONST_ADDR(reg->stateful_locals));
        ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, num_locals)),
                 ir_CONST_U16(reg->num_stateful_locals));
    }
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, stk_vals)),
             n_stk ? stk_vals_ref : ir_CONST_ADDR(NULL));
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, stk_types)),
             n_stk ? deopt_type_buf : ir_CONST_ADDR(NULL));
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, mark_offs)),
             n_marks ? deopt_mark_buf : ir_CONST_ADDR(NULL));
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, ret)),
             out_ret_ref);
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, bdepth)),
             ir_CONST_U8(bdepth));
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, prologue_shifted)),
             ir_CONST_U8(prologue_shifted));
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, n_stk)),
             ir_CONST_U8(n_stk));
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, n_marks)),
             ir_CONST_U8(n_marks));
    ir_STORE(ir_ADD_OFFSET(deopt_val_buf, (intptr_t)offsetof(JitStatefulDeoptArgs, has_locals)),
             ir_CONST_U8(has_locals ? 1 : 0));
#ifdef MULTIPLICITY
    rc = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_stateful_sub_deopt_args), thx_ref, deopt_val_buf);
#else
    (void)thx_ref;
    rc = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_stateful_sub_deopt_args), deopt_val_buf);
#endif
    ir_RETURN(rc);
}

typedef struct {
    ir_ref           thx_ref;
    ir_ref           cv_ref;
    OP              *deopt_op;
    COP             *deopt_cop;
    bool             has_locals;
    ir_ref           old_comppad_slot;
    ir_ref           old_curpad_slot;
    ir_ref           old_depth_slot;
    U8               bdepth;
    U8               prologue_shifted;
    const JitRegion *reg;
    ir_ref           deopt_val_buf;
    ir_ref           deopt_type_buf;
    ir_ref           deopt_mark_buf;
    const SsubVal   *stk;
    int              sp;
    const int       *mark_base;
    int              mark_sp;
    ir_ref           out_ret_ref;
} SsubSvFailCtx;

static ir_ref
ssub_emit_load_arg_sv(ir_ctx *ctx, ir_ref thx_ref, ir_ref out_ret_ref, U8 eff_idx)
{
    ir_ref argc_u8 = ir_LOAD_U8(ir_ADD_OFFSET(out_ret_ref, (intptr_t)offsetof(JitStatefulRet, argc)));
    ir_ref if_inb  = ir_IF(ir_ULT(ir_CONST_U8(eff_idx), argc_u8));
    ir_ref ends[3], vals[3];
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    ir_IF_TRUE(if_inb);
    {
        ir_ref at = ir_LOAD_U8(ir_ADD_OFFSET(out_ret_ref,
                        (intptr_t)(offsetof(JitStatefulRet, arg_types) + eff_idx)));
        ir_ref if_sv = ir_IF(ir_EQ(at, ir_CONST_U8(4))); /* JT_SV */
        ir_IF_TRUE(if_sv);
        {
            ir_ref raw = ir_LOAD_A(ir_ADD_OFFSET(out_ret_ref,
                             (intptr_t)(offsetof(JitStatefulRet, args)
                                        + eff_idx * sizeof(JitValue))));
            vals[0] = ir_COND(IR_ADDR, ir_NE(raw, ir_CONST_ADDR(NULL)),
                              raw, SSUB_PL_ADDR(thx_ref, sv_undef));
            ends[0] = ir_END();
        }
        ir_IF_FALSE_cold(if_sv);
        {
#ifdef MULTIPLICITY
            vals[1] = ir_CALL_3(IR_ADDR, ir_CONST_ADDR(jit_stateful_arg_to_sv),
                                thx_ref, out_ret_ref, ir_CONST_U8(eff_idx));
#else
            vals[1] = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_stateful_arg_to_sv),
                                out_ret_ref, ir_CONST_U8(eff_idx));
#endif
            ends[1] = ir_END();
        }
    }
    ir_IF_FALSE(if_inb);
    vals[2] = SSUB_PL_ADDR(thx_ref, sv_undef);
    ends[2] = ir_END();
    ir_MERGE_N(3, ends);
    return ir_PHI_N(IR_ADDR, 3, vals);
}

static void
ssub_sv_fail(ir_ctx *ctx, void *fctx)
{
    const SsubSvFailCtx *fc = (const SsubSvFailCtx *)fctx;
    ssub_emit_cold_deopt(ctx, fc->thx_ref, fc->cv_ref, fc->deopt_op, fc->deopt_cop,
                         fc->has_locals, fc->old_comppad_slot, fc->old_curpad_slot,
                         fc->old_depth_slot, fc->bdepth, fc->prologue_shifted,
                         fc->reg, fc->deopt_val_buf, fc->deopt_type_buf,
                         fc->deopt_mark_buf, fc->stk, fc->sp,
                         fc->mark_base, fc->mark_sp, fc->out_ret_ref);
}

static void
ssub_emit_restore_curpm_if_needed(ir_ctx *ctx, ir_ref thx_ref, bool has_match,
                                  ir_ref saved_curpm_slot)
{
    if (!has_match) return;
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    ir_STORE(SSUB_PL_ADDR(thx_ref, curpm), ir_LOAD_A(saved_curpm_slot));
}

static void
ssub_emit_leave_pad_if_needed(ir_ctx *ctx, ir_ref thx_ref, ir_ref cv_ref, bool has_locals,
                              ir_ref old_comppad_slot, ir_ref old_curpad_slot,
                              ir_ref old_depth_slot, const JitRegion *reg,
                              bool has_match, ir_ref saved_curpm_slot,
                              bool check_exc)
{
    if (has_match) {
        ssub_emit_restore_curpm_if_needed(ctx, thx_ref, has_match, saved_curpm_slot);
    }
    if (!has_locals) return;
    {
        ir_ref args[8];
        ir_ref cjr;
        U32 n = 0;
#ifdef MULTIPLICITY
        args[n++] = thx_ref;
#else
        (void)thx_ref;
#endif
        args[n++] = cv_ref;
        args[n++] = ir_LOAD_A(old_comppad_slot);
        args[n++] = ir_LOAD_A(old_curpad_slot);
        args[n++] = ir_LOAD_I32(old_depth_slot);
        args[n++] = ir_CONST_ADDR(reg->stateful_locals);
        args[n++] = ir_CONST_U16(reg->num_stateful_locals);
        args[n++] = ir_CONST_BOOL(check_exc ? 0 : 1);
        cjr = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_stateful_leave_pad), n, args);
        if (check_exc) {
            ir_ref if_exc = ir_IF(ir_NE(cjr, ir_CONST_I32(0)));
            ir_IF_TRUE_cold(if_exc);
            ir_RETURN(ir_NEG_I32(cjr));
            ir_IF_FALSE(if_exc);
        }
    }
}

static bool
ssub_propagate_bdepth(SsubBlock *tbb, U8 bdepth)
{
    if (tbb->bdepth_set && tbb->in_bdepth != bdepth) {
        return FALSE;
    }
    tbb->in_bdepth  = bdepth;
    tbb->bdepth_set = TRUE;
    return TRUE;
}

static bool
ssub_propagate_shifts(SsubBlock *tbb, U8 shifts)
{
    if (tbb->shifts_set && tbb->in_shifts != shifts) {
        return FALSE;
    }
    tbb->in_shifts  = shifts;
    tbb->shifts_set = TRUE;
    return TRUE;
}

static bool
ssub_propagate_marks(SsubBlock *tbb, const int *mark_base, int mark_sp)
{
    int m;
    if (mark_sp < 0 || mark_sp > 4) {
        return FALSE;
    }
    if (tbb->mark_set) {
        if ((int)tbb->in_mark_sp != mark_sp) {
            return FALSE;
        }
        for (m = 0; m < mark_sp; m++) {
            if ((int)tbb->in_mark_base[m] != mark_base[m]) {
                return FALSE;
            }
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

static JitRegion *
jit_compile_stateful_sub_ex(pTHX_ JitSubSlot *slot, CV *sample_cv,
                            bool allow_enterloop, bool *out_rejected_for_loop)
{
    SsubCtx sc;
    OP *cold_targets[SSUB_MAX_BLOCKS];
    U16 num_cold = 0;
    CV *cv;
    bool is_cloned;
    PADLIST *pl;
    SV **saved_curpad;
    U8 vis[SSUB_MAX_BLOCKS];
    U16 rpo_rev[SSUB_MAX_BLOCKS];
    U16 rpo_cnt = 0;
    JitRegion *reg = NULL;
    ir_ctx ctx_s;
    ir_ctx *ctx = &ctx_s;
    ir_ref thx_ref = IR_UNUSED;
    ir_ref out_ret_ref = IR_UNUSED;
    ir_ref cv_ref      = IR_UNUSED;
    ir_ref old_comppad_slot = IR_UNUSED;
    ir_ref old_curpad_slot  = IR_UNUSED;
    ir_ref old_depth_slot   = IR_UNUSED;
    ir_ref tmp_iv_slot      = IR_UNUSED;
    ir_ref tmp_sv_slot      = IR_UNUSED;
    ir_ref sret_slot        = IR_UNUSED;
    ir_ref deopt_val_buf    = IR_UNUSED;
    ir_ref deopt_type_buf   = IR_UNUSED;
    ir_ref deopt_mark_buf   = IR_UNUSED;
    ir_ref saved_curpm_slot = IR_UNUSED;
    ir_ref curpad_ref       = IR_UNUSED;
    bool has_locals;
    bool has_match;
    U16 i;
    U16 isa_pic_cursor = 0;
    int r_i;
    void *code_fn;
    SV *substr_scratches[SSUB_MAX_SUBSTR];
    SV *ref_scratches[SSUB_MAX_REFS];

    if (!slot || !slot->first_op) {
        return NULL;
    }
    cv = sample_cv ? sample_cv : slot->callee_cv;
    if (!cv || SvTYPE((SV *)cv) != SVt_PVCV || CvISXSUB(cv)
        || CvCLONE(cv) || CvLVALUE(cv) || CvCONST(cv)
        || !CvSTART(cv) || !CvROOT(cv)) {
        return NULL;
    }
    is_cloned = CvCLONED(cv) ? TRUE : FALSE;
    if (is_cloned != (slot->is_cloned ? TRUE : FALSE)) {
        return NULL;
    }
    if (slot->first_op->op_type == OP_ENTERLOOP) {
        return NULL;
    }
    pl = CvPADLIST(cv);
    if (!pl || PadlistMAX(pl) < 1 || !PadlistNAMES(pl) || !PadlistARRAY(pl)[1]) {
        return NULL;
    }

    memset(&sc, 0, sizeof(sc));
    memset(substr_scratches, 0, sizeof(substr_scratches));
    memset(ref_scratches, 0, sizeof(ref_scratches));
    sc.cv       = cv;
    sc.first_op = slot->first_op;
    sc.pnl      = PadlistNAMES(pl);
    sc.pad1     = PadARRAY(PadlistARRAY(pl)[1]);

    saved_curpad = PL_curpad;
    PL_curpad    = sc.pad1;

    if (!ssub_parse_prologue(aTHX_ &sc)
        || !ssub_discover_from(aTHX_ &sc, sc.body_start, NULL, 0, cold_targets, &num_cold)) {
        JitRejectInfo rej;
        const COP *c0 = (CvSTART(cv) && CvSTART(cv)->op_type == OP_NEXTSTATE)
                        ? (const COP *)CvSTART(cv) : PL_curcop;
        memset(&rej, 0, sizeof(rej));
        rej.stage  = "ssub";
        rej.reason = "ssub_discover";
        rej.bad_op = sc.first_op ? sc.first_op->op_type : OP_NULL;
        if (c0) {
            rej.file = CopFILE(c0);
            rej.line = (I32)CopLINE(c0);
        }
        jit_runtime_record_reject(aTHX_ &rej);
        PL_curpad = saved_curpad;
        return NULL;
    }
    /* Top-level entersub dispatch skips loop-containing subs: interpreted callers
     * already enter the compiled inner loop directly without CXt_SUB round-trips. */
    if (!allow_enterloop && sc.has_enterloop) {
        if (out_rejected_for_loop) {
            *out_rejected_for_loop = TRUE;
        }
        PL_curpad = saved_curpad;
        return NULL;
    }
    if (sc.slurp_hv_padix != 0 && sc.uses_raw_defav) {
        PL_curpad = saved_curpad;
        return NULL;
    }
    /* Reject subs with no native return or loop path (100% cold-deopt stubs) */
    {
        bool has_native_term = sc.has_enterloop ? TRUE : FALSE;
        U16 oi;
        for (oi = 0; !has_native_term && oi < sc.num_ops; oi++) {
            OPCODE ot = sc.ops[oi]->op_type;
            if (ot == OP_RETURN || ot == OP_LEAVESUB) {
                has_native_term = TRUE;
            }
        }
        if (!has_native_term) {
            PL_curpad = saved_curpad;
            return NULL;
        }
    }
    /* Require at least 2 ops for 0-arg subs (N-arg subs wrapping a loop may have 1 body op) */
    if ((sc.num_ops < 2 && sc.num_params == 0)
        || sc.num_ops == 0
        || !ssub_build_cfg(&sc, cold_targets, num_cold)) {
        JitRejectInfo rej;
        const COP *c0 = (CvSTART(cv) && CvSTART(cv)->op_type == OP_NEXTSTATE)
                        ? (const COP *)CvSTART(cv) : PL_curcop;
        memset(&rej, 0, sizeof(rej));
        rej.stage  = "ssub";
        rej.reason = (sc.num_ops < 2) ? "ssub_trivial" : "ssub_cfg";
        rej.bad_op = sc.first_op ? sc.first_op->op_type : OP_NULL;
        if (c0) {
            rej.file = CopFILE(c0);
            rej.line = (I32)CopLINE(c0);
        }
        jit_runtime_record_reject(aTHX_ &rej);
        PL_curpad = saved_curpad;
        return NULL;
    }

    memset(vis, 0, sizeof(vis));
    ssub_dfs_rpo(&sc, 0, vis, rpo_rev, &rpo_cnt);
    if (rpo_cnt == 0) {
        PL_curpad = saved_curpad;
        return NULL;
    }

    reg = (JitRegion *)calloc(1, sizeof(JitRegion));
    if (!reg) {
        PL_curpad = saved_curpad;
        return NULL;
    }
    reg->entry_op          = sc.first_op;
    reg->sub_cv            = is_cloned ? NULL : cv;
    reg->sub_cv_root       = CvROOT(cv);
    reg->sub_gen           = PL_sub_generation;
    reg->sub_argc          = sc.num_params;
    reg->sub_min_argc      = sc.min_params;
    {
        bool has_tail_ret = FALSE;
        U16 ci;
        for (ci = 0; ci < sc.num_calls; ci++) {
            if (sc.calls[ci].is_tail_return) {
                has_tail_ret = TRUE;
                break;
            }
        }
        reg->sub_flags = (U16)(JIT_SUB_IS_STATEFUL
                               | (is_cloned ? JIT_SUB_CLONED_OK : 0)
                               | (sc.is_exact_arity ? JIT_SUB_EXACT_ARITY : 0)
                               | (sc.has_enterloop ? JIT_SUB_HAS_LOOP : 0)
                               | (has_tail_ret ? JIT_SUB_HAS_TAIL_RET : 0)
                               | (sc.slurp_hv_padix != 0 ? JIT_SUB_SLURP_HV : 0));
    }
    reg->sub_alive         = 1;
    reg->refcnt            = 1;
    reg->ssub_no_arg_alias = (num_cold == 0 && !sc.uses_raw_defav
                              && !sc.has_enterloop && sc.slurp_hv_padix == 0) ? 1 : 0;

    has_locals = (sc.num_locals > 0 || is_cloned) ? TRUE : FALSE;
    if (sc.num_locals > 0) {
        reg->stateful_locals = (PADOFFSET *)calloc(sc.num_locals, sizeof(PADOFFSET));
        if (!reg->stateful_locals) {
            PL_curpad = saved_curpad;
            jit_region_release(aTHX_ reg, TRUE);
            return NULL;
        }
        memcpy(reg->stateful_locals, sc.locals, (size_t)sc.num_locals * sizeof(PADOFFSET));
        reg->num_stateful_locals = sc.num_locals;
    }

    if (sc.num_calls > 0) {
        reg->perl_call_sites = (JitPerlCallRuntime *)calloc(sc.num_calls,
                                                            sizeof(JitPerlCallRuntime));
        if (!reg->perl_call_sites) {
            PL_curpad = saved_curpad;
            jit_region_release(aTHX_ reg, TRUE);
            return NULL;
        }
        for (i = 0; i < sc.num_calls; i++) {
            JitPerlCallRuntime *rt = &reg->perl_call_sites[i];
            rt->dispatch_sv = sc.calls[i].dispatch_sv;
            rt->call_cop    = sc.calls[i].call_cop;
            rt->want_val    = sc.calls[i].want_val;
            rt->is_method   = sc.calls[i].is_method ? 1 : 0;
            rt->argc        = 0;
            if (!sc.calls[i].is_method && sc.calls[i].callee_first_op && sc.calls[i].callee_cv) {
                rt->sub_slot  = jit_sub_slot_get_or_create(aTHX_ sc.calls[i].callee_first_op,
                                                           sc.calls[i].callee_cv);
                rt->direct_cv = sc.calls[i].callee_cv;
            }
        }
        reg->num_perl_call_sites = sc.num_calls;
    }

    if (sc.num_cclasses > 0) {
        reg->cclass_specs = (JitCclassSpec *)calloc(sc.num_cclasses, sizeof(JitCclassSpec));
        if (!reg->cclass_specs) {
            PL_curpad = saved_curpad;
            jit_region_release(aTHX_ reg, TRUE);
            return NULL;
        }
        for (i = 0; i < sc.num_cclasses; i++) {
            reg->cclass_specs[i] = sc.cclasses[i].spec;
            if (reg->cclass_specs[i].expected_rx) {
                ReREFCNT_inc(reg->cclass_specs[i].expected_rx);
            }
        }
        reg->num_cclass_specs = sc.num_cclasses;
    }

    if (sc.num_enterloops > 0) {
        reg->stateful_loop_sites = (JitStatefulLoopSite *)calloc(sc.num_enterloops,
                                                                 sizeof(JitStatefulLoopSite));
        if (!reg->stateful_loop_sites) {
            PL_curpad = saved_curpad;
            jit_region_release(aTHX_ reg, TRUE);
            return NULL;
        }
        for (i = 0; i < sc.num_enterloops; i++) {
            reg->stateful_loop_sites[i].cv               = is_cloned ? NULL : cv;
            reg->stateful_loop_sites[i].enterloop_op     = sc.enterloop_ops[i];
            reg->stateful_loop_sites[i].locals           = reg->stateful_locals;
            reg->stateful_loop_sites[i].num_locals       = reg->num_stateful_locals;
            reg->stateful_loop_sites[i].prologue_shifted = sc.prologue_shifted;
        }
        reg->num_stateful_loop_sites = sc.num_enterloops;
    }

    /* M22: allocate 2-entry inline caches for OP_ISA sites */
    {
        U16 n_isa = 0;
        for (i = 0; i < sc.num_ops; i++) {
            if (sc.ops[i]->op_type == OP_ISA) {
                n_isa++;
            }
        }
        if (n_isa > 0) {
            reg->isa_pics = (JitIsaPic *)calloc(n_isa, sizeof(JitIsaPic));
            if (!reg->isa_pics) {
                PL_curpad = saved_curpad;
                jit_region_release(aTHX_ reg, TRUE);
                return NULL;
            }
            reg->num_isa_pics = n_isa;
        }
    }

    /* Pin outer SVs (non-cloned only), dispatch SVs, and per-site substr/ref scratch SVs */
    {
        U32 n_outer_pin = is_cloned ? 0 : (U32)sc.num_outer_svs;
        U32 n_pin = n_outer_pin + (U32)sc.num_calls
                  + (U32)sc.num_substrs + (U32)sc.num_refs;
        if (n_pin > 0) {
            U16 pi = 0;
            reg->pinned_svs = (SV **)calloc(n_pin, sizeof(SV *));
            if (!reg->pinned_svs) {
                PL_curpad = saved_curpad;
                jit_region_release(aTHX_ reg, TRUE);
                return NULL;
            }
            if (!is_cloned) {
                for (i = 0; i < sc.num_outer_svs; i++) {
                    SvREFCNT_inc_simple_void_NN(sc.outer_svs[i]);
                    reg->pinned_svs[pi++] = sc.outer_svs[i];
                }
            }
            for (i = 0; i < sc.num_calls; i++) {
                if (sc.calls[i].dispatch_sv) {
                    SvREFCNT_inc_simple_void_NN(sc.calls[i].dispatch_sv);
                    reg->pinned_svs[pi++] = sc.calls[i].dispatch_sv;
                }
            }
            for (i = 0; i < sc.num_substrs; i++) {
                SV *ssv = newSV(0);
                substr_scratches[i]   = ssv;
                reg->pinned_svs[pi++] = ssv;
            }
            for (i = 0; i < sc.num_refs; i++) {
                SV *rsv = newSV(0);
                ref_scratches[i]      = rsv;
                reg->pinned_svs[pi++] = rsv;
            }
            reg->num_pinned_svs = pi;
        }
    }

    ir_init(ctx, SSUB_IR_FLAGS, 128, 512);
    ctx->mflags   = jit_codegen_cpu_mflags();
    ctx->ret_type = IR_I32;
    ir_START();
#ifdef MULTIPLICITY
    thx_ref     = ir_PARAM(IR_ADDR, "my_perl", 1);
    out_ret_ref = ir_PARAM(IR_ADDR, "out_ret", 2);
#else
    out_ret_ref = ir_PARAM(IR_ADDR, "out_ret", 1);
#endif

    tmp_iv_slot    = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(IV)));
    tmp_sv_slot    = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(SV *)));
    if (sc.num_calls > 0) {
        sret_slot  = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(JitSlotScratch)));
    }
    deopt_val_buf  = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(JitStatefulDeoptBuf)));
    deopt_type_buf = ir_ALLOCA(ir_CONST_I32((int32_t)SSUB_MAX_STACK));
    deopt_mark_buf = ir_ALLOCA(ir_CONST_I32(4));
    has_match      = (sc.num_cclasses > 0) ? TRUE : FALSE;
    if (has_match) {
        saved_curpm_slot = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(PMOP *)));
    }
    if (has_locals) {
        old_comppad_slot = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(PAD *)));
        old_curpad_slot  = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(SV **)));
        old_depth_slot   = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(I32)));
    }

    /* Fast entry guards: !PL_perldb && !disabled_threads && !PL_sig_pending
     * && !PL_tainting && RC stack invariants */
    {
        ir_ref perldb = ir_LOAD_U32(SSUB_PL_ADDR(thx_ref, perldb));
        ir_ref dis    = ir_LOAD_U32(ir_CONST_ADDR(jit_runtime_disabled_threads_addr()));
        ir_ref sig    = ir_LOAD_I32(SSUB_PL_ADDR(thx_ref, sig_pending));
        ir_ref bad    = ir_OR_B(ir_NE(perldb, ir_CONST_U32(0)),
                                ir_OR_B(ir_NE(dis, ir_CONST_U32(0)),
                                        ir_NE(sig, ir_CONST_I32(0))));
#ifndef NO_TAINT_SUPPORT
        ir_ref taint  = ir_LOAD_U8(SSUB_PL_ADDR(thx_ref, tainting));
        bad = ir_OR_B(bad, ir_NE(taint, ir_CONST_U8(0)));
#endif
#ifdef PERL_RC_STACK
        {
            ir_ref curstack   = ir_LOAD_A(SSUB_PL_ADDR(thx_ref, curstack));
            ir_ref cs_flags   = ir_LOAD_U32(ir_ADD_OFFSET(curstack, (intptr_t)JIT_OFF_SV_FLAGS));
            ir_ref cs_info    = ir_LOAD_A(SSUB_PL_ADDR(thx_ref, curstackinfo));
            ir_ref nonrc_base = ir_LOAD_I32(ir_ADD_OFFSET(cs_info, (intptr_t)JIT_OFF_SI_NONRC_BASE));
            bad = ir_OR_B(bad,
                          ir_OR_B(ir_EQ(ir_AND_U32(cs_flags, ir_CONST_U32(SVpav_REAL)),
                                        ir_CONST_U32(0)),
                                  ir_NE(nonrc_base, ir_CONST_I32(0))));
        }
#endif
        {
            ir_ref if_bad = ir_IF(bad);
            ir_IF_TRUE_cold(if_bad);
            ir_RETURN(ir_CONST_I32(0));
            ir_IF_FALSE(if_bad);
        }
    }

    if (has_match) {
        ir_STORE(saved_curpm_slot, ir_LOAD_A(SSUB_PL_ADDR(thx_ref, curpm)));
    }

    if (is_cloned) {
        ir_ref if_ncv;
        cv_ref = ir_LOAD_A(ir_ADD_OFFSET(out_ret_ref,
                           (intptr_t)offsetof(JitStatefulRet, callee_cv)));
        if_ncv = ir_IF(ir_EQ(cv_ref, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_ncv);
        ir_RETURN(ir_CONST_I32(0));
        ir_IF_FALSE(if_ncv);
    }
    else {
        cv_ref = ir_CONST_ADDR(cv);
    }

    if (has_locals) {
        ir_ref cv_any  = ir_LOAD_A(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_ANY));
        ir_ref old_d   = ir_LOAD_I32(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_DEPTH));
        ir_ref new_d   = ir_ADD_I32(old_d, ir_CONST_I32(1));
        ir_ref pl_ref  = ir_LOAD_A(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_PADLIST));
        ir_ref if_npl  = ir_IF(ir_EQ(pl_ref, ir_CONST_ADDR(NULL)));
        ir_ref pl_max, if_pmax, pl_arr, if_narr, pad_ref, if_npad;
        ir_IF_TRUE_cold(if_npl);
        ir_RETURN(ir_CONST_I32(0));
        ir_IF_FALSE(if_npl);

        pl_max  = ir_LOAD_I64(ir_ADD_OFFSET(pl_ref, (intptr_t)JIT_OFF_PADLIST_MAX));
        if_pmax = ir_IF(ir_OR_B(ir_LT(old_d, ir_CONST_I32(0)),
                                ir_GT(ir_SEXT_I64(new_d), pl_max)));
        ir_IF_TRUE_cold(if_pmax);
        ir_RETURN(ir_CONST_I32(0));
        ir_IF_FALSE(if_pmax);

        /* If recursively re-entering cv while an outer real CXt_SUB for cv
         * is active, bail to Perl so CxHASARGS/CvDEPTH always match on unwind. */
        {
            ir_ref if_rec = ir_IF(ir_GT(old_d, ir_CONST_I32(0)));
            ir_ref rec_e0, rec_e1;
            ir_IF_TRUE_cold(if_rec);
            {
                ir_ref has_cx, if_hcx;
#ifdef MULTIPLICITY
                has_cx = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_cv_has_active_sub_cx),
                                   thx_ref, cv_ref);
#else
                has_cx = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_cv_has_active_sub_cx),
                                   cv_ref);
#endif
                if_hcx = ir_IF(ir_NE(has_cx, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_hcx);
                ir_RETURN(ir_CONST_I32(0));
                ir_IF_FALSE(if_hcx);
                rec_e0 = ir_END();
            }
            ir_IF_FALSE(if_rec);
            rec_e1 = ir_END();
            ir_MERGE_2(rec_e0, rec_e1);
        }

        pl_arr  = ir_LOAD_A(ir_ADD_OFFSET(pl_ref, (intptr_t)JIT_OFF_PADLIST_ARR));
        if_narr = ir_IF(ir_EQ(pl_arr, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_narr);
        ir_RETURN(ir_CONST_I32(0));
        ir_IF_FALSE(if_narr);

        pad_ref = ir_LOAD_A(ir_ADD_A(pl_arr, ir_SHL_I64(ir_SEXT_I64(new_d), ir_CONST_I64(3))));
        if_npad = ir_IF(ir_EQ(pad_ref, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_npad);
        ir_RETURN(ir_CONST_I32(0));
        ir_IF_FALSE(if_npad);

        ir_STORE(old_comppad_slot, ir_LOAD_A(SSUB_PL_ADDR(thx_ref, comppad)));
        ir_STORE(old_curpad_slot,  ir_LOAD_A(SSUB_PL_ADDR(thx_ref, curpad)));
        ir_STORE(old_depth_slot,   old_d);
        ir_STORE(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_DEPTH), new_d);
        ir_STORE(SSUB_PL_ADDR(thx_ref, comppad), pad_ref);
        curpad_ref = ir_LOAD_A(ir_ADD_OFFSET(pad_ref, (intptr_t)JIT_OFF_AV_ARRAY));
        ir_STORE(SSUB_PL_ADDR(thx_ref, curpad), curpad_ref);
    }

    /* Bind 1..4 prologue parameters from out_ret_ref->args[] into callee pad */
    if (sc.num_params > 0) {
        ir_ref argc_u8 = ir_LOAD_U8(ir_ADD_OFFSET(out_ret_ref,
                            (intptr_t)offsetof(JitStatefulRet, argc)));
        U8 pi;
        if (sc.is_exact_arity) {
            ir_ref bad_cond = (sc.min_params == sc.num_params)
                ? ir_NE(argc_u8, ir_CONST_U8(sc.num_params))
                : ir_OR(IR_BOOL,
                        ir_ULT(argc_u8, ir_CONST_U8(sc.min_params)),
                        ir_UGT(argc_u8, ir_CONST_U8(sc.num_params)));
            ir_ref if_bad_a = ir_IF(bad_cond);
            ir_IF_TRUE_cold(if_bad_a);
            ssub_emit_leave_pad_if_needed(ctx, thx_ref, cv_ref, has_locals,
                                          old_comppad_slot, old_curpad_slot,
                                          old_depth_slot, reg,
                                          has_match, saved_curpm_slot, FALSE);
            ir_RETURN(ir_CONST_I32(0));
            ir_IF_FALSE(if_bad_a);
        }
        for (pi = 0; pi < sc.num_params; pi++) {
            ir_ref dst_sv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                (intptr_t)(sc.param_padix[pi] * sizeof(SV *))));
            ir_ref if_has = ir_IF(ir_ULT(ir_CONST_U8(pi), argc_u8));
            ir_ref ends[4], oks[4];
            ir_ref ok_p, if_pf;
            ir_IF_TRUE(if_has);
            {
                ir_ref at = ir_LOAD_U8(ir_ADD_OFFSET(out_ret_ref,
                                (intptr_t)(offsetof(JitStatefulRet, arg_types) + pi)));
                ir_ref if_sv = ir_IF(ir_EQ(at, ir_CONST_U8(4))); /* JT_SV */
                ir_IF_TRUE(if_sv);
                {
                    ir_ref raw = ir_LOAD_A(ir_ADD_OFFSET(out_ret_ref,
                                     (intptr_t)(offsetof(JitStatefulRet, args)
                                                + pi * sizeof(JitValue))));
                    ir_ref ssv = ir_COND(IR_ADDR, ir_NE(raw, ir_CONST_ADDR(NULL)),
                                         raw, SSUB_PL_ADDR(thx_ref, sv_undef));
                    oks[0]  = ssub_emit_store_sv_fast(ctx, thx_ref, dst_sv, ssv);
                    ends[0] = ir_END();
                }
                ir_IF_FALSE(if_sv);
                {
                    ir_ref if_iv = ir_IF(ir_EQ(at, ir_CONST_U8(1))); /* JT_I64 */
                    ir_IF_TRUE(if_iv);
                    {
                        ir_ref iv = ir_LOAD_I64(ir_ADD_OFFSET(out_ret_ref,
                                        (intptr_t)(offsetof(JitStatefulRet, args)
                                                   + pi * sizeof(JitValue))));
                        oks[1]  = ssub_emit_store_iv_fast(ctx, thx_ref, dst_sv, iv);
                        ends[1] = ir_END();
                    }
                    ir_IF_FALSE_cold(if_iv);
                    {
#ifdef MULTIPLICITY
                        oks[2] = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_store_ret_arg_safe),
                                           thx_ref, dst_sv, out_ret_ref, ir_CONST_U8(pi));
#else
                        oks[2] = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_store_ret_arg_safe),
                                           dst_sv, out_ret_ref, ir_CONST_U8(pi));
#endif
                        ends[2] = ir_END();
                    }
                }
            }
            ir_IF_FALSE_cold(if_has);
            {
                if (sc.is_exact_arity && pi >= sc.min_params) {
                    /* Preserve SVs_PADSTALE on omitted optional signature params */
#ifdef MULTIPLICITY
                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_clear_padlocal),
                              thx_ref, dst_sv);
#else
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_sv_clear_padlocal),
                              dst_sv);
#endif
                    oks[3] = ir_CONST_BOOL(1);
                }
                else {
#ifdef MULTIPLICITY
                    oks[3] = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_set_undef_safe),
                                       thx_ref, dst_sv);
#else
                    oks[3] = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_sv_set_undef_safe),
                                       dst_sv);
#endif
                }
                ends[3] = ir_END();
            }
            ir_MERGE_N(4, ends);
            ok_p  = ir_PHI_N(IR_BOOL, 4, oks);
            if_pf = ir_IF(ir_EQ(ok_p, ir_CONST_BOOL(0)));
            ir_IF_TRUE_cold(if_pf);
            ssub_emit_leave_pad_if_needed(ctx, thx_ref, cv_ref, has_locals,
                                          old_comppad_slot, old_curpad_slot,
                                          old_depth_slot, reg,
                                          has_match, saved_curpm_slot, FALSE);
            ir_RETURN(ir_CONST_I32(0));
            ir_IF_FALSE(if_pf);
        }
    }

    if (sc.slurp_hv_padix != 0) {
        ir_ref hv_sv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                            (intptr_t)(sc.slurp_hv_padix * sizeof(SV *))));
        ir_ref ok_sl, if_slf;
#ifdef MULTIPLICITY
        ok_sl = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_ssub_slurp_hv),
                          thx_ref, hv_sv, out_ret_ref, ir_CONST_U8(sc.num_params));
#else
        ok_sl = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_ssub_slurp_hv),
                          hv_sv, out_ret_ref, ir_CONST_U8(sc.num_params));
#endif
        if_slf = ir_IF(ir_EQ(ok_sl, ir_CONST_BOOL(0)));
        ir_IF_TRUE_cold(if_slf);
        ssub_emit_leave_pad_if_needed(ctx, thx_ref, cv_ref, has_locals,
                                      old_comppad_slot, old_curpad_slot,
                                      old_depth_slot, reg,
                                      has_match, saved_curpm_slot, FALSE);
        ir_RETURN(ir_CONST_I32(0));
        ir_IF_FALSE(if_slf);
    }

    /* Seed initial COP from CvSTART(cv) if it is OP_NEXTSTATE */
    if (CvSTART(cv) && CvSTART(cv)->op_type == OP_NEXTSTATE) {
        sc.blocks[0].in_cop = (COP *)CvSTART(cv);
    }
    sc.blocks[0].bdepth_set = TRUE;
    sc.blocks[0].in_shifts  = sc.prologue_shifted;
    sc.blocks[0].shifts_set = TRUE;
    sc.blocks[0].mark_set   = TRUE;

    /* Lower blocks in topological RPO order */
    for (r_i = (int)rpo_cnt - 1; r_i >= 0; r_i--) {
        U16 b = rpo_rev[r_i];
        SsubBlock *bb = &sc.blocks[b];
        SsubVal stk[SSUB_MAX_STACK];
        int sp = 0;
        int mark_base[4];
        OP *mark_op[4];
        bool mark_dirty[4];
        int mark_sp = (int)bb->in_mark_sp;
        int mi_init;
        COP *cur_cop  = bb->in_cop;
        U8 bdepth     = bb->in_bdepth;
        U8 cur_shifts = bb->shifts_set ? bb->in_shifts : sc.prologue_shifted;
        OP *op        = bb->leader_op;
        bool terminated = FALSE;

        memset(stk, 0, sizeof(stk));
        memset(mark_base, 0, sizeof(mark_base));
        memset(mark_op, 0, sizeof(mark_op));
        memset(mark_dirty, 0, sizeof(mark_dirty));
        for (mi_init = 0; mi_init < mark_sp && mi_init < 4; mi_init++) {
            mark_base[mi_init]  = (int)bb->in_mark_base[mi_init];
            mark_dirty[mi_init] = TRUE;
        }

        if (b != 0) {
            ir_ref pred_ends[SSUB_MAX_PREDS];
            ir_ref pred_vals[SSUB_MAX_PREDS];
            U8     pred_types[SSUB_MAX_PREDS];
            U16 np = 0;
            U16 p;
            U8 merge_t = JT_VOID;
            for (p = 0; p < bb->num_preds; p++) {
                U16 pid = bb->preds[p];
                const SsubBlock *pb = &sc.blocks[pid];
                if (pb->num_succs == 1 && pb->succ[0] == b && pb->out_end != IR_UNUSED) {
                    pred_ends[np]  = pb->out_end;
                    pred_vals[np]  = pb->out_val;
                    pred_types[np] = (pb->out_val != IR_UNUSED) ? pb->out_val_type : JT_VOID;
                    if (pb->out_val != IR_UNUSED) merge_t = pb->out_val_type;
                    np++;
                }
                else {
                    if (pb->num_succs >= 1 && pb->succ[0] == b && pb->out_branch_end[0] != IR_UNUSED) {
                        pred_ends[np]  = pb->out_branch_end[0];
                        pred_vals[np]  = pb->out_branch_val[0];
                        pred_types[np] = (pb->out_branch_val[0] != IR_UNUSED) ? pb->out_branch_val_type[0] : JT_VOID;
                        if (pb->out_branch_val[0] != IR_UNUSED) merge_t = pb->out_branch_val_type[0];
                        np++;
                    }
                    if (pb->num_succs >= 2 && pb->succ[1] == b && pb->out_branch_end[1] != IR_UNUSED) {
                        pred_ends[np]  = pb->out_branch_end[1];
                        pred_vals[np]  = pb->out_branch_val[1];
                        pred_types[np] = (pb->out_branch_val[1] != IR_UNUSED) ? pb->out_branch_val_type[1] : JT_VOID;
                        if (pb->out_branch_val[1] != IR_UNUSED) merge_t = pb->out_branch_val_type[1];
                        np++;
                    }
                }
            }
            if (np == 0) {
                continue;
            }
            ir_MERGE_N(np, pred_ends);
            if (bb->has_in_val) {
                bool all_ok = (merge_t == JT_BOOL || merge_t == JT_SV) ? TRUE : FALSE;
                U16 k;
                for (k = 0; all_ok && k < np; k++) {
                    if (pred_vals[k] == IR_UNUSED || pred_types[k] != merge_t) {
                        all_ok = FALSE;
                    }
                }
                if (!all_ok) {
                    goto compile_fail;
                }
                stk[0].ref        = (np == 1) ? pred_vals[0]
                                    : ir_PHI_N((merge_t == JT_BOOL) ? IR_BOOL : IR_ADDR, np, pred_vals);
                stk[0].type       = merge_t;
                stk[0].is_lval    = bb->in_val_is_lval;
                stk[0].is_outer   = FALSE;
                stk[0].is_scratch = FALSE;
                stk[0].is_const   = FALSE;
                stk[0].padix      = 0;
                stk[0].outer_sv   = NULL;
                sp = 1;
            }
        }

        if (bb->is_cold) {
            if (bb->has_in_val) {
                goto compile_fail;
            }
            ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, bb->leader_op, cur_cop,
                                 has_locals, old_comppad_slot, old_curpad_slot,
                                 old_depth_slot, bdepth, cur_shifts, reg,
                                 deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                 stk, 0, NULL, 0, out_ret_ref);
            continue;
        }

        while (op && !terminated) {
            OPCODE t;
            if (op != bb->leader_op) {
                I32 tb = ssub_find_block(&sc, op);
                if (tb >= 0) {
                    SsubBlock *tbb = &sc.blocks[tb];
                    if (sp > 1 || (tbb->is_cold && mark_sp != 0)) {
                        goto compile_fail;
                    }
                    if (!ssub_propagate_bdepth(tbb, bdepth)
                        || !ssub_propagate_shifts(tbb, cur_shifts)
                        || !ssub_propagate_marks(tbb, mark_base, mark_sp)) {
                        goto compile_fail;
                    }
                    tbb->in_cop = cur_cop;
                    if (sp == 1 && (stk[0].type == JT_BOOL || stk[0].type == JT_SV
                                    || stk[0].type == JT_I64 || stk[0].type == JT_F64)
                        && ssub_op_consumes_in_val(tbb->leader_op)) {
                        if (stk[0].type == JT_I64) {
#ifdef MULTIPLICITY
                            bb->out_val = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_iv),
                                                    thx_ref, stk[0].ref);
#else
                            bb->out_val = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_iv),
                                                    stk[0].ref);
#endif
                            bb->out_val_type = JT_SV;
                            tbb->in_val_type = JT_SV;
                        }
                        else if (stk[0].type == JT_F64) {
#ifdef MULTIPLICITY
                            bb->out_val = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_nv),
                                                    thx_ref, stk[0].ref);
#else
                            bb->out_val = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_nv),
                                                    stk[0].ref);
#endif
                            bb->out_val_type = JT_SV;
                            tbb->in_val_type = JT_SV;
                        }
                        else {
                            bb->out_val      = stk[0].ref;
                            bb->out_val_type = stk[0].type;
                            tbb->in_val_type = stk[0].type;
                        }
                        tbb->has_in_val  = TRUE;
                    }
                    bb->out_end = ir_END();
                    terminated = TRUE;
                    break;
                }
            }
            t = op->op_type;

            switch (t) {
            case OP_NEXTSTATE:
                cur_cop = (COP *)op;
                sp = 0;
                mark_sp = 0;
                op = op->op_next;
                break;
            case OP_NULL:
            case OP_LINESEQ:
                op = op->op_next;
                break;
            case OP_UNSTACK:
                sp = 0;
                mark_sp = 0;
                op = op->op_next;
                break;
            case OP_ENTER:
                bdepth++;
                op = op->op_next;
                break;
            case OP_LEAVE:
                if (bdepth > 0) bdepth--;
                op = op->op_next;
                break;

            case OP_PUSHMARK: {
                if (mark_sp >= 4) goto compile_fail;
                mark_base[mark_sp]  = sp;
                mark_op[mark_sp]    = op;
                mark_dirty[mark_sp] = FALSE;
                mark_sp++;
                op = op->op_next;
                break;
            }
            case OP_GV:
            case OP_METHOD_NAMED:
                op = op->op_next;
                break;

            case OP_ENTERSUB: {
                I32 cidx = ssub_find_call_by_entersub(&sc, op);
                JitPerlCallRuntime *rt;
                ir_ref jr, if_exc;
                int si_chk, call_base, call_argc;
                bool is_meth;
                if (cidx < 0 || mark_sp <= 0) goto compile_fail;
                call_base = mark_base[--mark_sp];
                call_argc = sp - call_base;
                is_meth   = sc.calls[cidx].is_method;
                if (call_argc < 0 || call_argc > JIT_STATEFUL_MAX_ARGS
                    || (is_meth && call_argc < 1)) {
                    goto compile_fail;
                }
                for (si_chk = 0; si_chk < call_base; si_chk++) {
                    if (stk[si_chk].is_scratch) goto compile_fail;
                }
                for (si_chk = call_base; si_chk < sp; si_chk++) {
                    if (stk[si_chk].type != JT_SV && stk[si_chk].type != JT_I64
                        && stk[si_chk].type != JT_BOOL) {
                        goto compile_fail;
                    }
                }
                if (is_meth && stk[call_base].type != JT_SV) {
                    goto compile_fail;
                }
                if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                rt = &reg->perl_call_sites[cidx];
                rt->argc = (U8)call_argc;
                if (sc.calls[cidx].is_tail_return) {
                    OP *enxt = op->op_next;
                    ir_ref rc;
                    if (!enxt
                        || !((enxt->op_type == OP_RETURN && mark_sp > 0
                              && call_base == mark_base[mark_sp - 1])
                             || (enxt->op_type == OP_LEAVESUB && call_base == 0))) {
                        goto compile_fail;
                    }
                    if (call_argc == 0 && !is_meth) {
                        rc = jit_emit_slot_0arg_fast(ctx, thx_ref, rt, out_ret_ref,
                                                     sret_slot, TRUE, FALSE);
                    }
                    else {
                        int ai;
                        ir_STORE(ir_ADD_OFFSET(out_ret_ref, (intptr_t)offsetof(JitStatefulRet, argc)),
                                 ir_CONST_U8((U8)call_argc));
                        for (ai = 0; ai < call_argc; ai++) {
                            SsubVal av = stk[call_base + ai];
                            ir_ref vref = (av.type == JT_BOOL) ? ir_ZEXT_I64(av.ref) : av.ref;
                            ir_STORE(ir_ADD_OFFSET(out_ret_ref,
                                     (intptr_t)(offsetof(JitStatefulRet, arg_types) + ai)),
                                     ir_CONST_U8(av.type));
                            ir_STORE(ir_ADD_OFFSET(out_ret_ref,
                                     (intptr_t)(offsetof(JitStatefulRet, args)
                                                + ai * sizeof(JitValue))),
                                     vref);
                        }
                        {
                            ir_ref ca[3];
                            U32 na = 0;
#ifdef MULTIPLICITY
                            ca[na++] = thx_ref;
#endif
                            ca[na++] = ir_CONST_ADDR(rt);
                            ca[na++] = out_ret_ref;
                            rc = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_call_slot_narg_tail), na, ca);
                        }
                    }
                    if (has_match) {
                        ssub_emit_restore_curpm_if_needed(ctx, thx_ref, has_match, saved_curpm_slot);
                    }
                    if (has_locals) {
                        ir_ref la[8];
                        ir_ref cjr, if_cjr;
                        U32 ln = 0;
#ifdef MULTIPLICITY
                        la[ln++] = thx_ref;
#endif
                        la[ln++] = cv_ref;
                        la[ln++] = ir_LOAD_A(old_comppad_slot);
                        la[ln++] = ir_LOAD_A(old_curpad_slot);
                        la[ln++] = ir_LOAD_I32(old_depth_slot);
                        la[ln++] = ir_CONST_ADDR(reg->stateful_locals);
                        la[ln++] = ir_CONST_U16(reg->num_stateful_locals);
                        la[ln++] = ir_LT(rc, ir_CONST_I32(0));
                        cjr = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_stateful_leave_pad), ln, la);
                        if_cjr = ir_IF(ir_AND_B(ir_GT(rc, ir_CONST_I32(0)),
                                                ir_NE(cjr, ir_CONST_I32(0))));
                        ir_IF_TRUE_cold(if_cjr);
                        ir_RETURN(ir_NEG_I32(cjr));
                        ir_IF_FALSE(if_cjr);
                    }
                    ir_RETURN(rc);
                    terminated = TRUE;
                    break;
                }
                if (rt->want_val == 1) {
                    ir_STORE(tmp_sv_slot, ir_CONST_ADDR(NULL));
                }
                if (call_argc == 0 && !is_meth) {
                    jr = jit_emit_slot_0arg_fast(ctx, thx_ref, rt,
                                                 (rt->want_val == 1) ? tmp_sv_slot : IR_UNUSED,
                                                 sret_slot, FALSE, FALSE);
                }
                else {
                    int ai;
                    ir_ref ca[4];
                    U32 na = 0;
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, argc)),
                             ir_CONST_U8((U8)call_argc));
                    for (ai = 0; ai < call_argc; ai++) {
                        SsubVal av = stk[call_base + ai];
                        ir_ref vref = (av.type == JT_BOOL) ? ir_ZEXT_I64(av.ref) : av.ref;
                        ir_STORE(ir_ADD_OFFSET(sret_slot,
                                 (intptr_t)(offsetof(JitStatefulRet, arg_types) + ai)),
                                 ir_CONST_U8(av.type));
                        ir_STORE(ir_ADD_OFFSET(sret_slot,
                                 (intptr_t)(offsetof(JitStatefulRet, args)
                                            + ai * sizeof(JitValue))),
                                 vref);
                    }
#ifdef MULTIPLICITY
                    ca[na++] = thx_ref;
#endif
                    ca[na++] = ir_CONST_ADDR(rt);
                    ca[na++] = sret_slot;
                    ca[na++] = (rt->want_val == 1) ? tmp_sv_slot : ir_CONST_ADDR(NULL);
                    jr = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_call_slot_narg), na, ca);
                }
                if_exc = ir_IF(ir_NE(jr, ir_CONST_I32(0)));
                ir_IF_TRUE_cold(if_exc);
                ssub_emit_leave_pad_if_needed(ctx, thx_ref, cv_ref, has_locals,
                                              old_comppad_slot, old_curpad_slot,
                                              old_depth_slot, reg,
                                              has_match, saved_curpm_slot, FALSE);
                ir_RETURN(ir_NEG_I32(jr));
                ir_IF_FALSE(if_exc);
                sp = call_base;
                if (rt->want_val == 1) {
                    if (sp >= SSUB_MAX_STACK) goto compile_fail;
                    stk[sp].ref        = ir_LOAD_A(tmp_sv_slot);
                    stk[sp].type       = JT_SV;
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_outer   = FALSE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = 0;
                    stk[sp].outer_sv   = NULL;
                    sp++;
                }
                op = op->op_next;
                break;
            }

            case OP_CONST: {
                SV *csv = cSVOPx_sv(op);
                if (!csv || sp >= SSUB_MAX_STACK) goto compile_fail;
                if (!SvIsBOOL(csv)
                    && (SvFLAGS(csv) & JIT_SV_READ_BOUND_IV_MASK) == JIT_SV_READ_BOUND_IV_EXPECT
                    && !(SvFLAGS(csv) & (SVf_NOK | SVf_POK))
                    && !(op->op_private & OPpCONST_BARE)) {
                    stk[sp].ref  = ir_CONST_I64((int64_t)SvIVX(csv));
                    stk[sp].type = JT_I64;
                }
                else if (!SvIsBOOL(csv)
                         && (SvFLAGS(csv) & JIT_SV_READ_NV_MASK) == JIT_SV_READ_NV_EXPECT
                         && !(SvFLAGS(csv) & SVf_POK)
                         && !(op->op_private & OPpCONST_BARE)) {
                    stk[sp].ref  = ir_CONST_DOUBLE((double)SvNVX(csv));
                    stk[sp].type = JT_F64;
                }
                else {
                    stk[sp].ref  = ir_CONST_ADDR(csv);
                    stk[sp].type = JT_SV;
                }
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = TRUE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = csv;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_PADSV: {
                SV *osv = NULL;
                if (op->op_private & OPpLVAL_INTRO) {
                    /* `my $k;` in void context: clear local slot (deopt if slow/throwing) */
                    ir_ref lsv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                           (intptr_t)(op->op_targ * sizeof(SV *))));
                    ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_clear_padlocal_nothrow), thx_ref, lsv);
#else
                    ok = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_sv_clear_padlocal_nothrow), lsv);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_fail);
                    op = op->op_next;
                    break;
                }
                if (sp >= SSUB_MAX_STACK) goto compile_fail;
                stk[sp].ref        = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref, op->op_targ, '$');
                stk[sp].type       = JT_SV;
                stk[sp].is_lval    = (op->op_flags & OPf_MOD) ? TRUE : FALSE;
                stk[sp].is_outer   = ssub_is_outer_padix(&sc, op->op_targ, &osv) ? TRUE : FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = op->op_targ;
                stk[sp].outer_sv   = stk[sp].is_outer ? osv : NULL;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_PADSV_STORE: {
                ir_ref dst_sv, ok, if_fail;
                SsubVal rhs;
                if (sp < 1) goto compile_fail;
                rhs = stk[sp - 1];
                dst_sv = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref, op->op_targ, '$');
                if (rhs.type == JT_I64) {
                    ok = ssub_emit_store_iv_fast(ctx, thx_ref, dst_sv, rhs.ref);
                }
                else if (rhs.type == JT_F64) {
                    ok = ssub_emit_store_nv_fast(ctx, thx_ref, dst_sv, rhs.ref);
                }
                else if (rhs.type == JT_SV) {
                    ok = ssub_emit_store_sv_fast(ctx, thx_ref, dst_sv, rhs.ref);
                }
                else if (rhs.type == JT_BOOL) {
                    ir_ref bsv = ir_COND(IR_ADDR, rhs.ref,
                                         SSUB_PL_ADDR(thx_ref, sv_yes),
                                         SSUB_PL_ADDR(thx_ref, sv_no));
                    ok = ssub_emit_store_sv_fast(ctx, thx_ref, dst_sv, bsv);
                }
                else {
                    goto compile_fail;
                }
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_fail);
                if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                sp--;
                if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                    stk[sp].ref        = dst_sv;
                    stk[sp].type       = JT_SV;
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_outer   = FALSE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = 0;
                    stk[sp].outer_sv   = NULL;
                    sp++;
                }
                op = op->op_next;
                break;
            }

            case OP_PADRANGE: {
                U8 cnt = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
                U8 k, j;
                if (op->op_private & OPpLVAL_INTRO) {
                    for (k = 0; k < cnt; k++) {
                        ir_ref lsv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                               (intptr_t)((op->op_targ + k) * sizeof(SV *))));
                        ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                        ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_clear_padlocal_nothrow), thx_ref, lsv);
#else
                        ok = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_sv_clear_padlocal_nothrow), lsv);
#endif
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_fail);
                    }
                    op = op->op_next;
                    break;
                }
                /* Call argument-list fusion: pushmark + consecutive padsvs */
                if (!op->op_next || op->op_next->op_type != OP_AASSIGN) {
                    if (mark_sp >= 4 || sp + (int)cnt > SSUB_MAX_STACK) {
                        goto compile_fail;
                    }
                    mark_base[mark_sp]  = sp;
                    mark_op[mark_sp]    = op;
                    mark_dirty[mark_sp] = FALSE;
                    mark_sp++;
                    for (k = 0; k < cnt; k++) {
                        SV *osv = NULL;
                        PADOFFSET pix = op->op_targ + k;
                        stk[sp].ref        = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref, pix, '$');
                        stk[sp].is_outer   = ssub_is_outer_padix(&sc, pix, &osv) ? TRUE : FALSE;
                        stk[sp].outer_sv   = stk[sp].is_outer ? osv : NULL;
                        stk[sp].type       = JT_SV;
                        stk[sp].is_lval    = FALSE;
                        stk[sp].is_scratch = FALSE;
                        stk[sp].is_const   = FALSE;
                        stk[sp].padix      = pix;
                        sp++;
                    }
                    op = op->op_next;
                    break;
                }
                /* Non-intro padrange followed by OP_AASSIGN: ($a, $b) = (v1, v2); */
                {
                    OP *aassign = op->op_next;
                    int m_idx = (mark_sp > 0) ? --mark_sp : -1;
                    int base;
                    OP *pm_resume;
                    ir_ref dst_svs[4];
                    if (m_idx < 0 || !mark_op[m_idx] || mark_dirty[m_idx]) {
                        goto compile_fail;
                    }
                    base      = mark_base[m_idx];
                    pm_resume = mark_op[m_idx];
                    if (!aassign || aassign->op_type != OP_AASSIGN
                        || (aassign->op_private & (OPpASSIGN_COMMON_AGG | OPpASSIGN_COMMON_SCALAR))
                        || sp != base + (int)cnt) {
                        goto compile_fail;
                    }
                    /* Reject any overlapping RHS/LHS padix (e.g. ($a, $b) = ($b, $a)) */
                    for (j = 0; j < cnt; j++) {
                        SsubVal rhs = stk[base + j];
                        if (rhs.type != JT_I64 && rhs.type != JT_F64 && rhs.type != JT_SV) {
                            goto compile_fail;
                        }
                        if (rhs.padix >= op->op_targ && rhs.padix < op->op_targ + cnt) {
                            goto compile_fail;
                        }
                        for (k = 0; k < cnt; k++) {
                            SV *osv = NULL;
                            if (rhs.outer_sv && ssub_is_outer_padix(&sc, op->op_targ + k, &osv)
                                && rhs.outer_sv == osv) {
                                goto compile_fail;
                            }
                        }
                    }
                    /* Pre-check writability of all destinations and non-magic of SV RHS
                     * before mutating any destination so deopt at pm_resume is atomic. */
                    for (k = 0; k < cnt; k++) {
                        ir_ref ok_dst, if_fail;
                        dst_svs[k] = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref,
                                                      op->op_targ + k, '$');
#ifdef MULTIPLICITY
                        ok_dst = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_can_store_sv),
                                           thx_ref, dst_svs[k]);
#else
                        ok_dst = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_sv_can_store_sv),
                                           dst_svs[k]);
#endif
                        if_fail = ir_IF(ir_EQ(ok_dst, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, pm_resume, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, base, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_fail);
                        if (stk[base + k].type == JT_SV) {
                            ir_ref def_r, if_mag;
#ifdef MULTIPLICITY
                            def_r = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_sv_is_defined),
                                              thx_ref, stk[base + k].ref);
#else
                            def_r = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_sv_is_defined),
                                              stk[base + k].ref);
#endif
                            if_mag = ir_IF(ir_LT(def_r, ir_CONST_I32(0)));
                            ir_IF_TRUE_cold(if_mag);
                            ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, pm_resume, cur_cop,
                                                 has_locals, old_comppad_slot, old_curpad_slot,
                                                 old_depth_slot, bdepth, cur_shifts, reg,
                                                 deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                                 stk, base, mark_base, mark_sp, out_ret_ref);
                            ir_IF_FALSE(if_mag);
                        }
                    }
                    for (k = 0; k < cnt; k++) {
                        SsubVal rhs = stk[base + k];
                        ir_ref ok, if_fail;
                        if (rhs.type == JT_I64) {
                            ok = ssub_emit_store_iv_fast(ctx, thx_ref, dst_svs[k], rhs.ref);
                        }
                        else if (rhs.type == JT_F64) {
                            ok = ssub_emit_store_nv_fast(ctx, thx_ref, dst_svs[k], rhs.ref);
                        }
                        else {
                            ok = ssub_emit_store_sv_fast(ctx, thx_ref, dst_svs[k], rhs.ref);
                        }
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, pm_resume, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, base, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_fail);
                    }
                    if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                    sp = base;
                    op = aassign->op_next;
                    break;
                }
            }

            case OP_SASSIGN: {
                bool back = (op->op_private & OPpASSIGN_BACKWARDS) ? TRUE : FALSE;
                SsubVal rhs, lhs;
                ir_ref ok, if_fail;
                if (sp < 2) {
                    goto compile_fail;
                }
                lhs = back ? stk[sp - 2] : stk[sp - 1];
                rhs = back ? stk[sp - 1] : stk[sp - 2];
                if (!lhs.is_lval || lhs.type != JT_SV) {
                    goto compile_fail;
                }
                if (rhs.type == JT_I64) {
                    ok = ssub_emit_store_iv_fast(ctx, thx_ref, lhs.ref, rhs.ref);
                }
                else if (rhs.type == JT_F64) {
                    ok = ssub_emit_store_nv_fast(ctx, thx_ref, lhs.ref, rhs.ref);
                }
                else if (rhs.type == JT_SV) {
                    ok = ssub_emit_store_sv_fast(ctx, thx_ref, lhs.ref, rhs.ref);
                }
                else if (rhs.type == JT_BOOL) {
                    ir_ref bsv = ir_COND(IR_ADDR, rhs.ref,
                                         SSUB_PL_ADDR(thx_ref, sv_yes),
                                         SSUB_PL_ADDR(thx_ref, sv_no));
                    ok = ssub_emit_store_sv_fast(ctx, thx_ref, lhs.ref, bsv);
                }
                else {
                    goto compile_fail;
                }
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_fail);
                if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                sp -= 2;
                if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                    stk[sp].ref        = lhs.ref;
                    stk[sp].type       = JT_SV;
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_outer   = FALSE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = 0;
                    stk[sp].outer_sv   = NULL;
                    sp++;
                }
                op = op->op_next;
                break;
            }

            case OP_PARAMSTORE: {
                SsubVal rhs;
                ir_ref dst_sv, ok, if_fail;
                if (sp < 1 || op->op_targ == 0) {
                    goto compile_fail;
                }
                rhs    = stk[sp - 1];
                dst_sv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                    (intptr_t)(op->op_targ * sizeof(SV *))));
                if (rhs.type == JT_I64) {
                    ok = ssub_emit_store_iv_fast(ctx, thx_ref, dst_sv, rhs.ref);
                }
                else if (rhs.type == JT_F64) {
                    ok = ssub_emit_store_nv_fast(ctx, thx_ref, dst_sv, rhs.ref);
                }
                else if (rhs.type == JT_SV) {
                    ok = ssub_emit_store_sv_fast(ctx, thx_ref, dst_sv, rhs.ref);
                }
                else if (rhs.type == JT_BOOL) {
                    ir_ref bsv = ir_COND(IR_ADDR, rhs.ref,
                                         SSUB_PL_ADDR(thx_ref, sv_yes),
                                         SSUB_PL_ADDR(thx_ref, sv_no));
                    ok = ssub_emit_store_sv_fast(ctx, thx_ref, dst_sv, bsv);
                }
                else {
                    goto compile_fail;
                }
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_fail);
                sp--;
                op = op->op_next;
                break;
            }

            case OP_SHIFT: {
                if (sp >= SSUB_MAX_STACK || cur_shifts >= JIT_STATEFUL_MAX_ARGS) {
                    goto compile_fail;
                }
                stk[sp].ref        = ssub_emit_load_arg_sv(ctx, thx_ref, out_ret_ref, cur_shifts);
                stk[sp].type       = JT_SV;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = NULL;
                cur_shifts++;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_GVSV: {
                GV *gv = cGVOPx_gv(op);
                if (sp >= SSUB_MAX_STACK) goto compile_fail;
#ifdef MULTIPLICITY
                stk[sp].ref = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_gv_sv_fetch),
                                        thx_ref, ir_CONST_ADDR(gv));
#else
                stk[sp].ref = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_gv_sv_fetch),
                                        ir_CONST_ADDR(gv));
#endif
                stk[sp].type       = JT_SV;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = NULL;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_UNDEF: {
                if (op->op_private & OPpTARGET_MY) {
                    ir_ref dst_sv, ok, if_fail;
                    dst_sv = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref, op->op_targ, '$');
#ifdef MULTIPLICITY
                    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_set_undef_safe), thx_ref, dst_sv);
#else
                    ok = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_sv_set_undef_safe), dst_sv);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_fail);
                    if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                    if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                        if (sp >= SSUB_MAX_STACK) goto compile_fail;
                        stk[sp].ref        = dst_sv;
                        stk[sp].type       = JT_SV;
                        stk[sp].is_lval    = FALSE;
                        stk[sp].is_outer   = FALSE;
                        stk[sp].is_scratch = FALSE;
                        stk[sp].is_const   = FALSE;
                        stk[sp].padix      = 0;
                        stk[sp].outer_sv   = NULL;
                        sp++;
                    }
                }
                else {
                    if (sp >= SSUB_MAX_STACK) goto compile_fail;
                    stk[sp].ref        = SSUB_PL_ADDR(thx_ref, sv_undef);
                    stk[sp].type       = JT_SV;
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_outer   = FALSE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = 0;
                    stk[sp].outer_sv   = NULL;
                    sp++;
                }
                op = op->op_next;
                break;
            }

            case OP_AELEMFAST: {
                U8 eff_idx = (U8)(cur_shifts + (U8)(I8)op->op_private);
                if (sp >= SSUB_MAX_STACK || eff_idx >= JIT_STATEFUL_MAX_ARGS) goto compile_fail;
                stk[sp].ref        = ssub_emit_load_arg_sv(ctx, thx_ref, out_ret_ref, eff_idx);
                stk[sp].type       = JT_SV;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = NULL;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_MULTIDEREF: {
                I32 midx = ssub_find_mderef(&sc, op);
                const SsubMderef *mp;
                SsubSvFailCtx fc;
                JitSvEmit se;
                ir_ref cur_sv = IR_UNUSED;
                U8 s;
                bool do_write;
                if (midx < 0) goto compile_fail;
                mp = &sc.mderefs[midx];
                do_write = (mp->is_mod && !mp->is_defer) ? TRUE : FALSE;
                if (do_write) {
                    if (sp < 1 || !op->op_next || op->op_next->op_type != OP_SASSIGN
                        || ssub_find_block(&sc, op->op_next) >= 0) {
                        goto compile_fail;
                    }
                }
                else if (sp >= SSUB_MAX_STACK) {
                    goto compile_fail;
                }
                fc.thx_ref          = thx_ref;
                fc.cv_ref           = cv_ref;
                fc.deopt_op         = op;
                fc.deopt_cop        = cur_cop;
                fc.has_locals       = has_locals;
                fc.old_comppad_slot = old_comppad_slot;
                fc.old_curpad_slot  = old_curpad_slot;
                fc.old_depth_slot   = old_depth_slot;
                fc.bdepth           = bdepth;
                fc.prologue_shifted = cur_shifts;
                fc.reg              = reg;
                fc.deopt_val_buf    = deopt_val_buf;
                fc.deopt_type_buf   = deopt_type_buf;
                fc.deopt_mark_buf   = deopt_mark_buf;
                fc.stk              = stk;
                fc.sp               = sp;
                fc.mark_base        = mark_base;
                fc.mark_sp          = mark_sp;
                fc.out_ret_ref      = out_ret_ref;
                se.ctx              = ctx;
                se.thx_ref          = thx_ref;
                se.emit_fail        = ssub_sv_fail;
                se.fail_ctx         = &fc;

                for (s = 0; s < mp->num_steps; s++) {
                    const SsubMdStep *st = &mp->steps[s];
                    bool is_last = (s == mp->num_steps - 1);
                    bool step_is_hv = (st->kind == SMSTEP_RV_HV || st->kind == SMSTEP_PAD_HV);
                    ir_ref cont_ref;

                    if (st->root_is_defgv) {
                        U8 eff = (U8)(cur_shifts + (U8)st->av_const_idx);
                        cur_sv = ssub_emit_load_arg_sv(ctx, thx_ref, out_ret_ref, eff);
                        continue;
                    }
                    if (st->root_padix != 0) {
                        char sigil = (st->kind == SMSTEP_PAD_HV) ? '%'
                                   : ((st->kind == SMSTEP_PAD_AV) ? '@' : '$');
                        cur_sv = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref,
                                                  st->root_padix, sigil);
                    }
                    if (st->kind == SMSTEP_PAD_HV || st->kind == SMSTEP_PAD_AV) {
                        cont_ref = jit_sv_emit_pad_container(&se, cur_sv, step_is_hv);
                    }
                    else {
                        cont_ref = jit_sv_emit_rv_to_container(&se, cur_sv, step_is_hv,
                                                               (do_write && is_last), TRUE);
                    }

                    if (do_write && is_last) {
                        SsubVal rhs = stk[sp - 1];
                        ir_ref ok, if_fail;
                        if (step_is_hv) {
                            ir_ref ksv_ref;
                            ir_ref hash_ref;
                            if (st->is_const_idx) {
                                HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(st->key_sv));
                                ksv_ref  = ir_CONST_ADDR(st->key_sv);
                                hash_ref = ir_CONST_U32(hek->hek_hash);
                            }
                            else {
                                ksv_ref  = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref,
                                                            st->idx_padix, '$');
                                hash_ref = ir_CONST_U32(0);
                            }
                            if (rhs.type == JT_I64) {
#ifdef MULTIPLICITY
                                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_store_iv),
                                               thx_ref, cont_ref, ksv_ref, hash_ref, rhs.ref);
#else
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_store_iv),
                                               cont_ref, ksv_ref, hash_ref, rhs.ref);
#endif
                            }
                            else if (rhs.type == JT_F64) {
#ifdef MULTIPLICITY
                                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_store_nv),
                                               thx_ref, cont_ref, ksv_ref, hash_ref, rhs.ref);
#else
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_store_nv),
                                               cont_ref, ksv_ref, hash_ref, rhs.ref);
#endif
                            }
                            else if (rhs.type == JT_SV || rhs.type == JT_BOOL) {
                                ir_ref vsv = (rhs.type == JT_BOOL)
                                             ? ir_COND(IR_ADDR, rhs.ref,
                                                       SSUB_PL_ADDR(thx_ref, sv_yes),
                                                       SSUB_PL_ADDR(thx_ref, sv_no))
                                             : rhs.ref;
#ifdef MULTIPLICITY
                                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_store_sv),
                                               thx_ref, cont_ref, ksv_ref, hash_ref, vsv);
#else
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_store_sv),
                                               cont_ref, ksv_ref, hash_ref, vsv);
#endif
                            }
                            else {
                                goto compile_fail;
                            }
                        }
                        else {
                            ir_ref idx_ref;
                            if (st->is_const_idx) {
                                idx_ref = ir_CONST_I64(st->av_const_idx);
                            }
                            else {
                                ir_ref isv = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref,
                                                              st->idx_padix, '$');
                                idx_ref = jit_sv_emit_unbox_iv(&se, isv);
                            }
                            if (rhs.type == JT_I64) {
#ifdef MULTIPLICITY
                                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_av_store_iv),
                                               thx_ref, cont_ref, idx_ref, rhs.ref,
                                               ir_CONST_ADDR(NULL));
#else
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_av_store_iv),
                                               cont_ref, idx_ref, rhs.ref,
                                               ir_CONST_ADDR(NULL));
#endif
                            }
                            else if (rhs.type == JT_F64) {
#ifdef MULTIPLICITY
                                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_av_store_nv),
                                               thx_ref, cont_ref, idx_ref, rhs.ref,
                                               ir_CONST_ADDR(NULL));
#else
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_av_store_nv),
                                               cont_ref, idx_ref, rhs.ref,
                                               ir_CONST_ADDR(NULL));
#endif
                            }
                            else if (rhs.type == JT_SV || rhs.type == JT_BOOL) {
                                ir_ref vsv = (rhs.type == JT_BOOL)
                                             ? ir_COND(IR_ADDR, rhs.ref,
                                                       SSUB_PL_ADDR(thx_ref, sv_yes),
                                                       SSUB_PL_ADDR(thx_ref, sv_no))
                                             : rhs.ref;
#ifdef MULTIPLICITY
                                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_av_store_sv),
                                               thx_ref, cont_ref, idx_ref, vsv,
                                               ir_CONST_ADDR(NULL));
#else
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_av_store_sv),
                                               cont_ref, idx_ref, vsv,
                                               ir_CONST_ADDR(NULL));
#endif
                            }
                            else {
                                goto compile_fail;
                            }
                        }
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_fail);
                        if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                        sp--;
                        op = op->op_next->op_next;
                        goto mderef_done;
                    }

                    if (is_last && mp->end_container_kind != 0) {
                        cur_sv = cont_ref;
                        break;
                    }

                    if (step_is_hv) {
                        bool want_ex = (mp->is_exists && is_last);
                        if (st->is_const_idx) {
                            cur_sv = jit_sv_emit_hv_fetch_const(&se, cont_ref, st->key_sv,
                                                                want_ex ? tmp_iv_slot : tmp_sv_slot,
                                                                want_ex);
                        }
                        else {
                            ir_ref ksv_ref = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref,
                                                              st->idx_padix, '$');
                            ir_ref ok, if_fail;
                            if (want_ex) {
#ifdef MULTIPLICITY
                                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                                               thx_ref, cont_ref, ksv_ref, ir_CONST_U32(0), tmp_iv_slot);
#else
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                                               cont_ref, ksv_ref, ir_CONST_U32(0), tmp_iv_slot);
#endif
                            }
                            else {
#ifdef MULTIPLICITY
                                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                                               thx_ref, cont_ref, ksv_ref, ir_CONST_U32(0), tmp_sv_slot);
#else
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                                               cont_ref, ksv_ref, ir_CONST_U32(0), tmp_sv_slot);
#endif
                            }
                            if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                            ir_IF_TRUE_cold(if_fail);
                            ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                                 has_locals, old_comppad_slot, old_curpad_slot,
                                                 old_depth_slot, bdepth, cur_shifts, reg,
                                                 deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                                 stk, sp, mark_base, mark_sp, out_ret_ref);
                            ir_IF_FALSE(if_fail);
                            cur_sv = want_ex
                                     ? ir_NE(ir_LOAD_I64(tmp_iv_slot), ir_CONST_I64(0))
                                     : ir_LOAD_A(tmp_sv_slot);
                        }
                    }
                    else {
                        ir_ref idx_ref;
                        if (st->is_const_idx) {
                            idx_ref = ir_CONST_I64(st->av_const_idx);
                        }
                        else {
                            ir_ref isv = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref,
                                                          st->idx_padix, '$');
                            idx_ref = jit_sv_emit_unbox_iv(&se, isv);
                        }
                        cur_sv = jit_sv_emit_av_fetch(&se, cont_ref, idx_ref,
                                                      (mp->is_defer && is_last), FALSE);
                    }
                }
                stk[sp].ref        = cur_sv;
                stk[sp].type       = mp->end_container_kind == 1 ? JT_HV
                                   : mp->end_container_kind == 2 ? JT_AV
                                   : mp->is_exists ? JT_BOOL : JT_SV;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = NULL;
                sp++;
                op = op->op_next;
            mderef_done:
                break;
            }

            case OP_RV2AV: {
                OP *kid = (op->op_flags & OPf_KIDS) ? cUNOPx(op)->op_first : NULL;
                bool is_defgv = (kid != NULL && kid->op_type == OP_GV
                                 && OpSIBLING(kid) == NULL
                                 && cGVOPx_gv(kid) == PL_defgv);
                if (is_defgv) {
                    ir_ref argc_i64 = ir_ZEXT_I64(ir_LOAD_U8(ir_ADD_OFFSET(out_ret_ref,
                                          (intptr_t)offsetof(JitStatefulRet, argc))));
                    if (sp >= SSUB_MAX_STACK) goto compile_fail;
                    if (op->op_private & OPpTRUEBOOL) {
                        stk[sp].ref  = ir_GT(argc_i64, ir_CONST_I64((I64)cur_shifts));
                        stk[sp].type = JT_BOOL;
                    }
                    else {
                        ir_ref rem = (cur_shifts > 0)
                                     ? ir_SUB_I64(argc_i64, ir_CONST_I64((I64)cur_shifts))
                                     : argc_i64;
                        stk[sp].ref  = ir_COND(IR_I64, ir_LT(rem, ir_CONST_I64(0)),
                                               ir_CONST_I64(0), rem);
                        stk[sp].type = JT_I64;
                    }
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_outer   = FALSE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = 0;
                    stk[sp].outer_sv   = NULL;
                    sp++;
                }
                else {
                    SsubSvFailCtx fc;
                    JitSvEmit se;
                    ir_ref av_ref;
                    if (sp < 1 || stk[sp - 1].type != JT_SV) goto compile_fail;
                    fc.thx_ref          = thx_ref;
                    fc.cv_ref           = cv_ref;
                    fc.deopt_op         = op;
                    fc.deopt_cop        = cur_cop;
                    fc.has_locals       = has_locals;
                    fc.old_comppad_slot = old_comppad_slot;
                    fc.old_curpad_slot  = old_curpad_slot;
                    fc.old_depth_slot   = old_depth_slot;
                    fc.bdepth           = bdepth;
                    fc.prologue_shifted = cur_shifts;
                    fc.reg              = reg;
                    fc.deopt_val_buf    = deopt_val_buf;
                    fc.deopt_type_buf   = deopt_type_buf;
                    fc.deopt_mark_buf   = deopt_mark_buf;
                    fc.stk              = stk;
                    fc.sp               = sp;
                    fc.mark_base        = mark_base;
                    fc.mark_sp          = mark_sp;
                    fc.out_ret_ref      = out_ret_ref;
                    se.ctx              = ctx;
                    se.thx_ref          = thx_ref;
                    se.emit_fail        = ssub_sv_fail;
                    se.fail_ctx         = &fc;
                    av_ref = jit_sv_emit_rv_to_container(&se, stk[sp - 1].ref, FALSE, FALSE, TRUE);
                    if (op->op_flags & OPf_REF) {
                        stk[sp - 1].ref  = av_ref;
                        stk[sp - 1].type = JT_AV;
                    }
                    else if (op->op_private & OPpTRUEBOOL) {
                        stk[sp - 1].ref  = jit_sv_emit_av_len(&se, av_ref, TRUE);
                        stk[sp - 1].type = JT_BOOL;
                    }
                    else {
                        stk[sp - 1].ref  = jit_sv_emit_av_len(&se, av_ref, FALSE);
                        stk[sp - 1].type = JT_I64;
                    }
                    stk[sp - 1].is_lval    = FALSE;
                    stk[sp - 1].is_scratch = FALSE;
                    stk[sp - 1].is_const   = FALSE;
                }
                op = op->op_next;
                break;
            }

            case OP_AV2ARYLEN: {
                JitSvEmit se;
                if (sp < 1 || stk[sp - 1].type != JT_AV) goto compile_fail;
                se.ctx       = ctx;
                se.thx_ref   = thx_ref;
                se.emit_fail = NULL;
                se.fail_ctx  = NULL;
                stk[sp - 1].ref        = jit_sv_emit_av_fill(&se, stk[sp - 1].ref);
                stk[sp - 1].type       = JT_I64;
                stk[sp - 1].is_lval    = FALSE;
                stk[sp - 1].is_scratch = FALSE;
                stk[sp - 1].is_const   = FALSE;
                op = op->op_next;
                break;
            }

            case OP_RV2HV: {
                SsubSvFailCtx fc;
                JitSvEmit se;
                if (sp < 1 || stk[sp - 1].type != JT_SV) goto compile_fail;
                fc.thx_ref          = thx_ref;
                fc.cv_ref           = cv_ref;
                fc.deopt_op         = op;
                fc.deopt_cop        = cur_cop;
                fc.has_locals       = has_locals;
                fc.old_comppad_slot = old_comppad_slot;
                fc.old_curpad_slot  = old_curpad_slot;
                fc.old_depth_slot   = old_depth_slot;
                fc.bdepth           = bdepth;
                fc.prologue_shifted = cur_shifts;
                fc.reg              = reg;
                fc.deopt_val_buf    = deopt_val_buf;
                fc.deopt_type_buf   = deopt_type_buf;
                fc.deopt_mark_buf   = deopt_mark_buf;
                fc.stk              = stk;
                fc.sp               = sp;
                fc.mark_base        = mark_base;
                fc.mark_sp          = mark_sp;
                fc.out_ret_ref      = out_ret_ref;
                se.ctx              = ctx;
                se.thx_ref          = thx_ref;
                se.emit_fail        = ssub_sv_fail;
                se.fail_ctx         = &fc;
                stk[sp - 1].ref        = jit_sv_emit_rv_to_container(&se, stk[sp - 1].ref, TRUE, FALSE, TRUE);
                stk[sp - 1].type       = JT_HV;
                stk[sp - 1].is_lval    = FALSE;
                stk[sp - 1].is_scratch = FALSE;
                stk[sp - 1].is_const   = FALSE;
                op = op->op_next;
                break;
            }

            case OP_HELEM: {
                ir_ref hv_ref, key_sv, ok, if_fail;
                if (sp < 2 || stk[sp - 2].type != JT_HV) goto compile_fail;
                hv_ref = stk[sp - 2].ref;
                if (stk[sp - 1].type == JT_SV) {
                    key_sv = stk[sp - 1].ref;
                }
                else if (stk[sp - 1].type == JT_I64) {
#ifdef MULTIPLICITY
                    key_sv = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_iv),
                                       thx_ref, stk[sp - 1].ref);
#else
                    key_sv = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_iv),
                                       stk[sp - 1].ref);
#endif
                }
                else {
                    goto compile_fail;
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                               thx_ref, hv_ref, key_sv, ir_CONST_U32(0), tmp_sv_slot);
#else
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                               hv_ref, key_sv, ir_CONST_U32(0), tmp_sv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_fail);
                sp -= 2;
                stk[sp].ref        = ir_LOAD_A(tmp_sv_slot);
                stk[sp].type       = JT_SV;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = NULL;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_EXISTS: {
                ir_ref hv_ref, key_sv, ok, if_fail;
                if (sp < 2 || stk[sp - 2].type != JT_HV) goto compile_fail;
                hv_ref = stk[sp - 2].ref;
                if (stk[sp - 1].type == JT_SV) {
                    key_sv = stk[sp - 1].ref;
                }
                else if (stk[sp - 1].type == JT_I64) {
#ifdef MULTIPLICITY
                    key_sv = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_iv),
                                       thx_ref, stk[sp - 1].ref);
#else
                    key_sv = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_iv),
                                       stk[sp - 1].ref);
#endif
                }
                else {
                    goto compile_fail;
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                               thx_ref, hv_ref, key_sv, ir_CONST_U32(0), tmp_iv_slot);
#else
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                               hv_ref, key_sv, ir_CONST_U32(0), tmp_iv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_fail);
                sp -= 2;
                if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                    stk[sp].ref        = ir_NE(ir_LOAD_I64(tmp_iv_slot), ir_CONST_I64(0));
                    stk[sp].type       = JT_BOOL;
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_outer   = FALSE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = 0;
                    stk[sp].outer_sv   = NULL;
                    sp++;
                }
                op = op->op_next;
                break;
            }

            case OP_AELEM: {
                SsubSvFailCtx fc;
                JitSvEmit se;
                ir_ref idx_ref;
                if (sp < 2 || stk[sp - 2].type != JT_AV) goto compile_fail;
                fc.thx_ref          = thx_ref;
                fc.cv_ref           = cv_ref;
                fc.deopt_op         = op;
                fc.deopt_cop        = cur_cop;
                fc.has_locals       = has_locals;
                fc.old_comppad_slot = old_comppad_slot;
                fc.old_curpad_slot  = old_curpad_slot;
                fc.old_depth_slot   = old_depth_slot;
                fc.bdepth           = bdepth;
                fc.prologue_shifted = cur_shifts;
                fc.reg              = reg;
                fc.deopt_val_buf    = deopt_val_buf;
                fc.deopt_type_buf   = deopt_type_buf;
                fc.deopt_mark_buf   = deopt_mark_buf;
                fc.stk              = stk;
                fc.sp               = sp;
                fc.mark_base        = mark_base;
                fc.mark_sp          = mark_sp;
                fc.out_ret_ref      = out_ret_ref;
                se.ctx              = ctx;
                se.thx_ref          = thx_ref;
                se.emit_fail        = ssub_sv_fail;
                se.fail_ctx         = &fc;
                if (stk[sp - 1].type == JT_I64) {
                    idx_ref = stk[sp - 1].ref;
                }
                else if (stk[sp - 1].type == JT_SV) {
                    idx_ref = jit_sv_emit_unbox_iv(&se, stk[sp - 1].ref);
                }
                else {
                    goto compile_fail;
                }
                {
                    ir_ref elem = jit_sv_emit_av_fetch(&se, stk[sp - 2].ref, idx_ref, FALSE, FALSE);
                    sp -= 2;
                    stk[sp].ref        = elem;
                    stk[sp].type       = JT_SV;
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_outer   = FALSE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = 0;
                    stk[sp].outer_sv   = NULL;
                    sp++;
                }
                op = op->op_next;
                break;
            }

            case OP_REF: {
                I32 ridx = ssub_find_ref(&sc, op);
                ir_ref ok, if_fail;
                if (ridx < 0 || sp < 1 || stk[sp - 1].type != JT_SV) goto compile_fail;
#ifdef MULTIPLICITY
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_ref_str),
                               thx_ref, stk[sp - 1].ref,
                               ir_CONST_ADDR(ref_scratches[ridx]), tmp_sv_slot);
#else
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_ref_str),
                               stk[sp - 1].ref,
                               ir_CONST_ADDR(ref_scratches[ridx]), tmp_sv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_fail);
                stk[sp - 1].ref        = ir_LOAD_A(tmp_sv_slot);
                stk[sp - 1].type       = JT_SV;
                stk[sp - 1].is_lval    = FALSE;
                stk[sp - 1].is_scratch = TRUE;
                stk[sp - 1].is_const   = FALSE;
                op = op->op_next;
                break;
            }

            case OP_ISA: {
                ir_ref bv;
                if (sp < 2) goto compile_fail;
                if (stk[sp - 2].type != JT_SV) {
                    bv = ir_CONST_BOOL(0);
                }
                else {
                    SsubSvFailCtx fc;
                    JitSvEmit se;
                    ir_ref ic_ref = IR_UNUSED;
                    const OP *cls_op = (op->op_flags & OPf_KIDS)
                                       ? OpSIBLING(cUNOPx(op)->op_first) : NULL;
                    if (stk[sp - 1].type != JT_SV) goto compile_fail;
                    if (cls_op && cls_op->op_type == OP_CONST
                        && reg->isa_pics && isa_pic_cursor < reg->num_isa_pics) {
                        SV *csv = cSVOPx_sv(cls_op);
                        if (csv && SvPOK(csv) && !SvGMAGICAL(csv)) {
                            ic_ref = ir_CONST_ADDR(&reg->isa_pics[isa_pic_cursor++]);
                        }
                    }
                    fc.thx_ref          = thx_ref;
                    fc.cv_ref           = cv_ref;
                    fc.deopt_op         = op;
                    fc.deopt_cop        = cur_cop;
                    fc.has_locals       = has_locals;
                    fc.old_comppad_slot = old_comppad_slot;
                    fc.old_curpad_slot  = old_curpad_slot;
                    fc.old_depth_slot   = old_depth_slot;
                    fc.bdepth           = bdepth;
                    fc.prologue_shifted = cur_shifts;
                    fc.reg              = reg;
                    fc.deopt_val_buf    = deopt_val_buf;
                    fc.deopt_type_buf   = deopt_type_buf;
                    fc.deopt_mark_buf   = deopt_mark_buf;
                    fc.stk              = stk;
                    fc.sp               = sp;
                    fc.mark_base        = mark_base;
                    fc.mark_sp          = mark_sp;
                    fc.out_ret_ref      = out_ret_ref;
                    se.ctx              = ctx;
                    se.thx_ref          = thx_ref;
                    se.emit_fail        = ssub_sv_fail;
                    se.fail_ctx         = &fc;
                    bv = jit_sv_emit_isa(&se, stk[sp - 2].ref, stk[sp - 1].ref,
                                         tmp_iv_slot, ic_ref);
                }
                sp -= 2;
                stk[sp].ref        = bv;
                stk[sp].type       = JT_BOOL;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = NULL;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_BLESSED:
            case OP_REFTYPE: {
                if (sp < 1) goto compile_fail;
                /* M22: fuse defined(blessed($x)) -> inline is_blessed */
                if (op->op_type == OP_BLESSED && op->op_next
                    && op->op_next->op_type == OP_DEFINED
                    && ssub_find_block(&sc, op->op_next) < 0) {
                    if (stk[sp - 1].type != JT_SV) {
                        stk[sp - 1].ref = ir_CONST_BOOL(0);
                    }
                    else {
                        SsubSvFailCtx fc;
                        JitSvEmit se;
                        fc.thx_ref          = thx_ref;
                        fc.cv_ref           = cv_ref;
                        fc.deopt_op         = op;
                        fc.deopt_cop        = cur_cop;
                        fc.has_locals       = has_locals;
                        fc.old_comppad_slot = old_comppad_slot;
                        fc.old_curpad_slot  = old_curpad_slot;
                        fc.old_depth_slot   = old_depth_slot;
                        fc.bdepth           = bdepth;
                        fc.prologue_shifted = cur_shifts;
                        fc.reg              = reg;
                        fc.deopt_val_buf    = deopt_val_buf;
                        fc.deopt_type_buf   = deopt_type_buf;
                        fc.deopt_mark_buf   = deopt_mark_buf;
                        fc.stk              = stk;
                        fc.sp               = sp;
                        fc.mark_base        = mark_base;
                        fc.mark_sp          = mark_sp;
                        fc.out_ret_ref      = out_ret_ref;
                        se.ctx              = ctx;
                        se.thx_ref          = thx_ref;
                        se.emit_fail        = ssub_sv_fail;
                        se.fail_ctx         = &fc;
                        stk[sp - 1].ref = jit_sv_emit_is_blessed(&se, stk[sp - 1].ref);
                    }
                    stk[sp - 1].type       = JT_BOOL;
                    stk[sp - 1].is_lval    = FALSE;
                    stk[sp - 1].is_outer   = FALSE;
                    stk[sp - 1].is_scratch = FALSE;
                    stk[sp - 1].is_const   = FALSE;
                    stk[sp - 1].padix      = 0;
                    stk[sp - 1].outer_sv   = NULL;
                    op = op->op_next->op_next;
                    break;
                }
                /* M22: fuse reftype($x) eq/ne 'HASH'|... -> inline svtype compare */
                if (op->op_type == OP_REFTYPE && stk[sp - 1].type == JT_SV
                    && op->op_next && op->op_next->op_type == OP_CONST
                    && op->op_next->op_next
                    && (op->op_next->op_next->op_type == OP_SEQ
                        || op->op_next->op_next->op_type == OP_SNE)
                    && ssub_find_block(&sc, op->op_next) < 0
                    && ssub_find_block(&sc, op->op_next->op_next) < 0) {
                    U32 target_svt = 0;
                    if (jit_classify_reftype_const(aTHX_ cSVOPx_sv(op->op_next), &target_svt)) {
                        OP *cmp_op = op->op_next->op_next;
                        SsubSvFailCtx fc;
                        JitSvEmit se;
                        fc.thx_ref          = thx_ref;
                        fc.cv_ref           = cv_ref;
                        fc.deopt_op         = op;
                        fc.deopt_cop        = cur_cop;
                        fc.has_locals       = has_locals;
                        fc.old_comppad_slot = old_comppad_slot;
                        fc.old_curpad_slot  = old_curpad_slot;
                        fc.old_depth_slot   = old_depth_slot;
                        fc.bdepth           = bdepth;
                        fc.prologue_shifted = cur_shifts;
                        fc.reg              = reg;
                        fc.deopt_val_buf    = deopt_val_buf;
                        fc.deopt_type_buf   = deopt_type_buf;
                        fc.deopt_mark_buf   = deopt_mark_buf;
                        fc.stk              = stk;
                        fc.sp               = sp;
                        fc.mark_base        = mark_base;
                        fc.mark_sp          = mark_sp;
                        fc.out_ret_ref      = out_ret_ref;
                        se.ctx              = ctx;
                        se.thx_ref          = thx_ref;
                        se.emit_fail        = ssub_sv_fail;
                        se.fail_ctx         = &fc;
                        stk[sp - 1].ref = jit_sv_emit_reftype_eq(
                            &se, stk[sp - 1].ref, target_svt,
                            (cmp_op->op_type == OP_SNE) ? TRUE : FALSE, cur_cop);
                        stk[sp - 1].type       = JT_BOOL;
                        stk[sp - 1].is_lval    = FALSE;
                        stk[sp - 1].is_outer   = FALSE;
                        stk[sp - 1].is_scratch = FALSE;
                        stk[sp - 1].is_const   = FALSE;
                        stk[sp - 1].padix      = 0;
                        stk[sp - 1].outer_sv   = NULL;
                        op = cmp_op->op_next;
                        break;
                    }
                }
                if (stk[sp - 1].type != JT_SV) {
                    stk[sp - 1].ref = SSUB_PL_ADDR(thx_ref, sv_undef);
                }
                else {
                    SsubSvFailCtx fc;
                    JitSvEmit se;
                    fc.thx_ref          = thx_ref;
                    fc.cv_ref           = cv_ref;
                    fc.deopt_op         = op;
                    fc.deopt_cop        = cur_cop;
                    fc.has_locals       = has_locals;
                    fc.old_comppad_slot = old_comppad_slot;
                    fc.old_curpad_slot  = old_curpad_slot;
                    fc.old_depth_slot   = old_depth_slot;
                    fc.bdepth           = bdepth;
                    fc.prologue_shifted = cur_shifts;
                    fc.reg              = reg;
                    fc.deopt_val_buf    = deopt_val_buf;
                    fc.deopt_type_buf   = deopt_type_buf;
                    fc.deopt_mark_buf   = deopt_mark_buf;
                    fc.stk              = stk;
                    fc.sp               = sp;
                    fc.mark_base        = mark_base;
                    fc.mark_sp          = mark_sp;
                    fc.out_ret_ref      = out_ret_ref;
                    se.ctx              = ctx;
                    se.thx_ref          = thx_ref;
                    se.emit_fail        = ssub_sv_fail;
                    se.fail_ctx         = &fc;
                    if (op->op_type == OP_BLESSED) {
                        stk[sp - 1].ref = jit_sv_emit_blessed(&se, stk[sp - 1].ref, IR_UNUSED);
                    }
                    else {
                        ir_ref targ = (op->op_targ && curpad_ref != IR_UNUSED)
                            ? ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                                      (intptr_t)(op->op_targ * sizeof(SV *))))
                            : IR_UNUSED;
                        stk[sp - 1].ref = jit_sv_emit_reftype(&se, stk[sp - 1].ref, targ);
                    }
                }
                stk[sp - 1].type       = JT_SV;
                stk[sp - 1].is_lval    = FALSE;
                stk[sp - 1].is_outer   = FALSE;
                stk[sp - 1].is_scratch = FALSE;
                stk[sp - 1].is_const   = FALSE;
                stk[sp - 1].padix      = 0;
                stk[sp - 1].outer_sv   = NULL;
                op = op->op_next;
                break;
            }

            case OP_EMPTYAVHV: {
                void *fn_p = (op->op_private & OPpEMPTYAVHV_IS_HV)
                             ? (void *)jit_new_empty_hv_mortal
                             : (void *)jit_new_empty_av_mortal;
                if (sp >= SSUB_MAX_STACK) goto compile_fail;
#ifdef MULTIPLICITY
                stk[sp].ref = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(fn_p), thx_ref);
#else
                stk[sp].ref = ir_CALL(IR_ADDR, ir_CONST_ADDR(fn_p));
#endif
                stk[sp].type       = JT_SV;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = NULL;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_PADHV: {
                if (sp >= SSUB_MAX_STACK) goto compile_fail;
                stk[sp].ref        = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref,
                                                      op->op_targ, '%');
                stk[sp].type       = JT_HV;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = op->op_targ;
                stk[sp].outer_sv   = NULL;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_SREFGEN: {
                ir_ref rv, if_null;
                if (sp < 1 || (stk[sp - 1].type != JT_HV && stk[sp - 1].type != JT_AV
                               && stk[sp - 1].type != JT_SV)) {
                    goto compile_fail;
                }
#ifdef MULTIPLICITY
                rv = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_new_rv_inc_mortal),
                               thx_ref, stk[sp - 1].ref);
#else
                rv = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_new_rv_inc_mortal),
                               stk[sp - 1].ref);
#endif
                if_null = ir_IF(ir_EQ(rv, ir_CONST_ADDR(NULL)));
                ir_IF_TRUE_cold(if_null);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_null);
                stk[sp - 1].ref        = rv;
                stk[sp - 1].type       = JT_SV;
                stk[sp - 1].is_lval    = FALSE;
                stk[sp - 1].is_outer   = FALSE;
                stk[sp - 1].is_scratch = FALSE;
                stk[sp - 1].is_const   = FALSE;
                stk[sp - 1].padix      = 0;
                stk[sp - 1].outer_sv   = NULL;
                op = op->op_next;
                break;
            }

            case OP_ANONHASH:
            case OP_ANONLIST: {
                int saved_mark_sp = mark_sp;
                int base, nitems, k;
                ir_ref rv, if_null;
                if (mark_sp <= 0) goto compile_fail;
                base   = mark_base[--mark_sp];
                nitems = sp - base;
                if (nitems < 0 || nitems > SSUB_MAX_STACK
                    || (t == OP_ANONHASH && (nitems & 1) != 0)) {
                    goto compile_fail;
                }
                if (nitems == 0) {
                    void *fn_p = (t == OP_ANONHASH)
                                 ? (void *)jit_new_empty_hv_mortal
                                 : (void *)jit_new_empty_av_mortal;
#ifdef MULTIPLICITY
                    rv = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(fn_p), thx_ref);
#else
                    rv = ir_CALL(IR_ADDR, ir_CONST_ADDR(fn_p));
#endif
                }
                else {
                    ir_ref vals_buf = ir_ADD_OFFSET(deopt_val_buf,
                                          (intptr_t)offsetof(JitStatefulDeoptBuf, stk_vals));
                    void *fn_p = (t == OP_ANONHASH)
                                 ? (void *)jit_ssub_new_anonhash
                                 : (void *)jit_ssub_new_anonlist;
                    for (k = 0; k < nitems; k++) {
                        SsubVal iv = stk[base + k];
                        ir_ref vv = (iv.type == JT_BOOL) ? ir_ZEXT_I64(iv.ref) : iv.ref;
                        if (iv.type != JT_SV && iv.type != JT_I64
                            && iv.type != JT_F64 && iv.type != JT_BOOL) {
                            goto compile_fail;
                        }
                        ir_STORE(ir_ADD_OFFSET(vals_buf, (intptr_t)(k * sizeof(JitValue))), vv);
                        ir_STORE(ir_ADD_OFFSET(deopt_type_buf, (intptr_t)k), ir_CONST_U8(iv.type));
                    }
#ifdef MULTIPLICITY
                    rv = ir_CALL_4(IR_ADDR, ir_CONST_ADDR(fn_p),
                                   thx_ref, vals_buf, deopt_type_buf, ir_CONST_U8((U8)nitems));
#else
                    rv = ir_CALL_3(IR_ADDR, ir_CONST_ADDR(fn_p),
                                   vals_buf, deopt_type_buf, ir_CONST_U8((U8)nitems));
#endif
                    if_null = ir_IF(ir_EQ(rv, ir_CONST_ADDR(NULL)));
                    ir_IF_TRUE_cold(if_null);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, saved_mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_null);
                }
                sp = base;
                stk[sp].ref        = rv;
                stk[sp].type       = JT_SV;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = NULL;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_BLESS: {
                ir_ref ok, if_fail;
                if (sp < 2 || stk[sp - 2].type != JT_SV || stk[sp - 1].type != JT_SV) {
                    goto compile_fail;
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_bless),
                               thx_ref, stk[sp - 2].ref, stk[sp - 1].ref, ir_CONST_ADDR(NULL));
#else
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_bless),
                               stk[sp - 2].ref, stk[sp - 1].ref, ir_CONST_ADDR(NULL));
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_fail);
                if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                sp -= 2;
                if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                    stk[sp].ref        = stk[sp].ref;
                    stk[sp].type       = JT_SV;
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_outer   = FALSE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = 0;
                    stk[sp].outer_sv   = NULL;
                    sp++;
                }
                op = op->op_next;
                break;
            }

            case OP_LENGTH: {
                ir_ref ok, if_fail;
                if (sp < 1 || stk[sp - 1].type != JT_SV) goto compile_fail;
#ifdef MULTIPLICITY
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_length),
                               thx_ref, stk[sp - 1].ref, tmp_iv_slot);
#else
                ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_length),
                               stk[sp - 1].ref, tmp_iv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_fail);
                stk[sp - 1].ref        = ir_LOAD_I64(tmp_iv_slot);
                stk[sp - 1].type       = JT_I64;
                stk[sp - 1].is_lval    = FALSE;
                stk[sp - 1].is_outer   = FALSE;
                stk[sp - 1].is_scratch = FALSE;
                stk[sp - 1].is_const   = FALSE;
                stk[sp - 1].padix      = 0;
                stk[sp - 1].outer_sv   = NULL;
                op = op->op_next;
                break;
            }

            case OP_DEFINED: {
                ir_ref res, if_mag;
                if (sp < 1) goto compile_fail;
                if (stk[sp - 1].type == JT_I64 || stk[sp - 1].type == JT_F64
                    || stk[sp - 1].type == JT_BOOL) {
                    stk[sp - 1].ref  = ir_CONST_BOOL(1);
                    stk[sp - 1].type = JT_BOOL;
                }
                else {
#ifdef MULTIPLICITY
                    res = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_sv_is_defined),
                                    thx_ref, stk[sp - 1].ref);
#else
                    res = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_sv_is_defined),
                                    stk[sp - 1].ref);
#endif
                    if_mag = ir_IF(ir_LT(res, ir_CONST_I32(0)));
                    ir_IF_TRUE_cold(if_mag);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_mag);
                    stk[sp - 1].ref  = ir_NE(res, ir_CONST_I32(0));
                    stk[sp - 1].type = JT_BOOL;
                }
                stk[sp - 1].is_lval    = FALSE;
                stk[sp - 1].is_scratch = FALSE;
                stk[sp - 1].is_const   = FALSE;
                op = op->op_next;
                break;
            }

            case OP_NOT: {
                ir_ref bval;
                if (sp < 1) goto compile_fail;
                if (stk[sp - 1].type == JT_BOOL) {
                    bval = stk[sp - 1].ref;
                }
                else if (stk[sp - 1].type == JT_I64) {
                    bval = ir_NE(stk[sp - 1].ref, ir_CONST_I64(0));
                }
                else if (stk[sp - 1].type == JT_F64) {
                    bval = ir_NE(stk[sp - 1].ref, ir_CONST_DOUBLE(0.0));
                }
                else {
                    ir_ref tr, if_mag;
#ifdef MULTIPLICITY
                    tr = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_sv_is_truthy),
                                   thx_ref, stk[sp - 1].ref);
#else
                    tr = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_sv_is_truthy),
                                   stk[sp - 1].ref);
#endif
                    if_mag = ir_IF(ir_LT(tr, ir_CONST_I32(0)));
                    ir_IF_TRUE_cold(if_mag);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_mag);
                    bval = ir_NE(tr, ir_CONST_I32(0));
                }
                stk[sp - 1].ref        = ir_XOR_B(bval, ir_CONST_BOOL(1));
                stk[sp - 1].type       = JT_BOOL;
                stk[sp - 1].is_lval    = FALSE;
                stk[sp - 1].is_scratch = FALSE;
                stk[sp - 1].is_const   = FALSE;
                op = op->op_next;
                break;
            }

            case OP_SEQ: case OP_SNE: case OP_SLT:
            case OP_SLE: case OP_SGT: case OP_SGE: {
                ir_ref a, b, res_b;
                if (sp < 2 || stk[sp - 2].type != JT_SV || stk[sp - 1].type != JT_SV) {
                    goto compile_fail;
                }
                a = stk[sp - 2].ref;
                b = stk[sp - 1].ref;
                if (t == OP_SEQ || t == OP_SNE) {
                    bool is_eq = (t == OP_SEQ);
                    SV *c_sv = NULL;
                    ir_ref dyn_sv = IR_UNUSED;
                    if (stk[sp - 1].is_const && stk[sp - 1].outer_sv
                        && SvREADONLY(stk[sp - 1].outer_sv)
                        && (SvFLAGS(stk[sp - 1].outer_sv) & JIT_SV_READ_PV_MASK) == JIT_SV_READ_PV_EXPECT
                        && SvCUR(stk[sp - 1].outer_sv) <= 1) {
                        c_sv   = stk[sp - 1].outer_sv;
                        dyn_sv = a;
                    }
                    else if (stk[sp - 2].is_const && stk[sp - 2].outer_sv
                             && SvREADONLY(stk[sp - 2].outer_sv)
                             && (SvFLAGS(stk[sp - 2].outer_sv) & JIT_SV_READ_PV_MASK) == JIT_SV_READ_PV_EXPECT
                             && SvCUR(stk[sp - 2].outer_sv) <= 1) {
                        c_sv   = stk[sp - 2].outer_sv;
                        dyn_sv = b;
                    }
                    if (c_sv) {
                        STRLEN clen = SvCUR(c_sv);
                        ir_ref fd = ir_LOAD_U32(ir_ADD_OFFSET(dyn_sv, (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref if_pv = ir_IF(ir_EQ(ir_AND_U32(fd, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                                   ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
                        if (clen == 0) {
                            ir_ref ends[2], vals[2];
                            ir_IF_TRUE(if_pv);
                            {
                                ir_ref ld = ir_LOAD_I64(ir_ADD_OFFSET(
                                    ir_LOAD_A(ir_ADD_OFFSET(dyn_sv, (intptr_t)JIT_OFF_SV_ANY)),
                                    (intptr_t)JIT_OFF_XPV_CUR));
                                vals[0] = is_eq ? ir_EQ(ld, ir_CONST_I64(0))
                                                : ir_NE(ld, ir_CONST_I64(0));
                                ends[0] = ir_END();
                            }
                            ir_IF_FALSE_cold(if_pv);
                            {
                                ir_ref ok, if_fail, cmp_v;
#ifdef MULTIPLICITY
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                               thx_ref, a, b, tmp_iv_slot);
#else
                                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                               a, b, tmp_iv_slot);
#endif
                                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                                ir_IF_TRUE_cold(if_fail);
                                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                                     has_locals, old_comppad_slot, old_curpad_slot,
                                                     old_depth_slot, bdepth, cur_shifts, reg,
                                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                                ir_IF_FALSE(if_fail);
                                cmp_v   = ir_LOAD_I64(tmp_iv_slot);
                                vals[1] = is_eq ? ir_EQ(cmp_v, ir_CONST_I64(0))
                                                : ir_NE(cmp_v, ir_CONST_I64(0));
                                ends[1] = ir_END();
                            }
                            ir_MERGE_2(ends[0], ends[1]);
                            res_b = ir_PHI_2(IR_BOOL, vals[0], vals[1]);
                        }
                        else {
                            U8 cbyte = (U8)SvPVX_const(c_sv)[0];
                            ir_ref ends[3], vals[3];
                            ir_IF_TRUE(if_pv);
                            {
                                ir_ref ld = ir_LOAD_I64(ir_ADD_OFFSET(
                                    ir_LOAD_A(ir_ADD_OFFSET(dyn_sv, (intptr_t)JIT_OFF_SV_ANY)),
                                    (intptr_t)JIT_OFF_XPV_CUR));
                                ir_ref if_len1 = ir_IF(ir_EQ(ld, ir_CONST_I64(1)));
                                ir_IF_TRUE(if_len1);
                                {
                                    ir_ref pvd = ir_LOAD_A(ir_ADD_OFFSET(dyn_sv, (intptr_t)JIT_OFF_SV_PVX));
                                    ir_ref b0  = ir_LOAD_U8(pvd);
                                    vals[0] = is_eq ? ir_EQ(b0, ir_CONST_U8(cbyte))
                                                    : ir_NE(b0, ir_CONST_U8(cbyte));
                                    ends[0] = ir_END();
                                }
                                ir_IF_FALSE(if_len1);
                                vals[1] = ir_CONST_BOOL(is_eq ? 0 : 1);
                                ends[1] = ir_END();
                            }
                            ir_IF_FALSE_cold(if_pv);
                            {
                                ir_ref ok, if_fail, cmp_v;
#ifdef MULTIPLICITY
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                               thx_ref, a, b, tmp_iv_slot);
#else
                                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                               a, b, tmp_iv_slot);
#endif
                                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                                ir_IF_TRUE_cold(if_fail);
                                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                                     has_locals, old_comppad_slot, old_curpad_slot,
                                                     old_depth_slot, bdepth, cur_shifts, reg,
                                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                                ir_IF_FALSE(if_fail);
                                cmp_v   = ir_LOAD_I64(tmp_iv_slot);
                                vals[2] = is_eq ? ir_EQ(cmp_v, ir_CONST_I64(0))
                                                : ir_NE(cmp_v, ir_CONST_I64(0));
                                ends[2] = ir_END();
                            }
                            ir_MERGE_N(3, ends);
                            res_b = ir_PHI_N(IR_BOOL, 3, vals);
                        }
                    }
                    else {
                        ir_ref fa = ir_LOAD_U32(ir_ADD_OFFSET(a, (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref fb = ir_LOAD_U32(ir_ADD_OFFSET(b, (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref both_pv = ir_AND_B(
                            ir_EQ(ir_AND_U32(fa, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                  ir_CONST_U32(JIT_SV_READ_PV_EXPECT)),
                            ir_EQ(ir_AND_U32(fb, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                  ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
                        ir_ref if_pv = ir_IF(both_pv);
                        ir_ref ends[5], vals[5];
                        ir_IF_TRUE(if_pv);
                        {
                            ir_ref la = ir_LOAD_I64(ir_ADD_OFFSET(
                                ir_LOAD_A(ir_ADD_OFFSET(a, (intptr_t)JIT_OFF_SV_ANY)),
                                (intptr_t)JIT_OFF_XPV_CUR));
                            ir_ref lb = ir_LOAD_I64(ir_ADD_OFFSET(
                                ir_LOAD_A(ir_ADD_OFFSET(b, (intptr_t)JIT_OFF_SV_ANY)),
                                (intptr_t)JIT_OFF_XPV_CUR));
                            ir_ref if_len_ne = ir_IF(ir_NE(la, lb));
                            ir_IF_TRUE(if_len_ne);
                            ends[0] = ir_END();
                            vals[0] = ir_CONST_BOOL(is_eq ? 0 : 1);
                            ir_IF_FALSE(if_len_ne);
                            {
                                ir_ref if_z = ir_IF(ir_EQ(la, ir_CONST_I64(0)));
                                ir_IF_TRUE(if_z);
                                ends[1] = ir_END();
                                vals[1] = ir_CONST_BOOL(is_eq ? 1 : 0);
                                ir_IF_FALSE(if_z);
                                {
                                    ir_ref pva = ir_LOAD_A(ir_ADD_OFFSET(a, (intptr_t)JIT_OFF_SV_PVX));
                                    ir_ref pvb = ir_LOAD_A(ir_ADD_OFFSET(b, (intptr_t)JIT_OFF_SV_PVX));
                                    ir_ref if_same = ir_IF(ir_EQ(pva, pvb));
                                    ir_IF_TRUE(if_same);
                                    ends[2] = ir_END();
                                    vals[2] = ir_CONST_BOOL(is_eq ? 1 : 0);
                                    ir_IF_FALSE(if_same);
                                    {
                                        ir_ref if_one = ir_IF(ir_EQ(la, ir_CONST_I64(1)));
                                        ir_IF_TRUE(if_one);
                                        {
                                            ir_ref ba = ir_LOAD_U8(pva);
                                            ir_ref bb = ir_LOAD_U8(pvb);
                                            vals[3] = is_eq ? ir_EQ(ba, bb) : ir_NE(ba, bb);
                                            ends[3] = ir_END();
                                        }
                                        ir_IF_FALSE(if_one);
                                    }
                                }
                            }
                        }
                        {
                            ir_ref slow_starts[2];
                            ir_ref ok, if_fail, cmp_v;
                            slow_starts[0] = ir_END();
                            ir_IF_FALSE_cold(if_pv);
                            slow_starts[1] = ir_END();
                            ir_MERGE_2(slow_starts[0], slow_starts[1]);
#ifdef MULTIPLICITY
                            ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                           thx_ref, a, b, tmp_iv_slot);
#else
                            ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                           a, b, tmp_iv_slot);
#endif
                            if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                            ir_IF_TRUE_cold(if_fail);
                            ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                                 has_locals, old_comppad_slot, old_curpad_slot,
                                                 old_depth_slot, bdepth, cur_shifts, reg,
                                                 deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                                 stk, sp, mark_base, mark_sp, out_ret_ref);
                            ir_IF_FALSE(if_fail);
                            cmp_v   = ir_LOAD_I64(tmp_iv_slot);
                            vals[4] = is_eq ? ir_EQ(cmp_v, ir_CONST_I64(0))
                                            : ir_NE(cmp_v, ir_CONST_I64(0));
                            ends[4] = ir_END();
                        }
                        ir_MERGE_N(5, ends);
                        res_b = ir_PHI_N(IR_BOOL, 5, vals);
                    }
                }
                else {
                    ir_ref ok, if_fail, cmp_v;
#ifdef MULTIPLICITY
                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                   thx_ref, a, b, tmp_iv_slot);
#else
                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                   a, b, tmp_iv_slot);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_fail);
                    cmp_v = ir_LOAD_I64(tmp_iv_slot);
                    switch (t) {
                    case OP_SLT: res_b = ir_LT(cmp_v, ir_CONST_I64(0)); break;
                    case OP_SLE: res_b = ir_LE(cmp_v, ir_CONST_I64(0)); break;
                    case OP_SGT: res_b = ir_GT(cmp_v, ir_CONST_I64(0)); break;
                    default:     res_b = ir_GE(cmp_v, ir_CONST_I64(0)); break;
                    }
                }
                sp -= 2;
                stk[sp].ref        = res_b;
                stk[sp].type       = JT_BOOL;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_GT: case OP_LT: case OP_GE:
            case OP_LE: case OP_EQ: case OP_NE: {
                SsubVal lhs_v, rhs_v;
                ir_ref res_b;
                SsubSvFailCtx fc;
                JitSvEmit se;
                if (sp < 2) goto compile_fail;
                lhs_v = stk[sp - 2];
                rhs_v = stk[sp - 1];
                fc.thx_ref          = thx_ref;
                fc.cv_ref           = cv_ref;
                fc.deopt_op         = op;
                fc.deopt_cop        = cur_cop;
                fc.has_locals       = has_locals;
                fc.old_comppad_slot = old_comppad_slot;
                fc.old_curpad_slot  = old_curpad_slot;
                fc.old_depth_slot   = old_depth_slot;
                fc.bdepth           = bdepth;
                fc.prologue_shifted = cur_shifts;
                fc.reg              = reg;
                fc.deopt_val_buf    = deopt_val_buf;
                fc.deopt_type_buf   = deopt_type_buf;
                fc.deopt_mark_buf   = deopt_mark_buf;
                fc.stk              = stk;
                fc.sp               = sp;
                fc.mark_base        = mark_base;
                fc.mark_sp          = mark_sp;
                fc.out_ret_ref      = out_ret_ref;
                se.ctx              = ctx;
                se.thx_ref          = thx_ref;
                se.emit_fail        = ssub_sv_fail;
                se.fail_ctx         = &fc;
                if (lhs_v.type == JT_F64 || rhs_v.type == JT_F64) {
                    ir_ref fa = ssub_unbox_f64(&se, &lhs_v);
                    ir_ref fb = ssub_unbox_f64(&se, &rhs_v);
                    if (fa == IR_UNUSED || fb == IR_UNUSED) goto compile_fail;
                    switch (t) {
                    case OP_GT: res_b = ir_GT(fa, fb); break;
                    case OP_LT: res_b = ir_LT(fa, fb); break;
                    case OP_GE: res_b = ir_GE(fa, fb); break;
                    case OP_LE: res_b = ir_LE(fa, fb); break;
                    case OP_EQ: res_b = ir_EQ(fa, fb); break;
                    default:    res_b = ir_NE(fa, fb); break;
                    }
                }
                else if (lhs_v.type == JT_I64 && rhs_v.type == JT_I64) {
                    ir_ref lv = lhs_v.ref, rv = rhs_v.ref;
                    switch (t) {
                    case OP_GT: res_b = ir_GT(lv, rv); break;
                    case OP_LT: res_b = ir_LT(lv, rv); break;
                    case OP_GE: res_b = ir_GE(lv, rv); break;
                    case OP_LE: res_b = ir_LE(lv, rv); break;
                    case OP_EQ: res_b = ir_EQ(lv, rv); break;
                    default:    res_b = ir_NE(lv, rv); break;
                    }
                }
                else if ((lhs_v.type == JT_I64 || lhs_v.type == JT_SV)
                         && (rhs_v.type == JT_I64 || rhs_v.type == JT_SV)) {
                    /* Try fast 64-bit IV comparison; fall back to F64 if either SV is NV. */
                    ir_ref ok_l = ir_CONST_BOOL(1), ok_r = ir_CONST_BOOL(1);
                    ir_ref lv_iv = IR_UNUSED, rv_iv = IR_UNUSED;
                    ir_ref ends[2], vals[2];
                    ir_ref if_iv;
                    if (lhs_v.type == JT_SV) {
#ifdef MULTIPLICITY
                        ok_l = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                         thx_ref, lhs_v.ref, tmp_iv_slot);
#else
                        ok_l = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                         lhs_v.ref, tmp_iv_slot);
#endif
                        lv_iv = ir_LOAD_I64(tmp_iv_slot);
                    }
                    else {
                        lv_iv = lhs_v.ref;
                    }
                    if (rhs_v.type == JT_SV) {
#ifdef MULTIPLICITY
                        ok_r = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                         thx_ref, rhs_v.ref, tmp_iv_slot);
#else
                        ok_r = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                         rhs_v.ref, tmp_iv_slot);
#endif
                        rv_iv = ir_LOAD_I64(tmp_iv_slot);
                    }
                    else {
                        rv_iv = rhs_v.ref;
                    }
                    if_iv = ir_IF(ir_AND_B(ok_l, ok_r));
                    ir_IF_TRUE(if_iv);
                    switch (t) {
                    case OP_GT: vals[0] = ir_GT(lv_iv, rv_iv); break;
                    case OP_LT: vals[0] = ir_LT(lv_iv, rv_iv); break;
                    case OP_GE: vals[0] = ir_GE(lv_iv, rv_iv); break;
                    case OP_LE: vals[0] = ir_LE(lv_iv, rv_iv); break;
                    case OP_EQ: vals[0] = ir_EQ(lv_iv, rv_iv); break;
                    default:    vals[0] = ir_NE(lv_iv, rv_iv); break;
                    }
                    ends[0] = ir_END();
                    ir_IF_FALSE_cold(if_iv);
                    {
                        ir_ref fa = ssub_unbox_f64(&se, &lhs_v);
                        ir_ref fb = ssub_unbox_f64(&se, &rhs_v);
                        switch (t) {
                        case OP_GT: vals[1] = ir_GT(fa, fb); break;
                        case OP_LT: vals[1] = ir_LT(fa, fb); break;
                        case OP_GE: vals[1] = ir_GE(fa, fb); break;
                        case OP_LE: vals[1] = ir_LE(fa, fb); break;
                        case OP_EQ: vals[1] = ir_EQ(fa, fb); break;
                        default:    vals[1] = ir_NE(fa, fb); break;
                        }
                        ends[1] = ir_END();
                    }
                    ir_MERGE_2(ends[0], ends[1]);
                    res_b = ir_PHI_2(IR_BOOL, vals[0], vals[1]);
                }
                else {
                    goto compile_fail;
                }
                sp -= 2;
                stk[sp].ref        = res_b;
                stk[sp].type       = JT_BOOL;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_scratch = FALSE;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_PREINC: case OP_PREDEC:
            case OP_POSTINC: case OP_POSTDEC: {
                IV delta = (t == OP_PREINC || t == OP_POSTINC) ? 1 : -1;
                bool is_post = (t == OP_POSTINC || t == OP_POSTDEC) ? TRUE : FALSE;
                ir_ref ok, if_fail;
                if (sp < 1 || !stk[sp - 1].is_lval || stk[sp - 1].type != JT_SV) {
                    goto compile_fail;
                }
                {
                    ir_ref ca[5];
                    U32 n = 0;
#ifdef MULTIPLICITY
                    ca[n++] = thx_ref;
#endif
                    ca[n++] = stk[sp - 1].ref;
                    ca[n++] = ir_CONST_I64((int64_t)delta);
                    ca[n++] = ir_CONST_BOOL(is_post ? 1 : 0);
                    ca[n++] = tmp_iv_slot;
                    ok = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(jit_sv_inc_dec_iv), n, ca);
                }
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_fail);
                if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                    stk[sp - 1].ref        = ir_LOAD_I64(tmp_iv_slot);
                    stk[sp - 1].type       = JT_I64;
                    stk[sp - 1].is_lval    = FALSE;
                    stk[sp - 1].is_scratch = FALSE;
                }
                else {
                    sp--;
                }
                op = op->op_next;
                break;
            }

            case OP_BIT_AND:
            case OP_BIT_OR:
            case OP_BIT_XOR:
            case OP_NBIT_AND:
            case OP_NBIT_OR:
            case OP_NBIT_XOR: {
                bool legacy_str_chk = (t == OP_BIT_AND || t == OP_BIT_OR || t == OP_BIT_XOR)
                                    ? TRUE : FALSE;
                ir_ref lv, rv, if_neg, res;
                if (sp < 2) goto compile_fail;
                if (stk[sp - 2].type == JT_I64) {
                    lv = stk[sp - 2].ref;
                }
                else if (stk[sp - 2].type == JT_SV) {
                    ir_ref ok, if_fail;
                    if (legacy_str_chk) {
                        ir_ref lf = ir_LOAD_U32(ir_ADD_OFFSET(stk[sp - 2].ref,
                                                (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref if_pok = ir_IF(ir_NE(ir_AND_U32(lf, ir_CONST_U32(SVf_POK)),
                                                    ir_CONST_U32(0)));
                        ir_IF_TRUE_cold(if_pok);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_pok);
                    }
#ifdef MULTIPLICITY
                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                   thx_ref, stk[sp - 2].ref, tmp_iv_slot);
#else
                    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                   stk[sp - 2].ref, tmp_iv_slot);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_fail);
                    lv = ir_LOAD_I64(tmp_iv_slot);
                }
                else {
                    goto compile_fail;
                }
                if (stk[sp - 1].type == JT_I64) {
                    rv = stk[sp - 1].ref;
                }
                else if (stk[sp - 1].type == JT_SV) {
                    ir_ref ok, if_fail;
                    if (legacy_str_chk) {
                        ir_ref rf = ir_LOAD_U32(ir_ADD_OFFSET(stk[sp - 1].ref,
                                                (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref if_pok = ir_IF(ir_NE(ir_AND_U32(rf, ir_CONST_U32(SVf_POK)),
                                                    ir_CONST_U32(0)));
                        ir_IF_TRUE_cold(if_pok);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_pok);
                    }
#ifdef MULTIPLICITY
                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                   thx_ref, stk[sp - 1].ref, tmp_iv_slot);
#else
                    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                   stk[sp - 1].ref, tmp_iv_slot);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_fail);
                    rv = ir_LOAD_I64(tmp_iv_slot);
                }
                else {
                    goto compile_fail;
                }
                /* Guard non-negative operands for exact Perl unsigned bitwise semantics */
                if_neg = ir_IF(ir_LT(ir_OR_I64(lv, rv), ir_CONST_I64(0)));
                ir_IF_TRUE_cold(if_neg);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_neg);
                res = (t == OP_BIT_AND || t == OP_NBIT_AND) ? ir_AND_I64(lv, rv)
                    : (t == OP_BIT_OR  || t == OP_NBIT_OR)  ? ir_OR_I64(lv, rv)
                    : ir_XOR_I64(lv, rv);
                sp -= 2;
                if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                    stk[sp].ref        = res;
                    stk[sp].type       = JT_I64;
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_outer   = FALSE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = 0;
                    stk[sp].outer_sv   = NULL;
                    sp++;
                }
                op = op->op_next;
                break;
            }

            case OP_ADD:
            case OP_SUBTRACT:
            case OP_MULTIPLY: {
                if (op->op_flags & OPf_STACKED) {
                    ir_ref rv, ok, if_fail;
                    if (t != OP_ADD || sp < 2 || !stk[sp - 2].is_lval
                        || stk[sp - 2].type != JT_SV) {
                        goto compile_fail;
                    }
                    if (stk[sp - 1].type == JT_I64) {
                        rv = stk[sp - 1].ref;
                    }
                    else if (stk[sp - 1].type == JT_SV) {
                        ir_ref uok, ufail;
#ifdef MULTIPLICITY
                        uok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                        thx_ref, stk[sp - 1].ref, tmp_iv_slot);
#else
                        uok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                        stk[sp - 1].ref, tmp_iv_slot);
#endif
                        ufail = ir_IF(ir_EQ(uok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(ufail);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(ufail);
                        rv = ir_LOAD_I64(tmp_iv_slot);
                    }
                    else {
                        goto compile_fail;
                    }
#ifdef MULTIPLICITY
                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_add_iv_inplace),
                                   thx_ref, stk[sp - 2].ref, rv);
#else
                    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_add_iv_inplace),
                                   stk[sp - 2].ref, rv);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_fail);
                    if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                    sp -= 2;
                    if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                        stk[sp].ref        = stk[sp].ref;
                        stk[sp].type       = JT_SV;
                        stk[sp].is_lval    = FALSE;
                        stk[sp].is_scratch = FALSE;
                        stk[sp].is_const   = FALSE;
                        stk[sp].outer_sv   = NULL;
                        sp++;
                    }
                }
                else if (sp >= 2 && (stk[sp - 2].type == JT_F64 || stk[sp - 1].type == JT_F64)) {
                    SsubSvFailCtx fc;
                    JitSvEmit se;
                    ir_ref fa, fb, fres;
                    fc.thx_ref          = thx_ref;
                    fc.cv_ref           = cv_ref;
                    fc.deopt_op         = op;
                    fc.deopt_cop        = cur_cop;
                    fc.has_locals       = has_locals;
                    fc.old_comppad_slot = old_comppad_slot;
                    fc.old_curpad_slot  = old_curpad_slot;
                    fc.old_depth_slot   = old_depth_slot;
                    fc.bdepth           = bdepth;
                    fc.prologue_shifted = cur_shifts;
                    fc.reg              = reg;
                    fc.deopt_val_buf    = deopt_val_buf;
                    fc.deopt_type_buf   = deopt_type_buf;
                    fc.deopt_mark_buf   = deopt_mark_buf;
                    fc.stk              = stk;
                    fc.sp               = sp;
                    fc.mark_base        = mark_base;
                    fc.mark_sp          = mark_sp;
                    fc.out_ret_ref      = out_ret_ref;
                    se.ctx              = ctx;
                    se.thx_ref          = thx_ref;
                    se.emit_fail        = ssub_sv_fail;
                    se.fail_ctx         = &fc;
                    fa = ssub_unbox_f64(&se, &stk[sp - 2]);
                    fb = ssub_unbox_f64(&se, &stk[sp - 1]);
                    if (fa == IR_UNUSED || fb == IR_UNUSED) goto compile_fail;
                    fres = (t == OP_ADD) ? ir_ADD_D(fa, fb)
                         : ((t == OP_SUBTRACT) ? ir_SUB_D(fa, fb)
                                               : ir_MUL_D(fa, fb));
                    sp -= 2;
                    stk[sp].ref        = fres;
                    stk[sp].type       = JT_F64;
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_scratch = FALSE;
                    sp++;
                }
                else {
                    ir_ref lv, rv, ovf, if_ovf, res;
                    if (sp < 2) goto compile_fail;
                    if (stk[sp - 2].type == JT_I64) {
                        lv = stk[sp - 2].ref;
                    }
                    else if (stk[sp - 2].type == JT_SV) {
                        ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                        ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                       thx_ref, stk[sp - 2].ref, tmp_iv_slot);
#else
                        ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                       stk[sp - 2].ref, tmp_iv_slot);
#endif
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_fail);
                        lv = ir_LOAD_I64(tmp_iv_slot);
                    }
                    else {
                        goto compile_fail;
                    }
                    if (stk[sp - 1].type == JT_I64) {
                        rv = stk[sp - 1].ref;
                    }
                    else if (stk[sp - 1].type == JT_SV) {
                        ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                        ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                       thx_ref, stk[sp - 1].ref, tmp_iv_slot);
#else
                        ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                       stk[sp - 1].ref, tmp_iv_slot);
#endif
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_fail);
                        rv = ir_LOAD_I64(tmp_iv_slot);
                    }
                    else {
                        goto compile_fail;
                    }
                    res = (t == OP_ADD) ? ir_ADD_OV_I64(lv, rv)
                        : ((t == OP_SUBTRACT) ? ir_SUB_OV_I64(lv, rv)
                                              : ir_MUL_OV_I64(lv, rv));
                    ovf = ir_OVERFLOW(res);
                    if_ovf = ir_IF(ovf);
                    ir_IF_TRUE_cold(if_ovf);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_ovf);
                    sp -= 2;
                    stk[sp].ref        = res;
                    stk[sp].type       = JT_I64;
                    stk[sp].is_lval    = FALSE;
                    stk[sp].is_scratch = FALSE;
                    sp++;
                }
                op = op->op_next;
                break;
            }

            case OP_DIVIDE:
            case OP_POW: {
                SsubSvFailCtx fc;
                JitSvEmit se;
                ir_ref fa, fb, fres;
                if (sp < 2) goto compile_fail;
                fc.thx_ref          = thx_ref;
                fc.cv_ref           = cv_ref;
                fc.deopt_op         = op;
                fc.deopt_cop        = cur_cop;
                fc.has_locals       = has_locals;
                fc.old_comppad_slot = old_comppad_slot;
                fc.old_curpad_slot  = old_curpad_slot;
                fc.old_depth_slot   = old_depth_slot;
                fc.bdepth           = bdepth;
                fc.prologue_shifted = cur_shifts;
                fc.reg              = reg;
                fc.deopt_val_buf    = deopt_val_buf;
                fc.deopt_type_buf   = deopt_type_buf;
                fc.deopt_mark_buf   = deopt_mark_buf;
                fc.stk              = stk;
                fc.sp               = sp;
                fc.mark_base        = mark_base;
                fc.mark_sp          = mark_sp;
                fc.out_ret_ref      = out_ret_ref;
                se.ctx              = ctx;
                se.thx_ref          = thx_ref;
                se.emit_fail        = ssub_sv_fail;
                se.fail_ctx         = &fc;
                fa = ssub_unbox_f64(&se, &stk[sp - 2]);
                fb = ssub_unbox_f64(&se, &stk[sp - 1]);
                if (fa == IR_UNUSED || fb == IR_UNUSED) goto compile_fail;
                if (t == OP_DIVIDE) {
                    ir_ref if_z = ir_IF(ir_EQ(fb, ir_CONST_DOUBLE(0.0)));
                    ir_IF_TRUE_cold(if_z);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_z);
                    fres = ir_DIV_D(fa, fb);
                }
                else {
                    if (IR_IS_CONST_REF(fb) && ctx->ir_base[fb].val.d == 2.0) {
                        fres = ir_MUL_D(fa, fa);
                    }
                    else {
                        fres = ir_CALL_2(IR_DOUBLE, ir_CONST_ADDR(pow), fa, fb);
                    }
                }
                sp -= 2;
                stk[sp].ref        = fres;
                stk[sp].type       = JT_F64;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = FALSE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = NULL;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_SQRT: {
                SsubSvFailCtx fc;
                JitSvEmit se;
                ir_ref fa, if_bad;
                if (sp < 1) goto compile_fail;
                fc.thx_ref          = thx_ref;
                fc.cv_ref           = cv_ref;
                fc.deopt_op         = op;
                fc.deopt_cop        = cur_cop;
                fc.has_locals       = has_locals;
                fc.old_comppad_slot = old_comppad_slot;
                fc.old_curpad_slot  = old_curpad_slot;
                fc.old_depth_slot   = old_depth_slot;
                fc.bdepth           = bdepth;
                fc.prologue_shifted = cur_shifts;
                fc.reg              = reg;
                fc.deopt_val_buf    = deopt_val_buf;
                fc.deopt_type_buf   = deopt_type_buf;
                fc.deopt_mark_buf   = deopt_mark_buf;
                fc.stk              = stk;
                fc.sp               = sp;
                fc.mark_base        = mark_base;
                fc.mark_sp          = mark_sp;
                fc.out_ret_ref      = out_ret_ref;
                se.ctx              = ctx;
                se.thx_ref          = thx_ref;
                se.emit_fail        = ssub_sv_fail;
                se.fail_ctx         = &fc;
                fa = ssub_unbox_f64(&se, &stk[sp - 1]);
                if (fa == IR_UNUSED) goto compile_fail;
                if_bad = ir_IF(ir_EQ(ir_GE(fa, ir_CONST_DOUBLE(0.0)), ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_bad);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_bad);
                stk[sp - 1].ref        = ir_CALL_1(IR_DOUBLE, ir_CONST_ADDR(sqrt), fa);
                stk[sp - 1].type       = JT_F64;
                stk[sp - 1].is_lval    = FALSE;
                stk[sp - 1].is_outer   = FALSE;
                stk[sp - 1].is_scratch = FALSE;
                stk[sp - 1].is_const   = FALSE;
                stk[sp - 1].padix      = 0;
                stk[sp - 1].outer_sv   = NULL;
                op = op->op_next;
                break;
            }

            case OP_NEGATE: {
                if (sp < 1) goto compile_fail;
                if (stk[sp - 1].type == JT_F64) {
                    stk[sp - 1].ref  = ir_NEG_D(stk[sp - 1].ref);
                    stk[sp - 1].type = JT_F64;
                }
                else if (stk[sp - 1].type == JT_I64 || stk[sp - 1].type == JT_SV) {
                    ir_ref iv_v, res, if_ovf;
                    if (stk[sp - 1].type == JT_I64) {
                        iv_v = stk[sp - 1].ref;
                    }
                    else {
                        ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                        ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                       thx_ref, stk[sp - 1].ref, tmp_iv_slot);
#else
                        ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                       stk[sp - 1].ref, tmp_iv_slot);
#endif
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_fail);
                        iv_v = ir_LOAD_I64(tmp_iv_slot);
                    }
                    res = ir_SUB_OV_I64(ir_CONST_I64(0), iv_v);
                    if_ovf = ir_IF(ir_OVERFLOW(res));
                    ir_IF_TRUE_cold(if_ovf);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_ovf);
                    stk[sp - 1].ref  = res;
                    stk[sp - 1].type = JT_I64;
                }
                else {
                    goto compile_fail;
                }
                stk[sp - 1].is_lval    = FALSE;
                stk[sp - 1].is_outer   = FALSE;
                stk[sp - 1].is_scratch = FALSE;
                stk[sp - 1].is_const   = FALSE;
                stk[sp - 1].padix      = 0;
                stk[sp - 1].outer_sv   = NULL;
                op = op->op_next;
                break;
            }

            case OP_SUBSTR: {
                I32 sidx = ssub_find_substr(&sc, op);
                ir_ref off_v, len_v, ok, if_fail;
                if (sidx < 0 || sp < 3 || stk[sp - 3].type != JT_SV) goto compile_fail;
                if (stk[sp - 2].type == JT_I64) {
                    off_v = stk[sp - 2].ref;
                }
                else if (stk[sp - 2].type == JT_SV) {
                    ir_ref uok, ufail;
#ifdef MULTIPLICITY
                    uok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                    thx_ref, stk[sp - 2].ref, tmp_iv_slot);
#else
                    uok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_unbox_iv_opt),
                                    stk[sp - 2].ref, tmp_iv_slot);
#endif
                    ufail = ir_IF(ir_EQ(uok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(ufail);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(ufail);
                    off_v = ir_LOAD_I64(tmp_iv_slot);
                }
                else {
                    goto compile_fail;
                }
                if (stk[sp - 1].type != JT_I64) goto compile_fail;
                len_v = stk[sp - 1].ref;
                {
                    OP *st_op = NULL;
                    PADOFFSET dst_targ = 0;
                    ir_ref targ_ref = ir_CONST_ADDR(substr_scratches[sidx]);
                    ir_ref ca[7];
                    U32 n = 0;
                    if (op->op_next && op->op_next->op_type == OP_PADSV_STORE
                        && ssub_find_block(&sc, op->op_next) < 0) {
                        st_op    = op->op_next;
                        dst_targ = st_op->op_targ;
                    }
                    else if (op->op_next && op->op_next->op_type == OP_PADSV
                             && (op->op_next->op_flags & OPf_MOD)
                             && !(op->op_next->op_private & OPpLVAL_INTRO)
                             && op->op_next->op_next
                             && op->op_next->op_next->op_type == OP_SASSIGN
                             && !(op->op_next->op_next->op_private & OPpASSIGN_BACKWARDS)
                             && ssub_find_block(&sc, op->op_next) < 0
                             && ssub_find_block(&sc, op->op_next->op_next) < 0) {
                        dst_targ = op->op_next->op_targ;
                        st_op    = op->op_next->op_next;
                    }
                    if (st_op) {
                        targ_ref = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref,
                                                    dst_targ, '$');
                    }
#ifdef MULTIPLICITY
                    ca[n++] = thx_ref;
#endif
                    ca[n++] = stk[sp - 3].ref;
                    ca[n++] = off_v;
                    ca[n++] = len_v;
                    ca[n++] = ir_CONST_BOOL(1);
                    ca[n++] = targ_ref;
                    ca[n++] = tmp_sv_slot;
                    ok = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(jit_sv_substr), n, ca);
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_fail);
                    if (st_op) {
                        if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                        sp -= 3;
                        if ((st_op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                            stk[sp].ref        = targ_ref;
                            stk[sp].type       = JT_SV;
                            stk[sp].is_lval    = FALSE;
                            stk[sp].is_outer   = FALSE;
                            stk[sp].is_scratch = FALSE;
                            stk[sp].is_const   = FALSE;
                            stk[sp].padix      = 0;
                            stk[sp].outer_sv   = NULL;
                            sp++;
                        }
                        op = st_op->op_next;
                        break;
                    }
                }
                sp -= 3;
                stk[sp].ref        = ir_LOAD_A(tmp_sv_slot);
                stk[sp].type       = JT_SV;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_outer   = FALSE;
                stk[sp].is_scratch = TRUE;
                stk[sp].is_const   = FALSE;
                stk[sp].padix      = 0;
                stk[sp].outer_sv   = NULL;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_MATCH: {
                I32 cc_idx = ssub_find_cclass(&sc, op);
                ir_ref subj, ok, if_fail;
                if (cc_idx < 0 || sp >= SSUB_MAX_STACK) goto compile_fail;
                subj = ssub_emit_pad_sv(ctx, &sc, is_cloned, curpad_ref, op->op_targ, '$');
#ifdef MULTIPLICITY
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_match_cclass_scan),
                               thx_ref, subj, ir_CONST_ADDR(&reg->cclass_specs[cc_idx]),
                               tmp_iv_slot);
#else
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_match_cclass_scan),
                               subj, ir_CONST_ADDR(&reg->cclass_specs[cc_idx]),
                               tmp_iv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_fail);
                stk[sp].ref        = ir_NE(ir_LOAD_I64(tmp_iv_slot), ir_CONST_I64(0));
                stk[sp].type       = JT_BOOL;
                stk[sp].is_lval    = FALSE;
                stk[sp].is_scratch = FALSE;
                sp++;
                op = op->op_next;
                break;
            }

            case OP_AND:
            case OP_OR:
            case OP_DOR:
            case OP_COND_EXPR: {
                SsubVal cond_v;
                ir_ref bval, if_c;
                U16 bo = bb->succ[0];
                U16 bn = bb->succ[1];
                bool non_void_sc = ((t == OP_AND || t == OP_OR || t == OP_DOR)
                                    && (op->op_flags & OPf_WANT) != OPf_WANT_VOID);
                bool keep_sc_val = (non_void_sc
                                    && ssub_op_consumes_in_val(sc.blocks[bn].leader_op));
                if (sp != 1 || bb->num_succs != 2) goto compile_fail;
                if (mark_sp != 0 && (sc.blocks[bo].is_cold || sc.blocks[bn].is_cold)) {
                    goto compile_fail;
                }
                if (non_void_sc && !keep_sc_val && sc.blocks[bn].is_cold
                    && !ssub_op_is_void_boundary(sc.blocks[bn].leader_op)) {
                    goto compile_fail;
                }
                cond_v = stk[--sp];
                if (keep_sc_val && (cond_v.type == JT_I64 || cond_v.type == JT_F64)) {
                    goto compile_fail;
                }
                if (t == OP_DOR) {
                    if (cond_v.type == JT_BOOL || cond_v.type == JT_I64 || cond_v.type == JT_F64) {
                        bval = ir_CONST_BOOL(1);
                    }
                    else {
                        ir_ref dr, if_mag;
#ifdef MULTIPLICITY
                        dr = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_sv_is_defined),
                                       thx_ref, cond_v.ref);
#else
                        dr = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_sv_is_defined),
                                       cond_v.ref);
#endif
                        if_mag = ir_IF(ir_LT(dr, ir_CONST_I32(0)));
                        ir_IF_TRUE_cold(if_mag);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp + 1, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_mag);
                        bval = ir_NE(dr, ir_CONST_I32(0));
                    }
                }
                else if (cond_v.type == JT_BOOL) {
                    bval = cond_v.ref;
                }
                else if (cond_v.type == JT_I64) {
                    bval = ir_NE(cond_v.ref, ir_CONST_I64(0));
                }
                else if (cond_v.type == JT_F64) {
                    bval = ir_NE(cond_v.ref, ir_CONST_DOUBLE(0.0));
                }
                else {
                    ir_ref tr, if_mag;
#ifdef MULTIPLICITY
                    tr = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_sv_is_truthy),
                                   thx_ref, cond_v.ref);
#else
                    tr = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_sv_is_truthy),
                                   cond_v.ref);
#endif
                    if_mag = ir_IF(ir_LT(tr, ir_CONST_I32(0)));
                    ir_IF_TRUE_cold(if_mag);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, cur_shifts, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp + 1, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_mag);
                    bval = ir_NE(tr, ir_CONST_I32(0));
                }
                if (!ssub_propagate_bdepth(&sc.blocks[bo], bdepth)
                    || !ssub_propagate_bdepth(&sc.blocks[bn], bdepth)
                    || !ssub_propagate_shifts(&sc.blocks[bo], cur_shifts)
                    || !ssub_propagate_shifts(&sc.blocks[bn], cur_shifts)
                    || !ssub_propagate_marks(&sc.blocks[bo], mark_base, mark_sp)
                    || !ssub_propagate_marks(&sc.blocks[bn], mark_base, mark_sp)) {
                    goto compile_fail;
                }
                sc.blocks[bo].in_cop = cur_cop;
                sc.blocks[bn].in_cop = cur_cop;
                if (keep_sc_val) {
                    sc.blocks[bn].has_in_val     = TRUE;
                    sc.blocks[bn].in_val_is_lval = FALSE;
                    sc.blocks[bn].in_val_type    = (cond_v.type == JT_SV) ? JT_SV : JT_BOOL;
                }
                if_c = ir_IF(bval);
                if (t == OP_AND || t == OP_COND_EXPR) {
                    /* TRUE -> bo (op_other), FALSE -> bn (op_next) */
                    ir_IF_TRUE(if_c);
                    bb->out_branch_end[0] = ir_END();
                    ir_IF_FALSE(if_c);
                    if (keep_sc_val) {
                        bb->out_branch_val[1]      = (cond_v.type == JT_SV) ? cond_v.ref : ir_CONST_BOOL(0);
                        bb->out_branch_val_type[1] = (cond_v.type == JT_SV) ? JT_SV : JT_BOOL;
                    }
                    bb->out_branch_end[1] = ir_END();
                }
                else {
                    /* OP_OR / OP_DOR: TRUE -> bn (op_next, short-circuit!), FALSE -> bo (op_other) */
                    ir_IF_TRUE(if_c);
                    if (keep_sc_val) {
                        bb->out_branch_val[1]      = (cond_v.type == JT_SV) ? cond_v.ref : ir_CONST_BOOL(1);
                        bb->out_branch_val_type[1] = (cond_v.type == JT_SV) ? JT_SV : JT_BOOL;
                    }
                    bb->out_branch_end[1] = ir_END();
                    ir_IF_FALSE(if_c);
                    bb->out_branch_end[0] = ir_END();
                }
                terminated = TRUE;
                break;
            }

            case OP_DORASSIGN:
            case OP_ORASSIGN: {
                SsubVal lhs_v;
                ir_ref test_r, if_mag, bval, if_c;
                U16 bo = bb->succ[0];
                U16 bn = bb->succ[1];
                bool non_void_sc = ((op->op_flags & OPf_WANT) != OPf_WANT_VOID);
                bool keep_sc_val = (non_void_sc
                                    && ssub_op_consumes_in_val(sc.blocks[bn].leader_op));
                if (sp != 1 || !stk[0].is_lval || stk[0].type != JT_SV
                    || bb->num_succs != 2 || sc.blocks[bo].is_cold) {
                    goto compile_fail;
                }
                if (mark_sp != 0 && sc.blocks[bn].is_cold) {
                    goto compile_fail;
                }
                if (non_void_sc && !keep_sc_val && sc.blocks[bn].is_cold
                    && !ssub_op_is_void_boundary(sc.blocks[bn].leader_op)) {
                    goto compile_fail;
                }
                lhs_v = stk[0];
                if (t == OP_DORASSIGN) {
#ifdef MULTIPLICITY
                    test_r = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_sv_is_defined),
                                       thx_ref, lhs_v.ref);
#else
                    test_r = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_sv_is_defined),
                                       lhs_v.ref);
#endif
                }
                else {
#ifdef MULTIPLICITY
                    test_r = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_sv_is_truthy),
                                       thx_ref, lhs_v.ref);
#else
                    test_r = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_sv_is_truthy),
                                       lhs_v.ref);
#endif
                }
                if_mag = ir_IF(ir_LT(test_r, ir_CONST_I32(0)));
                ir_IF_TRUE_cold(if_mag);
                ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, cur_shifts, reg,
                                     deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                     stk, sp, mark_base, mark_sp, out_ret_ref);
                ir_IF_FALSE(if_mag);
                bval = ir_NE(test_r, ir_CONST_I32(0));
                if (!ssub_propagate_bdepth(&sc.blocks[bo], bdepth)
                    || !ssub_propagate_bdepth(&sc.blocks[bn], bdepth)
                    || !ssub_propagate_shifts(&sc.blocks[bo], cur_shifts)
                    || !ssub_propagate_shifts(&sc.blocks[bn], cur_shifts)
                    || !ssub_propagate_marks(&sc.blocks[bo], mark_base, mark_sp)
                    || !ssub_propagate_marks(&sc.blocks[bn], mark_base, mark_sp)) {
                    goto compile_fail;
                }
                sc.blocks[bo].in_cop         = cur_cop;
                sc.blocks[bn].in_cop         = cur_cop;
                sc.blocks[bo].has_in_val     = TRUE;
                sc.blocks[bo].in_val_type    = JT_SV;
                sc.blocks[bo].in_val_is_lval = TRUE;
                if (keep_sc_val) {
                    sc.blocks[bn].has_in_val     = TRUE;
                    sc.blocks[bn].in_val_type    = JT_SV;
                    sc.blocks[bn].in_val_is_lval = FALSE;
                }
                if_c = ir_IF(bval);
                /* TRUE (already defined/truthy) -> bn (skip assignment) */
                ir_IF_TRUE(if_c);
                if (keep_sc_val) {
                    bb->out_branch_val[1]      = lhs_v.ref;
                    bb->out_branch_val_type[1] = JT_SV;
                }
                bb->out_branch_end[1] = ir_END();
                /* FALSE (undef/falsy) -> bo (keep lhs lval on stack for RHS + SASSIGN BKWARD) */
                ir_IF_FALSE(if_c);
                bb->out_branch_val[0]      = lhs_v.ref;
                bb->out_branch_val_type[0] = JT_SV;
                bb->out_branch_end[0]      = ir_END();
                terminated = TRUE;
                break;
            }

            case OP_PARAMTEST: {
                U8 pi = 255, k;
                U16 bo = bb->succ[0];
                U16 bn = bb->succ[1];
                ir_ref argc_u8, is_miss, take_def, if_c;
                if (sp != 0 || bb->num_succs != 2) goto compile_fail;
                for (k = 0; k < sc.num_params; k++) {
                    if (sc.param_padix[k] == op->op_targ) {
                        pi = k;
                        break;
                    }
                }
                if (pi == 255) goto compile_fail;
                if (!ssub_propagate_bdepth(&sc.blocks[bo], bdepth)
                    || !ssub_propagate_bdepth(&sc.blocks[bn], bdepth)
                    || !ssub_propagate_shifts(&sc.blocks[bo], cur_shifts)
                    || !ssub_propagate_shifts(&sc.blocks[bn], cur_shifts)
                    || !ssub_propagate_marks(&sc.blocks[bo], mark_base, mark_sp)
                    || !ssub_propagate_marks(&sc.blocks[bn], mark_base, mark_sp)) {
                    goto compile_fail;
                }
                sc.blocks[bo].in_cop = cur_cop;
                sc.blocks[bn].in_cop = cur_cop;
                argc_u8 = ir_LOAD_U8(ir_ADD_OFFSET(out_ret_ref,
                                (intptr_t)offsetof(JitStatefulRet, argc)));
                is_miss = ir_ULE(argc_u8, ir_CONST_U8(pi));
                if (op->op_private & (OPpARG_IF_UNDEF | OPpARG_IF_FALSE)) {
                    ir_ref if_m = ir_IF(is_miss);
                    ir_ref ends[2], vals[2];
                    ir_IF_TRUE(if_m);
                    vals[0] = ir_CONST_BOOL(1);
                    ends[0] = ir_END();
                    ir_IF_FALSE(if_m);
                    {
                        ir_ref psv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                        (intptr_t)(op->op_targ * sizeof(SV *))));
                        ir_ref tr, if_mag;
                        if (op->op_private & OPpARG_IF_UNDEF) {
#ifdef MULTIPLICITY
                            tr = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_sv_is_defined),
                                           thx_ref, psv);
#else
                            tr = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_sv_is_defined),
                                           psv);
#endif
                        }
                        else {
#ifdef MULTIPLICITY
                            tr = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_sv_is_truthy),
                                           thx_ref, psv);
#else
                            tr = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_sv_is_truthy),
                                           psv);
#endif
                        }
                        if_mag = ir_IF(ir_LT(tr, ir_CONST_I32(0)));
                        ir_IF_TRUE_cold(if_mag);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, cur_shifts, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, 0, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_mag);
                        vals[1] = ir_EQ(tr, ir_CONST_I32(0));
                        ends[1] = ir_END();
                    }
                    ir_MERGE_N(2, ends);
                    take_def = ir_PHI_N(IR_BOOL, 2, vals);
                }
                else {
                    take_def = is_miss;
                }
                if_c = ir_IF(take_def);
                /* TRUE (need default) -> bo (op_other), FALSE -> bn (op_next) */
                ir_IF_TRUE(if_c);
                bb->out_branch_end[0] = ir_END();
                ir_IF_FALSE(if_c);
                bb->out_branch_end[1] = ir_END();
                terminated = TRUE;
                break;
            }

            case OP_ENTERLOOP: {
                I32 lidx = ssub_find_enterloop(&sc, op);
                JitStatefulLoopSite *lsite;
                ir_ref rc;
                if (lidx < 0 || lidx >= (I32)reg->num_stateful_loop_sites) {
                    goto compile_fail;
                }
                lsite                   = &reg->stateful_loop_sites[lidx];
                lsite->cur_cop          = cur_cop;
                lsite->bdepth           = bdepth;
                lsite->prologue_shifted = cur_shifts;
                if (has_locals) {
                    ir_ref la[6];
                    U32 n = 0;
#ifdef MULTIPLICITY
                    la[n++] = thx_ref;
#endif
                    la[n++] = ir_CONST_ADDR(lsite);
                    la[n++] = ir_LOAD_A(old_comppad_slot);
                    la[n++] = ir_LOAD_A(old_curpad_slot);
                    la[n++] = ir_LOAD_I32(old_depth_slot);
                    la[n++] = out_ret_ref;
                    rc = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_stateful_run_loop), n, la);
                }
                else {
                    ir_ref la[3];
                    U32 n = 0;
#ifdef MULTIPLICITY
                    la[n++] = thx_ref;
#endif
                    la[n++] = ir_CONST_ADDR(lsite);
                    la[n++] = out_ret_ref;
                    rc = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_stateful_run_loop_nolocals), n, la);
                }
                ssub_emit_restore_curpm_if_needed(ctx, thx_ref, has_match, saved_curpm_slot);
                ir_RETURN(rc);
                terminated = TRUE;
                break;
            }

            case OP_RETURN:
            case OP_LEAVESUB: {
                int saved_mark_sp = mark_sp;
                int base = (t == OP_RETURN && mark_sp > 0) ? mark_base[--mark_sp] : 0;
                if (t == OP_RETURN && sp == base) {
                    /* Empty `return;` */
                    ssub_emit_leave_pad_if_needed(ctx, thx_ref, cv_ref, has_locals,
                                                  old_comppad_slot, old_curpad_slot,
                                                  old_depth_slot, reg,
                                                  has_match, saved_curpm_slot, TRUE);
                    ir_STORE(out_ret_ref, SSUB_PL_ADDR(thx_ref, sv_undef));
                    ir_RETURN(ir_CONST_I32(2));
                }
                else if (sp == base + 1 && (stk[sp - 1].type == JT_SV
                                            || stk[sp - 1].type == JT_I64
                                            || stk[sp - 1].type == JT_F64
                                            || stk[sp - 1].type == JT_BOOL)) {
                    ir_ref rsv;
                    if (stk[sp - 1].type == JT_I64) {
#ifdef MULTIPLICITY
                        rsv = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_iv),
                                        thx_ref, stk[sp - 1].ref);
#else
                        rsv = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_iv),
                                        stk[sp - 1].ref);
#endif
                    }
                    else if (stk[sp - 1].type == JT_F64) {
#ifdef MULTIPLICITY
                        rsv = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_nv),
                                        thx_ref, stk[sp - 1].ref);
#else
                        rsv = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_newmortal_nv),
                                        stk[sp - 1].ref);
#endif
                    }
                    else if (stk[sp - 1].type == JT_BOOL) {
                        rsv = ir_COND(IR_ADDR, stk[sp - 1].ref,
                                      SSUB_PL_ADDR(thx_ref, sv_yes),
                                      SSUB_PL_ADDR(thx_ref, sv_no));
                    }
                    else {
                        rsv = stk[sp - 1].ref;
                        if (has_locals || stk[sp - 1].is_scratch) {
                            ir_ref if_mag;
                            /* Mortalcopy BEFORE clearing local pad vars; deopt on get-magic */
#ifdef MULTIPLICITY
                            rsv = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_mortalcopy_nomagic),
                                            thx_ref, rsv);
#else
                            rsv = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_mortalcopy_nomagic),
                                            rsv);
#endif
                            if_mag = ir_IF(ir_EQ(rsv, ir_CONST_ADDR(NULL)));
                            ir_IF_TRUE_cold(if_mag);
                            ssub_emit_cold_deopt(ctx, thx_ref, cv_ref, op, cur_cop,
                                                 has_locals, old_comppad_slot, old_curpad_slot,
                                                 old_depth_slot, bdepth, cur_shifts, reg,
                                                 deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                                 stk, sp, mark_base, saved_mark_sp, out_ret_ref);
                            ir_IF_FALSE(if_mag);
                        }
                    }
                    ssub_emit_leave_pad_if_needed(ctx, thx_ref, cv_ref, has_locals,
                                                  old_comppad_slot, old_curpad_slot,
                                                  old_depth_slot, reg,
                                                  has_match, saved_curpm_slot, TRUE);
                    ir_STORE(out_ret_ref, rsv);
                    ir_RETURN(ir_CONST_I32(1));
                }
                else {
                    goto compile_fail;
                }
                terminated = TRUE;
                break;
            }

            default:
                goto compile_fail;
            }
        }
    }

    {
        char lbl[224];
        GV *cgv = (cv && !CvNAMED(cv)) ? CvGV(cv) : NULL;
        const char *sname = (cgv && isGV_with_GP(cgv)) ? GvNAME(cgv) : "__ANON__";
        HV *gst = (cgv && isGV_with_GP(cgv)) ? GvSTASH(cgv) : NULL;
        const char *pname = (gst && HvNAME_HEK(gst)) ? HvNAME_get(gst) : "";
        const COP *c0 = (CvSTART(cv) && CvSTART(cv)->op_type == OP_NEXTSTATE)
                        ? (const COP *)CvSTART(cv) : PL_curcop;
        snprintf(lbl, sizeof(lbl), "ssub:%s%s%s@%s:%ld",
                 pname, *pname ? "::" : "", sname ? sname : "__ANON__",
                 jit_cop_file(c0),
                 c0 ? (long)CopLINE(c0) : 0L);
        code_fn = jit_codegen_emit_ir(ctx, lbl);
    }
    ir_free(ctx);
    PL_curpad = saved_curpad;

    if (!code_fn) {
        jit_region_release(aTHX_ reg, TRUE);
        return NULL;
    }

    reg->sub_inner_fn = code_fn;
    reg->sub_alive    = 1;
    return reg;

compile_fail:
    {
        JitRejectInfo rej;
        const COP *c0 = (CvSTART(cv) && CvSTART(cv)->op_type == OP_NEXTSTATE)
                        ? (const COP *)CvSTART(cv) : PL_curcop;
        memset(&rej, 0, sizeof(rej));
        rej.stage  = "ssub";
        rej.reason = "ssub_lower";
        rej.bad_op = sc.first_op ? sc.first_op->op_type : OP_NULL;
        if (c0) {
            rej.file = CopFILE(c0);
            rej.line = (I32)CopLINE(c0);
        }
        jit_runtime_record_reject(aTHX_ &rej);
    }
    PL_curpad = saved_curpad;
    ir_free(ctx);
    jit_region_release(aTHX_ reg, TRUE);
    return NULL;
}

JitRegion *
jit_compile_stateful_sub(pTHX_ JitSubSlot *slot, CV *sample_cv)
{
    return jit_compile_stateful_sub_ex(aTHX_ slot, sample_cv, TRUE, NULL);
}

static JitPpFn
ssub_compile_top_wrapper(pTHX_ JitRegion *reg, CV *cv)
{
    ir_ctx ctx_s;
    ir_ctx *ctx = &ctx_s;
    ir_ref ret_op;
    void *fn;
    char lbl[224];
    GV *cgv = (cv && !CvNAMED(cv)) ? CvGV(cv) : NULL;
    const char *sname = (cgv && isGV_with_GP(cgv)) ? GvNAME(cgv) : "__ANON__";
    HV *gst = (cgv && isGV_with_GP(cgv)) ? GvSTASH(cgv) : NULL;
    const char *pname = (gst && HvNAME_HEK(gst)) ? HvNAME_get(gst) : "";

    ir_init(ctx, SSUB_IR_FLAGS, 16, 64);
    ctx->mflags   = jit_codegen_cpu_mflags();
    ctx->ret_type = IR_ADDR;
    ir_START();
#ifdef MULTIPLICITY
    {
        ir_ref thx_ref = ir_PARAM(IR_ADDR, "my_perl", 1);
        ret_op = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_stateful_top_dispatch),
                           thx_ref, ir_CONST_ADDR(reg));
    }
#else
    ret_op = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_stateful_top_dispatch),
                       ir_CONST_ADDR(reg));
#endif
    ir_RETURN(ret_op);

    snprintf(lbl, sizeof(lbl), "ssub_top:%s%s%s@%s:%ld",
             pname, *pname ? "::" : "", sname ? sname : "__ANON__",
             jit_cop_file(PL_curcop),
             PL_curcop ? (long)CopLINE(PL_curcop) : 0L);
    fn = jit_codegen_emit_ir(ctx, lbl);
    ir_free(ctx);
    return (JitPpFn)fn;
}

JitRegion *
jit_compile_stateful_sub_entry(pTHX_ JitEntry *entry)
{
    PERL_CONTEXT *cx;
    CV *cv;
    JitSubSlot *slot;
    JitRegion *reg, *attached;
    JitPpFn wrap_fn;

    if (!entry || !entry->entry_op || cxstack_ix < 0) {
        return NULL;
    }
    cx = CX_CUR();
    if (CxTYPE(cx) != CXt_SUB || CxMULTICALL(cx) || !CxHASARGS(cx)) {
        return NULL;
    }
    cv = cx->blk_sub.cv;
    if (!cv || SvTYPE((SV *)cv) != SVt_PVCV || CvISXSUB(cv)
        || CvCLONE(cv) || CvLVALUE(cv) || CvCONST(cv) || !CvROOT(cv)) {
        return NULL;
    }
    {
        OP *first = CvSTART(cv);
        while (first && (first->op_type == OP_NEXTSTATE || first->op_type == OP_NULL)) {
            first = first->op_next;
        }
        if (entry->entry_op != first) {
            return NULL;
        }
    }

    slot = jit_sub_slot_get_or_create(aTHX_ entry->entry_op, cv);
    if (!slot) {
        return NULL;
    }

    /* Reuse already-compiled stateful sub region if slot was warmed from a JIT loop */
    attached = jit_sub_slot_claim_or_attach_stateful(aTHX_ slot, NULL, NULL);
    if (attached) {
        jit_sub_slot_release(slot);
        if (attached->sub_flags & JIT_SUB_HAS_LOOP) {
            jit_region_release(aTHX_ attached, TRUE);
            return NULL;
        }
        attached->orig_ppaddr = entry->orig_ppaddr;
        if (!attached->code_fn) {
            wrap_fn = ssub_compile_top_wrapper(aTHX_ attached, cv);
            if (!wrap_fn) {
                jit_region_release(aTHX_ attached, TRUE);
                return NULL;
            }
            attached->code_fn = wrap_fn;
        }
        return attached;
    }

    if (slot->compile_tried) {
        jit_sub_slot_release(slot);
        return NULL;
    }
    slot->compile_tried = 1;

    {
        bool rejected_for_loop = FALSE;
        reg = jit_compile_stateful_sub_ex(aTHX_ slot, cv, FALSE, &rejected_for_loop);
        if (!reg || !reg->sub_inner_fn) {
            if (rejected_for_loop) {
                slot->compile_tried = 0;
            }
            jit_sub_slot_release(slot);
            if (reg) {
                jit_region_release(aTHX_ reg, TRUE);
            }
            return NULL;
        }
    }

    reg->entry_op    = entry->entry_op;
    reg->orig_ppaddr = entry->orig_ppaddr;
    wrap_fn = ssub_compile_top_wrapper(aTHX_ reg, cv);
    if (!wrap_fn) {
        jit_sub_slot_release(slot);
        jit_region_release(aTHX_ reg, TRUE);
        return NULL;
    }
    reg->code_fn = wrap_fn;

    attached = jit_sub_slot_claim_or_attach_stateful(aTHX_ slot, reg,
                                                     (JitStatefulSubFn)reg->sub_inner_fn);
    jit_sub_slot_release(slot);
    if (attached != reg) {
        jit_region_release(aTHX_ reg, TRUE);
        return attached;
    }
    return reg;
}
