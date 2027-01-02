#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <stdlib.h>
#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_runtime.h"
#include "jit_ir.h"
#include "jit_codegen_ir.h"
#include "jit_stateful_sub.h"

#include "ir.h"
#include "ir_builder.h"

#define SSUB_MAX_OPS    128
#define SSUB_MAX_BLOCKS 32
#define SSUB_MAX_PREDS  8
#define SSUB_MAX_STACK  16
#define SSUB_MAX_LOCALS 16
#define SSUB_MAX_CALLS  16
#define SSUB_MAX_CCLASS 8
#define SSUB_MAX_SUBSTR 8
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
    OP  *pushmark_op;
    OP  *gv_op;
    OP  *entersub_op;
    SV  *dispatch_sv;
    CV  *callee_cv;
    OP  *callee_first_op;
    COP *call_cop;
    U8   want_val;
    bool is_tail_return;
} SsubCall;

typedef struct {
    OP           *match_op;
    JitCclassSpec spec;
} SsubCclass;

typedef struct {
    OP *leader_op;
    COP *in_cop;
    U8   in_bdepth;
    bool bdepth_set;
    U8   in_mark_sp;
    U8   in_mark_base[4];
    bool mark_set;
    bool is_cold;
    bool has_in_val;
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
    PADNAMELIST *pnl;
    SV       **pad1;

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

    OP        *enterloop_ops[SSUB_MAX_LOOPS];
    U16        num_enterloops;

    bool       has_enterloop;
} SsubCtx;

static ir_ref
ssub_emit_store_iv_fast(ir_ctx *ctx, ir_ref thx_ref, ir_ref dst_sv, ir_ref iv_val)
{
    ir_ref sf    = ir_LOAD_U32(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref svt   = ir_AND_U32(sf, ir_CONST_U32(SVTYPEMASK));
    ir_ref fl_ok = ir_AND_B(
        ir_EQ(ir_AND_U32(sf, ir_CONST_U32(JIT_SV_WRITE_FLAGS_MASK)),
              ir_CONST_U32(JIT_SV_WRITE_IV_FLAGS)),
        ir_OR_B(ir_EQ(svt, ir_CONST_U32(SVt_IV)),
                ir_OR_B(ir_EQ(svt, ir_CONST_U32(SVt_PVIV)),
                        ir_EQ(svt, ir_CONST_U32(SVt_PVNV)))));
    ir_ref if_iv = ir_IF(fl_ok);
    ir_ref e0, e1, v1;
    ir_IF_TRUE(if_iv);
    {
        ir_ref any_p = ir_LOAD_A(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_ANY));
        ir_STORE(ir_ADD_OFFSET(any_p, (intptr_t)JIT_OFF_XPVIV_IV), iv_val);
        e0 = ir_END();
    }
    ir_IF_FALSE_cold(if_iv);
    {
#ifdef MULTIPLICITY
        v1 = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_store_iv_safe), thx_ref, dst_sv, iv_val);
#else
        v1 = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_store_iv_safe), dst_sv, iv_val);
#endif
        e1 = ir_END();
    }
    ir_MERGE_2(e0, e1);
    return ir_PHI_2(IR_BOOL, ir_CONST_BOOL(1), v1);
}

static ir_ref
ssub_emit_store_sv_fast(ir_ctx *ctx, ir_ref thx_ref, ir_ref dst_sv, ir_ref src_sv)
{
    ir_ref df  = ir_LOAD_U32(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref sf  = ir_LOAD_U32(ir_ADD_OFFSET(src_sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref dty = ir_AND_U32(df, ir_CONST_U32(SVTYPEMASK));
    ir_ref d_ok = ir_AND_B(
        ir_NE(dst_sv, src_sv),
        ir_AND_B(
            ir_AND_B(ir_UGE(dty, ir_CONST_U32(SVt_PV)), ir_ULE(dty, ir_CONST_U32(SVt_PVMG))),
            ir_EQ(ir_AND_U32(df, ir_CONST_U32(SVf_READONLY | SVf_PROTECT | SVs_GMG | SVs_SMG
                                              | SVs_RMG | SVf_ROK | SVf_IsCOW | SVf_FAKE | SVf_OOK)),
                  ir_CONST_U32(0))));
    ir_ref s_ok = ir_EQ(
        ir_AND_U32(sf, ir_CONST_U32(SVf_POK | SVf_IOK | SVf_NOK | SVp_IOK | SVp_NOK
                                    | SVf_ROK | SVf_UTF8 | SVs_GMG)),
        ir_CONST_U32(SVf_POK));
    ir_ref if_fl = ir_IF(ir_AND_B(d_ok, s_ok));
    ir_ref slow_ends[2], e_fast, e_slow, v_slow;

    ir_IF_TRUE(if_fl);
    {
        ir_ref dpv  = ir_LOAD_A(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_PVX));
        ir_ref dany = ir_LOAD_A(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_ANY));
        ir_ref sany = ir_LOAD_A(ir_ADD_OFFSET(src_sv, (intptr_t)JIT_OFF_SV_ANY));
        ir_ref scur = ir_LOAD_I64(ir_ADD_OFFSET(sany, (intptr_t)JIT_OFF_XPV_CUR));
        ir_ref dlen = ir_LOAD_I64(ir_ADD_OFFSET(dany, (intptr_t)JIT_OFF_XPV_LEN));
        ir_ref fit  = ir_AND_B(
            ir_NE(dpv, ir_CONST_ADDR(NULL)),
            ir_AND_B(ir_ULE(scur, ir_CONST_I64(1)), ir_ULT(scur, dlen)));
        ir_ref if_fit = ir_IF(fit);
        ir_IF_TRUE(if_fit);
        {
            ir_ref if_one = ir_IF(ir_EQ(scur, ir_CONST_I64(1)));
            ir_ref b_e0, b_e1;
            ir_IF_TRUE(if_one);
            {
                ir_ref spv = ir_LOAD_A(ir_ADD_OFFSET(src_sv, (intptr_t)JIT_OFF_SV_PVX));
                ir_STORE(dpv, ir_LOAD_U8(spv));
                ir_STORE(ir_ADD_OFFSET(dpv, 1), ir_CONST_U8(0));
                b_e0 = ir_END();
            }
            ir_IF_FALSE(if_one);
            {
                ir_STORE(dpv, ir_CONST_U8(0));
                b_e1 = ir_END();
            }
            ir_MERGE_2(b_e0, b_e1);
            ir_STORE(ir_ADD_OFFSET(dany, (intptr_t)JIT_OFF_XPV_CUR), scur);
            {
                ir_ref nfl = ir_OR_U32(
                    ir_AND_U32(df, ir_CONST_U32(~(U32)(SVf_IOK | SVf_NOK | SVp_IOK | SVp_NOK
                                                       | SVf_ROK | SVf_UTF8 | SVf_IVisUV
                                                       | SVs_PADSTALE))),
                    ir_CONST_U32(SVf_POK | SVp_POK));
                ir_STORE(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_FLAGS), nfl);
            }
            e_fast = ir_END();
        }
        ir_IF_FALSE_cold(if_fit);
        slow_ends[0] = ir_END();
    }
    ir_IF_FALSE_cold(if_fl);
    slow_ends[1] = ir_END();

    ir_MERGE_2(slow_ends[0], slow_ends[1]);
#ifdef MULTIPLICITY
    v_slow = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_store_sv_safe), thx_ref, dst_sv, src_sv);
#else
    v_slow = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_store_sv_safe), dst_sv, src_sv);
#endif
    e_slow = ir_END();

    ir_MERGE_2(e_fast, e_slow);
    return ir_PHI_2(IR_BOOL, ir_CONST_BOOL(1), v_slow);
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
    if (!is_throw || CvDEPTH(cv) > old_depth) {
        CvDEPTH(cv) = old_depth;
    }
    if (!is_throw || (my_pad && PL_comppad == my_pad)) {
        PL_comppad = old_comppad;
        PL_curpad  = old_curpad;
    }
    return callee_pad ? jit_stateful_clear_locals(aTHX_ callee_pad, locals, num_locals) : 0;
}

static I32
jit_stateful_sub_deopt_nolocals(pTHX_ CV *cv, OP *deopt_op, COP *deopt_cop,
                                U8 bdepth, const JitValue *stk_vals,
                                const U8 *stk_types, U8 n_stk,
                                const U8 *mark_offs, U8 n_marks,
                                JitStatefulRet *ret)
{
    return jit_stateful_sub_deopt(aTHX_ cv, deopt_op, deopt_cop,
                                  PL_comppad, PL_curpad, CvDEPTH(cv),
                                  bdepth, NULL, 0, stk_vals, stk_types, n_stk,
                                  mark_offs, n_marks, ret);
}

static I32
jit_stateful_run_loop_nolocals(pTHX_ JitStatefulLoopSite *site, JitStatefulRet *ret)
{
    CV *cv = site->cv;
    PAD *saved_comppad = PL_comppad;
    SV **saved_curpad  = PL_curpad;
    I32  saved_depth   = CvDEPTH(cv);
    PADLIST *pl = CvPADLIST(cv);
    I32 new_d = saved_depth + 1;
    if (!pl || new_d > PadlistMAX(pl) || !PadlistARRAY(pl)[new_d]) {
        return jit_stateful_sub_deopt(aTHX_ cv, site->enterloop_op,
                                      site->cur_cop ? site->cur_cop : PL_curcop,
                                      saved_comppad, saved_curpad, saved_depth,
                                      site->bdepth, NULL, 0, NULL, NULL, 0, NULL, 0, ret);
    }
    CvDEPTH(cv) = new_d;
    PL_comppad  = PadlistARRAY(pl)[new_d];
    PL_curpad   = PadARRAY(PL_comppad);
    return jit_stateful_run_loop(aTHX_ site, saved_comppad, saved_curpad,
                                 saved_depth, ret);
}

static bool
ssub_is_outer_padix(const SsubCtx *sc, PADOFFSET padix, SV **out_sv)
{
    PADNAME *pn;
    if (padix == 0 || !sc->pnl || padix > (PADOFFSET)PadnamelistMAX(sc->pnl)) {
        return FALSE;
    }
    pn = PadnamelistARRAY(sc->pnl)[padix];
    if (!pn || !PadnamePV(pn) || PadnamePV(pn)[0] != '$' || PadnameIsSTATE(pn)) {
        return FALSE;
    }
    if (PadnameOUTER(pn)) {
        SV *sv = sc->pad1[padix];
        if (!sv || SvPADTMP(sv)) {
            return FALSE;
        }
        if (out_sv) *out_sv = sv;
        return TRUE;
    }
    return FALSE;
}

static bool
ssub_is_local_scalar_padix(const SsubCtx *sc, PADOFFSET padix)
{
    PADNAME *pn;
    if (padix == 0 || !sc->pnl || padix > (PADOFFSET)PadnamelistMAX(sc->pnl)) {
        return FALSE;
    }
    pn = PadnamelistARRAY(sc->pnl)[padix];
    if (!pn || !PadnamePV(pn) || PadnamePV(pn)[0] != '$'
        || PadnameIsSTATE(pn) || PadnameOUTER(pn)) {
        return FALSE;
    }
    return TRUE;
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
ssub_find_enterloop(const SsubCtx *sc, const OP *op)
{
    U16 i;
    for (i = 0; i < sc->num_enterloops; i++) {
        if (sc->enterloop_ops[i] == op) return (I32)i;
    }
    return -1;
}

/* Check if pushmark_op starts a 0-arg direct call: pushmark -> gv -> entersub */
static bool
ssub_is_zero_arg_call(pTHX_ OP *pm, OP **out_gv, OP **out_es, SV **out_dsv,
                      CV **out_cv, OP **out_first)
{
    OP *g, *es;
    SV *gv_sv;
    CV *cv = NULL;
    if (!pm || pm->op_type != OP_PUSHMARK) return FALSE;
    g = pm->op_next;
    if (!g || g->op_type != OP_GV) return FALSE;
    es = g->op_next;
    if (!es || es->op_type != OP_ENTERSUB
        || !(es->op_flags & OPf_STACKED) || (es->op_flags & OPf_MOD)) {
        return FALSE;
    }
    gv_sv = (SV *)cGVOPx_gv(g);
    if (!gv_sv) return FALSE;
    if (isGV(gv_sv)) {
        if (GvGP((GV *)gv_sv)) cv = GvCVu((GV *)gv_sv);
    }
    else if (SvROK(gv_sv) && SvTYPE(SvRV(gv_sv)) == SVt_PVCV) {
        cv = (CV *)SvRV(gv_sv);
    }
    else {
        return FALSE;
    }
    if (out_gv)    *out_gv    = g;
    if (out_es)    *out_es    = es;
    if (out_dsv)   *out_dsv   = gv_sv;
    if (out_cv)    *out_cv    = cv;
    if (out_first) *out_first = cv ? jit_cv_first_op(cv) : NULL;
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

        if (t == OP_AND || t == OP_OR || t == OP_COND_EXPR) {
            OP *oth = cLOGOPx(op)->op_other;
            OP *nxt = op->op_next;
            bool ok_o = FALSE, ok_n = FALSE;
            SsubSave sv_o, sv_n;
            if (!oth || !nxt) return FALSE;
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
        case OP_PUSHMARK: {
            OP *g = NULL, *es = NULL, *fop = NULL;
            SV *dsv = NULL;
            CV *ccv = NULL;
            if (ssub_is_zero_arg_call(aTHX_ op, &g, &es, &dsv, &ccv, &fop)) {
                U8 want = (es->op_flags & OPf_WANT);
                bool is_tail = FALSE;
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
                if (sc->num_calls >= SSUB_MAX_CALLS || sc->num_ops + 3 > SSUB_MAX_OPS) {
                    return FALSE;
                }
                {
                    SsubCall *c = &sc->calls[sc->num_calls++];
                    c->pushmark_op     = op;
                    c->gv_op           = g;
                    c->entersub_op     = es;
                    c->dispatch_sv     = dsv;
                    c->callee_cv       = ccv;
                    c->callee_first_op = fop;
                    c->call_cop        = cur_cop;
                    c->want_val        = (want == OPf_WANT_VOID) ? 0 : 1;
                    c->is_tail_return  = is_tail;
                }
                sc->ops[sc->num_ops++] = op;
                sc->ops[sc->num_ops++] = g;
                sc->ops[sc->num_ops++] = es;
                op = es->op_next;
                continue;
            }
            /* Allow pushmark for `return ...;` or `($a, $b) = (c1, c2);` */
            sc->ops[sc->num_ops++] = op;
            op = op->op_next;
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
            if (op->op_private & OPpASSIGN_BACKWARDS) return FALSE;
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
        case OP_AELEMFAST:
            if ((op->op_flags & OPf_MOD) || !cGVOPx_gv(op) || cGVOPx_gv(op) != PL_defgv) {
                return FALSE;
            }
            break;
        case OP_EMPTYAVHV:
            if ((op->op_private & (OPpPAD_STATE | OPpLVAL_INTRO | OPpTARGET_MY))
                || (op->op_flags & OPf_MOD)) {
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
    case OP_COND_EXPR:
    case OP_NOT:
    case OP_DEFINED:
    case OP_PADSV_STORE:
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
    U8  color[SSUB_MAX_BLOCKS];
    U16 dfs_bb[SSUB_MAX_BLOCKS];
    U8  dfs_si[SSUB_MAX_BLOCKS];

    if (ssub_add_block(sc, sc->first_op, FALSE) < 0) return FALSE;
    for (i = 0; i < num_cold; i++) {
        if (!ssub_has_op(sc, cold_targets[i])) {
            if (ssub_add_block(sc, cold_targets[i], TRUE) < 0) return FALSE;
        }
    }
    for (i = 0; i < sc->num_ops; i++) {
        OP *op = sc->ops[i];
        if (op->op_type == OP_AND || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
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
        if (op->op_type == OP_AND || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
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
            if (t == OP_AND || t == OP_OR || t == OP_COND_EXPR) {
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

    /* Verify strict DAG (no backedges in prologue CFG) */
    memset(color, 0, sizeof(color));
    {
        int top = 0;
        dfs_bb[0] = 0;
        dfs_si[0] = 0;
        color[0]  = 1;
        while (top >= 0) {
            U16 u = dfs_bb[top];
            U8 si = dfs_si[top];
            if (si < sc->blocks[u].num_succs) {
                U16 v = sc->blocks[u].succ[si];
                dfs_si[top]++;
                if (color[v] == 1) {
                    return FALSE; /* cycle! */
                }
                if (color[v] == 0) {
                    color[v] = 1;
                    top++;
                    dfs_bb[top] = v;
                    dfs_si[top] = 0;
                }
            }
            else {
                color[u] = 2;
                top--;
            }
        }
    }
    return TRUE;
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
static void
ssub_emit_cold_deopt(ir_ctx *ctx, ir_ref thx_ref, CV *cv, OP *deopt_op, COP *deopt_cop,
                     bool has_locals, ir_ref old_comppad_slot, ir_ref old_curpad_slot,
                     ir_ref old_depth_slot, U8 bdepth, const JitRegion *reg,
                     ir_ref deopt_val_buf, ir_ref deopt_type_buf, ir_ref deopt_mark_buf,
                     const SsubVal *stk, int sp,
                     const int *mark_base, int mark_sp,
                     ir_ref out_ret_ref)
{
    ir_ref rc;
    U8 n_stk = (sp > 0 && sp <= SSUB_MAX_STACK) ? (U8)sp : 0;
    U8 n_marks = (mark_sp > 0 && mark_sp <= 4 && mark_base) ? (U8)mark_sp : 0;
    U8 si, mi;
    for (si = 0; si < n_stk; si++) {
        ir_ref vslot = ir_ADD_OFFSET(deopt_val_buf, (intptr_t)(si * sizeof(JitValue)));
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
    if (has_locals) {
        ir_ref args[16];
        ir_ref oc = ir_LOAD_A(old_comppad_slot);
        ir_ref op = ir_LOAD_A(old_curpad_slot);
        ir_ref od = ir_LOAD_I32(old_depth_slot);
        U32 n = 0;
#ifdef MULTIPLICITY
        args[n++] = thx_ref;
#else
        (void)thx_ref;
#endif
        args[n++] = ir_CONST_ADDR(cv);
        args[n++] = ir_CONST_ADDR(deopt_op);
        args[n++] = ir_CONST_ADDR(deopt_cop);
        args[n++] = oc;
        args[n++] = op;
        args[n++] = od;
        args[n++] = ir_CONST_U8(bdepth);
        args[n++] = ir_CONST_ADDR(reg->stateful_locals);
        args[n++] = ir_CONST_U16(reg->num_stateful_locals);
        args[n++] = n_stk ? deopt_val_buf : ir_CONST_ADDR(NULL);
        args[n++] = n_stk ? deopt_type_buf : ir_CONST_ADDR(NULL);
        args[n++] = ir_CONST_U8(n_stk);
        args[n++] = n_marks ? deopt_mark_buf : ir_CONST_ADDR(NULL);
        args[n++] = ir_CONST_U8(n_marks);
        args[n++] = out_ret_ref;
        rc = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_stateful_sub_deopt), n, args);
    }
    else {
        ir_ref args[11];
        U32 n = 0;
#ifdef MULTIPLICITY
        args[n++] = thx_ref;
#else
        (void)thx_ref;
#endif
        args[n++] = ir_CONST_ADDR(cv);
        args[n++] = ir_CONST_ADDR(deopt_op);
        args[n++] = ir_CONST_ADDR(deopt_cop);
        args[n++] = ir_CONST_U8(bdepth);
        args[n++] = n_stk ? deopt_val_buf : ir_CONST_ADDR(NULL);
        args[n++] = n_stk ? deopt_type_buf : ir_CONST_ADDR(NULL);
        args[n++] = ir_CONST_U8(n_stk);
        args[n++] = n_marks ? deopt_mark_buf : ir_CONST_ADDR(NULL);
        args[n++] = ir_CONST_U8(n_marks);
        args[n++] = out_ret_ref;
        rc = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_stateful_sub_deopt_nolocals), n, args);
    }
    ir_RETURN(rc);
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
ssub_emit_leave_pad_if_needed(ir_ctx *ctx, ir_ref thx_ref, CV *cv, bool has_locals,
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
        args[n++] = ir_CONST_ADDR(cv);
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

JitRegion *
jit_compile_stateful_sub(pTHX_ JitSubSlot *slot)
{
    SsubCtx sc;
    OP *cold_targets[SSUB_MAX_BLOCKS];
    U16 num_cold = 0;
    CV *cv;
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
    int r_i;
    void *code_fn;
    SV *substr_scratches[SSUB_MAX_SUBSTR];

    if (!slot || !slot->callee_cv || !slot->first_op) {
        return NULL;
    }
    cv = slot->callee_cv;
    if (SvTYPE((SV *)cv) != SVt_PVCV || CvISXSUB(cv)
        || CvCLONE(cv) || CvCLONED(cv) || CvLVALUE(cv) || CvCONST(cv)
        || !CvSTART(cv) || !CvROOT(cv)) {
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
    sc.cv       = cv;
    sc.first_op = slot->first_op;
    sc.pnl      = PadlistNAMES(pl);
    sc.pad1     = PadARRAY(PadlistARRAY(pl)[1]);

    saved_curpad = PL_curpad;
    PL_curpad    = sc.pad1;

    if (!ssub_discover_from(aTHX_ &sc, sc.first_op, NULL, 0, cold_targets, &num_cold)) {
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
    /* Require at least 2 ops so trivial stubs aren't compiled needlessly */
    if (sc.num_ops < 2 || !ssub_build_cfg(&sc, cold_targets, num_cold)) {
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
    reg->entry_op = sc.first_op;
    reg->sub_cv   = cv;
    reg->sub_gen  = PL_sub_generation;
    reg->refcnt   = 1;

    has_locals = (sc.num_locals > 0) ? TRUE : FALSE;
    if (has_locals) {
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
            rt->argc        = 0;
            if (sc.calls[i].callee_first_op && sc.calls[i].callee_cv) {
                rt->sub_slot = jit_sub_slot_get_or_create(aTHX_ sc.calls[i].callee_first_op,
                                                          sc.calls[i].callee_cv);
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
            reg->stateful_loop_sites[i].cv           = cv;
            reg->stateful_loop_sites[i].enterloop_op = sc.enterloop_ops[i];
            reg->stateful_loop_sites[i].locals       = reg->stateful_locals;
            reg->stateful_loop_sites[i].num_locals   = reg->num_stateful_locals;
        }
        reg->num_stateful_loop_sites = sc.num_enterloops;
    }

    /* Pin outer SVs, dispatch SVs, and per-site substr scratch SVs */
    {
        U32 n_pin = (U32)sc.num_outer_svs + (U32)sc.num_calls + (U32)sc.num_substrs;
        if (n_pin > 0) {
            U16 pi = 0;
            reg->pinned_svs = (SV **)calloc(n_pin, sizeof(SV *));
            if (!reg->pinned_svs) {
                PL_curpad = saved_curpad;
                jit_region_release(aTHX_ reg, TRUE);
                return NULL;
            }
            for (i = 0; i < sc.num_outer_svs; i++) {
                SvREFCNT_inc_simple_void_NN(sc.outer_svs[i]);
                reg->pinned_svs[pi++] = sc.outer_svs[i];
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
        sret_slot  = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(JitStatefulRet)));
    }
    deopt_val_buf  = ir_ALLOCA(ir_CONST_I32((int32_t)(SSUB_MAX_STACK * sizeof(JitValue))));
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

    if (has_locals) {
        ir_ref cv_any  = ir_LOAD_A(ir_ADD_OFFSET(ir_CONST_ADDR(cv), (intptr_t)JIT_OFF_SV_ANY));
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
                                   thx_ref, ir_CONST_ADDR(cv));
#else
                has_cx = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_cv_has_active_sub_cx),
                                   ir_CONST_ADDR(cv));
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

    /* Seed initial COP from CvSTART(cv) if it is OP_NEXTSTATE */
    if (CvSTART(cv) && CvSTART(cv)->op_type == OP_NEXTSTATE) {
        sc.blocks[0].in_cop = (COP *)CvSTART(cv);
    }
    sc.blocks[0].bdepth_set = TRUE;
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
        COP *cur_cop = bb->in_cop;
        U8 bdepth    = bb->in_bdepth;
        OP *op       = bb->leader_op;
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
                stk[0].is_lval    = FALSE;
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
            ssub_emit_cold_deopt(ctx, thx_ref, cv, bb->leader_op, cur_cop,
                                 has_locals, old_comppad_slot, old_curpad_slot,
                                 old_depth_slot, bdepth, reg,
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
                        || !ssub_propagate_marks(tbb, mark_base, mark_sp)) {
                        goto compile_fail;
                    }
                    tbb->in_cop = cur_cop;
                    if (sp == 1 && (stk[0].type == JT_BOOL || stk[0].type == JT_SV)
                        && ssub_op_consumes_in_val(tbb->leader_op)) {
                        tbb->has_in_val  = TRUE;
                        tbb->in_val_type = stk[0].type;
                        bb->out_val      = stk[0].ref;
                        bb->out_val_type = stk[0].type;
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
                op = op->op_next;
                break;

            case OP_ENTERSUB: {
                I32 cidx = ssub_find_call_by_entersub(&sc, op);
                JitPerlCallRuntime *rt;
                ir_ref jr, if_exc;
                int si_chk;
                if (cidx < 0) goto compile_fail;
                if (mark_sp > 0) mark_sp--;
                for (si_chk = 0; si_chk < sp; si_chk++) {
                    if (stk[si_chk].is_scratch) goto compile_fail;
                }
                if (mark_sp > 0) mark_dirty[mark_sp - 1] = TRUE;
                rt = &reg->perl_call_sites[cidx];
                if (sc.calls[cidx].is_tail_return) {
                    OP *enxt = op->op_next;
                    ir_ref rc;
                    if (!enxt
                        || !((enxt->op_type == OP_RETURN && mark_sp > 0
                              && sp == mark_base[mark_sp - 1])
                             || (enxt->op_type == OP_LEAVESUB && sp == 0))) {
                        goto compile_fail;
                    }
                    rc = jit_emit_slot_0arg_fast(ctx, thx_ref, rt, out_ret_ref,
                                                 sret_slot, TRUE, FALSE);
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
                        la[ln++] = ir_CONST_ADDR(cv);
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
                jr = jit_emit_slot_0arg_fast(ctx, thx_ref, rt,
                                             (rt->want_val == 1) ? tmp_sv_slot : IR_UNUSED,
                                             sret_slot, FALSE, FALSE);
                if_exc = ir_IF(ir_NE(jr, ir_CONST_I32(0)));
                ir_IF_TRUE_cold(if_exc);
                ssub_emit_leave_pad_if_needed(ctx, thx_ref, cv, has_locals,
                                              old_comppad_slot, old_curpad_slot,
                                              old_depth_slot, reg,
                                              has_match, saved_curpm_slot, FALSE);
                ir_RETURN(ir_NEG_I32(jr));
                ir_IF_FALSE(if_exc);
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
                if ((SvFLAGS(csv) & JIT_SV_READ_BOUND_IV_MASK) == JIT_SV_READ_BOUND_IV_EXPECT
                    && !(op->op_private & OPpCONST_BARE)) {
                    stk[sp].ref  = ir_CONST_I64((int64_t)SvIVX(csv));
                    stk[sp].type = JT_I64;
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
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_fail);
                    op = op->op_next;
                    break;
                }
                if (sp >= SSUB_MAX_STACK) goto compile_fail;
                if (ssub_is_outer_padix(&sc, op->op_targ, &osv)) {
                    stk[sp].ref        = ir_CONST_ADDR(osv);
                    stk[sp].type       = JT_SV;
                    stk[sp].is_lval    = (op->op_flags & OPf_MOD) ? TRUE : FALSE;
                    stk[sp].is_outer   = TRUE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = op->op_targ;
                    stk[sp].outer_sv   = osv;
                }
                else {
                    stk[sp].ref        = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                                   (intptr_t)(op->op_targ * sizeof(SV *))));
                    stk[sp].type       = JT_SV;
                    stk[sp].is_lval    = (op->op_flags & OPf_MOD) ? TRUE : FALSE;
                    stk[sp].is_outer   = FALSE;
                    stk[sp].is_scratch = FALSE;
                    stk[sp].is_const   = FALSE;
                    stk[sp].padix      = op->op_targ;
                    stk[sp].outer_sv   = NULL;
                }
                sp++;
                op = op->op_next;
                break;
            }

            case OP_PADSV_STORE: {
                SV *osv = NULL;
                ir_ref dst_sv, ok, if_fail;
                SsubVal rhs;
                if (sp < 1) goto compile_fail;
                rhs = stk[sp - 1];
                if (ssub_is_outer_padix(&sc, op->op_targ, &osv)) {
                    dst_sv = ir_CONST_ADDR(osv);
                }
                else {
                    dst_sv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                       (intptr_t)(op->op_targ * sizeof(SV *))));
                }
                if (rhs.type == JT_I64) {
                    ok = ssub_emit_store_iv_fast(ctx, thx_ref, dst_sv, rhs.ref);
                }
                else if (rhs.type == JT_SV) {
                    ok = ssub_emit_store_sv_fast(ctx, thx_ref, dst_sv, rhs.ref);
                }
                else {
                    goto compile_fail;
                }
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, reg,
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
                        ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp, mark_base, mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_fail);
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
                        if (rhs.type != JT_I64 && rhs.type != JT_SV) {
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
                        SV *osv = NULL;
                        ir_ref ok_dst, if_fail;
                        if (ssub_is_outer_padix(&sc, op->op_targ + k, &osv)) {
                            dst_svs[k] = ir_CONST_ADDR(osv);
                        }
                        else {
                            dst_svs[k] = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                                   (intptr_t)((op->op_targ + k) * sizeof(SV *))));
                        }
#ifdef MULTIPLICITY
                        ok_dst = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_can_store_sv),
                                           thx_ref, dst_svs[k]);
#else
                        ok_dst = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_sv_can_store_sv),
                                           dst_svs[k]);
#endif
                        if_fail = ir_IF(ir_EQ(ok_dst, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv, pm_resume, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, reg,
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
                            ssub_emit_cold_deopt(ctx, thx_ref, cv, pm_resume, cur_cop,
                                                 has_locals, old_comppad_slot, old_curpad_slot,
                                                 old_depth_slot, bdepth, reg,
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
                        else {
                            ok = ssub_emit_store_sv_fast(ctx, thx_ref, dst_svs[k], rhs.ref);
                        }
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        ssub_emit_cold_deopt(ctx, thx_ref, cv, pm_resume, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, reg,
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
                SsubVal rhs, lhs;
                ir_ref ok, if_fail;
                if (sp < 2 || !stk[sp - 1].is_lval || stk[sp - 1].type != JT_SV) {
                    goto compile_fail;
                }
                rhs = stk[sp - 2];
                lhs = stk[sp - 1];
                if (rhs.type == JT_I64) {
                    ok = ssub_emit_store_iv_fast(ctx, thx_ref, lhs.ref, rhs.ref);
                }
                else if (rhs.type == JT_SV) {
                    ok = ssub_emit_store_sv_fast(ctx, thx_ref, lhs.ref, rhs.ref);
                }
                else {
                    goto compile_fail;
                }
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, reg,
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
                    SV *osv = NULL;
                    ir_ref dst_sv, ok, if_fail;
                    if (ssub_is_outer_padix(&sc, op->op_targ, &osv)) {
                        dst_sv = ir_CONST_ADDR(osv);
                    }
                    else {
                        dst_sv = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                           (intptr_t)(op->op_targ * sizeof(SV *))));
                    }
#ifdef MULTIPLICITY
                    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_set_undef_safe), thx_ref, dst_sv);
#else
                    ok = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_sv_set_undef_safe), dst_sv);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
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
                /* 0-arg call -> $_[0] is guaranteed undef! */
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

            case OP_DEFINED: {
                ir_ref res, if_mag;
                if (sp < 1) goto compile_fail;
                if (stk[sp - 1].type == JT_I64 || stk[sp - 1].type == JT_BOOL) {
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
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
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
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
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
                                ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                                     has_locals, old_comppad_slot, old_curpad_slot,
                                                     old_depth_slot, bdepth, reg,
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
                                ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                                     has_locals, old_comppad_slot, old_curpad_slot,
                                                     old_depth_slot, bdepth, reg,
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
                            ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                                 has_locals, old_comppad_slot, old_curpad_slot,
                                                 old_depth_slot, bdepth, reg,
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
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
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
                ir_ref lv, rv, res_b;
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
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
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
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_fail);
                    rv = ir_LOAD_I64(tmp_iv_slot);
                }
                else {
                    goto compile_fail;
                }
                switch (t) {
                case OP_GT: res_b = ir_GT(lv, rv); break;
                case OP_LT: res_b = ir_LT(lv, rv); break;
                case OP_GE: res_b = ir_GE(lv, rv); break;
                case OP_LE: res_b = ir_LE(lv, rv); break;
                case OP_EQ: res_b = ir_EQ(lv, rv); break;
                default:    res_b = ir_NE(lv, rv); break;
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
                ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, reg,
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

            case OP_ADD:
            case OP_SUBTRACT: {
                if (op->op_flags & OPf_STACKED) {
                    ir_ref rv, ok, if_fail;
                    if (sp < 2 || !stk[sp - 2].is_lval || stk[sp - 2].type != JT_SV
                        || stk[sp - 1].type != JT_I64) {
                        goto compile_fail;
                    }
                    rv = stk[sp - 1].ref;
#ifdef MULTIPLICITY
                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_add_iv_inplace),
                                   thx_ref, stk[sp - 2].ref, rv);
#else
                    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_add_iv_inplace),
                                   stk[sp - 2].ref, rv);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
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
                        ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, reg,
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
                    else {
                        goto compile_fail;
                    }
                    res = (t == OP_ADD) ? ir_ADD_OV_I64(lv, rv) : ir_SUB_OV_I64(lv, rv);
                    ovf = ir_OVERFLOW(res);
                    if_ovf = ir_IF(ovf);
                    ir_IF_TRUE_cold(if_ovf);
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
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
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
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
                        SV *osv = NULL;
                        if (ssub_is_outer_padix(&sc, dst_targ, &osv)) {
                            targ_ref = ir_CONST_ADDR(osv);
                        }
                        else {
                            targ_ref = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                                 (intptr_t)(dst_targ * sizeof(SV *))));
                        }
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
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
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
                SV *osv = NULL;
                ir_ref subj, ok, if_fail;
                if (cc_idx < 0 || sp >= SSUB_MAX_STACK) goto compile_fail;
                if (ssub_is_outer_padix(&sc, op->op_targ, &osv)) {
                    subj = ir_CONST_ADDR(osv);
                }
                else {
                    subj = ir_LOAD_A(ir_ADD_OFFSET(curpad_ref,
                                     (intptr_t)(op->op_targ * sizeof(SV *))));
                }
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
                ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                     has_locals, old_comppad_slot, old_curpad_slot,
                                     old_depth_slot, bdepth, reg,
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
            case OP_COND_EXPR: {
                SsubVal cond_v;
                ir_ref bval, if_c;
                U16 bo = bb->succ[0];
                U16 bn = bb->succ[1];
                bool non_void_sc = ((t == OP_AND || t == OP_OR)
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
                if (keep_sc_val && cond_v.type == JT_I64) {
                    goto compile_fail;
                }
                if (cond_v.type == JT_BOOL) {
                    bval = cond_v.ref;
                }
                else if (cond_v.type == JT_I64) {
                    bval = ir_NE(cond_v.ref, ir_CONST_I64(0));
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
                    ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                         has_locals, old_comppad_slot, old_curpad_slot,
                                         old_depth_slot, bdepth, reg,
                                         deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                         stk, sp + 1, mark_base, mark_sp, out_ret_ref);
                    ir_IF_FALSE(if_mag);
                    bval = ir_NE(tr, ir_CONST_I32(0));
                }
                if (!ssub_propagate_bdepth(&sc.blocks[bo], bdepth)
                    || !ssub_propagate_bdepth(&sc.blocks[bn], bdepth)
                    || !ssub_propagate_marks(&sc.blocks[bo], mark_base, mark_sp)
                    || !ssub_propagate_marks(&sc.blocks[bn], mark_base, mark_sp)) {
                    goto compile_fail;
                }
                sc.blocks[bo].in_cop = cur_cop;
                sc.blocks[bn].in_cop = cur_cop;
                if (keep_sc_val) {
                    sc.blocks[bn].has_in_val  = TRUE;
                    sc.blocks[bn].in_val_type = (cond_v.type == JT_SV) ? JT_SV : JT_BOOL;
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
                    /* OP_OR: TRUE -> bn (op_next, short-circuit!), FALSE -> bo (op_other) */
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

            case OP_ENTERLOOP: {
                I32 lidx = ssub_find_enterloop(&sc, op);
                JitStatefulLoopSite *lsite;
                ir_ref rc;
                if (lidx < 0 || lidx >= (I32)reg->num_stateful_loop_sites) {
                    goto compile_fail;
                }
                lsite          = &reg->stateful_loop_sites[lidx];
                lsite->cur_cop = cur_cop;
                lsite->bdepth  = bdepth;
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
                    ssub_emit_leave_pad_if_needed(ctx, thx_ref, cv, has_locals,
                                                  old_comppad_slot, old_curpad_slot,
                                                  old_depth_slot, reg,
                                                  has_match, saved_curpm_slot, TRUE);
                    ir_STORE(out_ret_ref, SSUB_PL_ADDR(thx_ref, sv_undef));
                    ir_RETURN(ir_CONST_I32(2));
                }
                else if (sp == base + 1 && stk[sp - 1].type == JT_SV) {
                    ir_ref rsv = stk[sp - 1].ref;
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
                        ssub_emit_cold_deopt(ctx, thx_ref, cv, op, cur_cop,
                                             has_locals, old_comppad_slot, old_curpad_slot,
                                             old_depth_slot, bdepth, reg,
                                             deopt_val_buf, deopt_type_buf, deopt_mark_buf,
                                             stk, sp, mark_base, saved_mark_sp, out_ret_ref);
                        ir_IF_FALSE(if_mag);
                    }
                    ssub_emit_leave_pad_if_needed(ctx, thx_ref, cv, has_locals,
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
    PL_curpad = saved_curpad;
    ir_free(ctx);
    jit_region_release(aTHX_ reg, TRUE);
    return NULL;
}
