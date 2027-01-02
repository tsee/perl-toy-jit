#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <stdlib.h>
#include <string.h>

#include "jit_codegen_internal.h"

static void
cg_emit_deopt_if(JitCgCtx *cg, ir_ref cond, U16 snap_id)
{
    ir_ctx *ctx = cg->ctx;
    ir_ref if_bad;
    if (IR_IS_CONST_REF(cond)) {
        if (!ctx->ir_base[cond].val.b) {
            return;
        }
        /* Always true: emit a runtime-loaded always-true condition that ir_fold
         * cannot fold away, keeping subsequent insns well-formed for ir_check(). */
        cond = ir_NE(ir_LOAD_U32(ir_CONST_ADDR(jit_runtime_disabled_threads_addr())),
                     ir_CONST_U32(0xFFFFFFFFU));
    }
    if_bad = ir_IF(cond);
    ir_IF_TRUE_cold(if_bad);
    jit_emit_deopt_call_idx(ctx, cg->thx_ref, cg->reg, snap_id,
                            &cg->fn->snaps[snap_id], cg->live_buf, cg->val_map);
    ir_IF_FALSE(if_bad);
}

void
jit_cg_emit_ins(JitCgCtx *cg, U16 b_idx, const JitBlock *bb,
                I32 cur, const JitIns *ins)
{
    ir_ctx *ctx               = cg->ctx;
    JitRegion *reg            = cg->reg;
    U16 max_live              = cg->max_live;
    ir_ref thx_ref            = cg->thx_ref;
    ir_ref live_buf           = cg->live_buf;
    ir_ref saved_curpm_ref    = cg->saved_curpm_ref;
    ir_ref entry_tmps_ix_ref  = cg->entry_tmps_ix_ref;
    bool fn_has_mortals       = cg->fn_has_mortals;
    ir_ref scratch_iv_slot    = cg->scratch_iv_slot;
    ir_ref scratch_sv_slot    = cg->scratch_sv_slot;
    ir_ref mc_val_buf         = cg->mc_val_buf;
    ir_ref pc_val_buf         = cg->pc_val_buf;
    ir_ref anon_val_buf       = cg->anon_val_buf;
    ir_ref mut_iter_slot      = cg->mut_iter_slot;
    ir_ref curpad             = cg->curpad;
    ir_ref lo_ref             = cg->lo_ref;
    ir_ref hi_ref             = cg->hi_ref;
    ir_ref iter_av            = cg->iter_av;
    ir_ref ary_base_ref       = cg->ary_base_ref;
    ir_ref ary_fill_ref       = cg->ary_fill_ref;
    ir_ref list_base_ref      = cg->list_base_ref;
    ir_ref list_cnt_ref       = cg->list_cnt_ref;
    ir_ref dyn_key_buf        = cg->dyn_key_buf;
#ifdef ObjectFIELDS
    ir_ref obj_fields_ref     = cg->obj_fields_ref;
    ir_ref self_obj_ref       = cg->self_obj_ref;
    bool   has_written_obj_field = cg->has_written_obj_field;
#endif
    bool fn_has_mem_store     = cg->fn_has_mem_store;
    bool fn_use_rc_guard      = cg->fn_use_rc_guard;
    ir_ref *var_svs           = cg->var_svs;
    ir_ref *var_entry_vals    = cg->var_entry_vals;
    ir_ref *val_map           = cg->val_map;
    CgBlockInfo *bb_info      = cg->bb_info;
    U16 v_idx;

    (void)max_live;
    (void)thx_ref;
    (void)saved_curpm_ref;
    (void)entry_tmps_ix_ref;
    (void)fn_has_mortals;
    (void)scratch_iv_slot;
    (void)scratch_sv_slot;
    (void)mc_val_buf;
    (void)pc_val_buf;
    (void)anon_val_buf;
    (void)mut_iter_slot;
    (void)curpad;
    (void)lo_ref;
    (void)hi_ref;
    (void)iter_av;
    (void)ary_base_ref;
    (void)ary_fill_ref;
    (void)list_base_ref;
    (void)list_cnt_ref;
    (void)dyn_key_buf;
#ifdef ObjectFIELDS
    (void)obj_fields_ref;
    (void)self_obj_ref;
    (void)has_written_obj_field;
#endif
    (void)fn_has_mem_store;
    (void)fn_use_rc_guard;
    (void)var_svs;
    (void)var_entry_vals;
    (void)bb_info;
    (void)v_idx;

            switch (ins->op) {
            case JIR_NOP:
                break;
            case JIR_CONST_I64:
                val_map[cur] = ir_CONST_I64(ins->imm_i64);
                break;
            case JIR_CONST_F64:
                val_map[cur] = ir_CONST_DOUBLE(ins->imm_f64);
                break;
            case JIR_CONST_BOOL:
                val_map[cur] = ir_CONST_BOOL(ins->imm_i64 ? 1 : 0);
                break;
            case JIR_CONST_SV:
                val_map[cur] = ir_CONST_ADDR(ins->imm_ptr);
                break;
            case JIR_ENTRY_VAR:
                val_map[cur] = var_entry_vals[ins->imm_i64];
                break;
            case JIR_BOUND_LO:
                val_map[cur] = lo_ref;
                break;
            case JIR_BOUND_HI:
                val_map[cur] = hi_ref;
                break;

            case JIR_PHI:
                if (bb->is_loop_header) {
                    val_map[cur] = ir_PHI_2(jit_ir_to_dstogov_type(ins->type),
                                            val_map[cg->fn->phi_args[ins->phi_start].val_id],
                                            IR_UNUSED);
                }
                else {
                    ir_ref pvals[JIT_MAX_PREDS];
                    U16 p;
                    for (p = 0; p < bb->num_preds; p++) {
                        U16 pred_bb = bb->preds[p];
                        U16 k;
                        pvals[p] = IR_UNUSED;
                        for (k = 0; k < ins->phi_count; k++) {
                            if (cg->fn->phi_args[ins->phi_start + k].pred_bb == pred_bb) {
                                pvals[p] = val_map[cg->fn->phi_args[ins->phi_start + k].val_id];
                                break;
                            }
                        }
                    }
                    if (bb->num_preds == 2) {
                        val_map[cur] = ir_PHI_2(jit_ir_to_dstogov_type(ins->type),
                                                pvals[0], pvals[1]);
                    }
                    else {
                        val_map[cur] = ir_PHI_N(jit_ir_to_dstogov_type(ins->type),
                                                bb->num_preds, pvals);
                    }
                }
                break;

            case JIR_ADD_I64_OVF:
            case JIR_SUB_I64_OVF:
            case JIR_MUL_I64_OVF: {
                ir_ref a = val_map[ins->op1];
                ir_ref b = val_map[ins->op2];
                ir_ref res, ovf, if_ovf;
                if (ins->op == JIR_ADD_I64_OVF)      res = ir_ADD_OV_I64(a, b);
                else if (ins->op == JIR_SUB_I64_OVF) res = ir_SUB_OV_I64(a, b);
                else                                 res = ir_MUL_OV_I64(a, b);
                ovf = ir_OVERFLOW(res);
                if_ovf = ir_IF(ovf);
                ir_IF_TRUE_cold(if_ovf);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_ovf);
                val_map[cur] = res;
                break;
            }

            case JIR_NEG_I64_OVF: {
                ir_ref res = ir_SUB_OV_I64(ir_CONST_I64(0), val_map[ins->op1]);
                ir_ref ovf = ir_OVERFLOW(res);
                ir_ref if_ovf = ir_IF(ovf);
                ir_IF_TRUE_cold(if_ovf);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_ovf);
                val_map[cur] = res;
                break;
            }

            case JIR_ADD_I64_WRAP:
                val_map[cur] = ir_ADD_I64(val_map[ins->op1], val_map[ins->op2]);
                break;
            case JIR_SUB_I64_WRAP:
                val_map[cur] = ir_SUB_I64(val_map[ins->op1], val_map[ins->op2]);
                break;
            case JIR_MUL_I64_WRAP:
                val_map[cur] = ir_MUL_I64(val_map[ins->op1], val_map[ins->op2]);
                break;
            case JIR_NEG_I64_WRAP:
                val_map[cur] = ir_NEG_I64(val_map[ins->op1]);
                break;

            case JIR_BIT_NOT_I64:
                val_map[cur] = ir_XOR_I64(val_map[ins->op1], ir_CONST_I64(-1));
                break;

            case JIR_BIT_AND_I64:
            case JIR_BIT_OR_I64:
            case JIR_BIT_XOR_I64: {
                ir_ref lv = val_map[ins->op1];
                ir_ref rv = val_map[ins->op2];
                if (ins->imm_u8 == 0) {
                    cg_emit_deopt_if(cg, ir_LT(ir_OR_I64(lv, rv), ir_CONST_I64(0)),
                                     (U16)ins->snap_id);
                }
                if (ins->op == JIR_BIT_AND_I64)     val_map[cur] = ir_AND_I64(lv, rv);
                else if (ins->op == JIR_BIT_OR_I64) val_map[cur] = ir_OR_I64(lv, rv);
                else                                val_map[cur] = ir_XOR_I64(lv, rv);
                break;
            }

            case JIR_SHL_I64: {
                ir_ref lv = val_map[ins->op1];
                ir_ref rv = val_map[ins->op2];
                if (ins->imm_u8) {
                    cg_emit_deopt_if(cg, ir_UGE(rv, ir_CONST_I64(64)), (U16)ins->snap_id);
                }
                else {
                    ir_ref hi_bits;
                    cg_emit_deopt_if(cg, ir_OR_B(ir_LT(lv, ir_CONST_I64(0)),
                                                 ir_UGE(rv, ir_CONST_I64(63))),
                                     (U16)ins->snap_id);
                    hi_bits = ir_SHR_I64(lv, ir_SUB_I64(ir_CONST_I64(63), rv));
                    cg_emit_deopt_if(cg, ir_NE(hi_bits, ir_CONST_I64(0)), (U16)ins->snap_id);
                }
                val_map[cur] = ir_SHL_I64(lv, rv);
                break;
            }

            case JIR_SHR_I64: {
                ir_ref lv = val_map[ins->op1];
                ir_ref rv = val_map[ins->op2];
                if (ins->imm_u8) {
                    cg_emit_deopt_if(cg, ir_UGE(rv, ir_CONST_I64(64)), (U16)ins->snap_id);
                    val_map[cur] = ir_SAR_I64(lv, rv);
                }
                else {
                    cg_emit_deopt_if(cg, ir_OR_B(ir_LT(lv, ir_CONST_I64(0)),
                                                 ir_UGE(rv, ir_CONST_I64(64))),
                                     (U16)ins->snap_id);
                    val_map[cur] = ir_SHR_I64(lv, rv);
                }
                break;
            }

            case JIR_MOD_PERL_I64: {
                ir_ref a = val_map[ins->op1];
                ir_ref b = val_map[ins->op2];
                ir_ref if_z = ir_IF(ir_EQ(b, ir_CONST_I64(0)));
                ir_ref if_nn, end_fast, end_neg, val_fast, val_neg;
                ir_IF_TRUE_cold(if_z);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_z);
                /* Fast path: a >= 0 && b > 0 (since b != 0, (a | b) >= 0) */
                if_nn = ir_IF(ir_GE(ir_OR_I64(a, b), ir_CONST_I64(0)));
                ir_IF_TRUE(if_nn);
                val_fast = ir_MOD_I64(a, b);
                end_fast = ir_END();
                ir_IF_FALSE_cold(if_nn);
                {
                    ir_ref min_v = ir_CONST_I64(INT64_MIN);
                    ir_ref if_min = ir_IF(ir_OR_B(ir_EQ(a, min_v), ir_EQ(b, min_v)));
                    ir_ref if_m1, em1_0, em1_1, vm1_0, vm1_1;
                    ir_IF_TRUE_cold(if_min);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_min);
                    if_m1 = ir_IF(ir_EQ(b, ir_CONST_I64(-1)));
                    ir_IF_TRUE(if_m1);
                    vm1_0 = ir_CONST_I64(0);
                    em1_0 = ir_END();
                    ir_IF_FALSE(if_m1);
                    {
                        ir_ref rem = ir_MOD_I64(a, b);
                        ir_ref adj = ir_AND_B(ir_NE(rem, ir_CONST_I64(0)),
                                              ir_LT(ir_XOR_I64(a, b), ir_CONST_I64(0)));
                        vm1_1 = ir_COND(IR_I64, adj, ir_ADD_I64(rem, b), rem);
                        em1_1 = ir_END();
                    }
                    ir_MERGE_2(em1_0, em1_1);
                    val_neg = ir_PHI_2(IR_I64, vm1_0, vm1_1);
                    end_neg = ir_END();
                }
                ir_MERGE_2(end_fast, end_neg);
                val_map[cur] = ir_PHI_2(IR_I64, val_fast, val_neg);
                break;
            }

            case JIR_SELECT_I64:
                val_map[cur] = ir_COND(IR_I64, val_map[ins->op1],
                                       val_map[ins->op2], val_map[ins->op3]);
                break;

            case JIR_SELECT_F64:
                val_map[cur] = ir_COND(IR_DOUBLE, val_map[ins->op1],
                                       val_map[ins->op2], val_map[ins->op3]);
                break;

            case JIR_SELECT_SV:
                val_map[cur] = ir_COND(IR_ADDR, val_map[ins->op1],
                                       val_map[ins->op2], val_map[ins->op3]);
                break;

            case JIR_ANONHASH:
            case JIR_ANONLIST: {
                const JitAnonSite *as = &cg->fn->anon_sites[ins->imm_u32];
                const JitAnonRuntime *rt = &reg->anon_sites[ins->imm_u32];
                void *helper = (ins->op == JIR_ANONHASH)
                               ? (void *)jit_new_anonhash : (void *)jit_new_anonlist;
                U8 ai;
                for (ai = 0; ai < as->nitems; ai++) {
                    if (as->item_vals[ai] < 0) {
                        continue;
                    }
                    {
                        ir_ref slot = ir_ADD_OFFSET(anon_val_buf, (intptr_t)(ai * sizeof(JitValue)));
                        ir_ref vv   = val_map[as->item_vals[ai]];
                        if (as->item_types[ai] == JT_BOOL) {
                            vv = ir_ZEXT_I64(vv);
                        }
                        ir_STORE(slot, vv);
                    }
                }
#ifdef MULTIPLICITY
                val_map[cur] = ir_CALL_3(IR_ADDR, ir_CONST_ADDR(helper),
                                         thx_ref, ir_CONST_ADDR(rt), anon_val_buf);
#else
                val_map[cur] = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(helper),
                                         ir_CONST_ADDR(rt), anon_val_buf);
#endif
                {
                    ir_ref if_null = ir_IF(ir_EQ(val_map[cur], ir_CONST_ADDR(NULL)));
                    ir_IF_TRUE_cold(if_null);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_null);
                }
                break;
            }

            case JIR_BLESS: {
                ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_bless),
                               thx_ref, val_map[ins->op1], val_map[ins->op2],
                               ir_CONST_ADDR(ins->imm_ptr));
#else
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_bless),
                               val_map[ins->op1], val_map[ins->op2],
                               ir_CONST_ADDR(ins->imm_ptr));
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                val_map[cur] = val_map[ins->op1];
                break;
            }

            case JIR_DIV_I64_GUARDED:
            case JIR_MOD_I64_GUARDED: {
                ir_ref a = val_map[ins->op1];
                ir_ref b = val_map[ins->op2];
                ir_ref if_z = ir_IF(ir_EQ(b, ir_CONST_I64(0)));
                ir_ref if_min, both_min;
                ir_IF_TRUE_cold(if_z);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_z);
                both_min = ir_AND_B(ir_EQ(a, ir_CONST_I64(IV_MIN)),
                                    ir_EQ(b, ir_CONST_I64(-1)));
                if_min = ir_IF(both_min);
                ir_IF_TRUE_cold(if_min);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_min);
                val_map[cur] = (ins->op == JIR_DIV_I64_GUARDED)
                               ? ir_DIV_I64(a, b) : ir_MOD_I64(a, b);
                break;
            }

            case JIR_ADD_F64:
                val_map[cur] = ir_ADD_D(val_map[ins->op1], val_map[ins->op2]);
                break;
            case JIR_SUB_F64:
                val_map[cur] = ir_SUB_D(val_map[ins->op1], val_map[ins->op2]);
                break;
            case JIR_MUL_F64:
                val_map[cur] = ir_MUL_D(val_map[ins->op1], val_map[ins->op2]);
                break;
            case JIR_NEG_F64:
                val_map[cur] = ir_NEG_D(val_map[ins->op1]);
                break;
            case JIR_DIV_F64_GUARDED: {
                ir_ref a = val_map[ins->op1];
                ir_ref b = val_map[ins->op2];
                ir_ref if_z = ir_IF(ir_EQ(b, ir_CONST_DOUBLE(0.0)));
                ir_IF_TRUE_cold(if_z);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_z);
                val_map[cur] = ir_DIV_D(a, b);
                break;
            }

            case JIR_I64_TO_F64:
                val_map[cur] = ir_INT2D(val_map[ins->op1]);
                break;
            case JIR_CMP_I64:
            case JIR_CMP_F64:
                val_map[cur] = jit_emit_cmp(ctx, ins->cmp_op,
                                            val_map[ins->op1], val_map[ins->op2]);
                break;
            case JIR_NOT_BOOL:
                val_map[cur] = ir_EQ(val_map[ins->op1], ir_CONST_BOOL(0));
                break;

            case JIR_CHECK_SIG: {
                ir_ref sig = ir_LOAD_I32(JIT_PL_ADDR(thx_ref, sig_pending));
                ir_ref if_sig = ir_IF(ir_NE(sig, ir_CONST_I32(0)));
                ir_IF_TRUE_cold(if_sig);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_sig);
                break;
            }

            case JIR_ARY_AV:
                val_map[cur] = iter_av;
                break;
            case JIR_ARY_BASE:
                val_map[cur] = ary_base_ref;
                break;
            case JIR_ARY_FILL:
                val_map[cur] = ary_fill_ref;
                break;

            case JIR_LIST_BASE:
                val_map[cur] = list_base_ref;
                break;
            case JIR_LIST_COUNT:
                val_map[cur] = list_cnt_ref;
                break;

            case JIR_LOAD_ITER_ELEM:
            case JIR_LOAD_LIST_ELEM: {
                ir_ref base_p = (ins->op == JIR_LOAD_LIST_ELEM) ? list_base_ref : ary_base_ref;
                ir_ref ix_val = (ins->op == JIR_LOAD_LIST_ELEM) ? val_map[ins->op2] : val_map[ins->op1];
                ir_ref elem = ir_LOAD_A(ir_ADD_A(base_p,
                                                 ir_SHL_A(ir_BITCAST_A(ix_val), ir_CONST_ADDR(3))));
                ir_ref if_null = ir_IF(ir_EQ(elem, ir_CONST_ADDR(NULL)));
                ir_IF_TRUE_cold(if_null);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_null);
                if (ins->op == JIR_LOAD_ITER_ELEM && cg->fn->num_perl_call_sites > 0) {
#ifdef MULTIPLICITY
                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_pin_loop_elem), thx_ref, elem);
#else
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_pin_loop_elem), elem);
#endif
                }
                val_map[cur] = elem;
                break;
            }

            case JIR_RV_TO_HV:
            case JIR_RV_TO_AV: {
                bool is_hv = (ins->op == JIR_RV_TO_HV);
                bool is_wr = (!is_hv && (ins->imm_u8 & 2)) ? TRUE : FALSE;
                U32 pmask = is_hv ? JIT_HV_PLAIN_MASK
                                  : (is_wr ? JIT_AV_WRITE_MASK : JIT_AV_PLAIN_MASK);
                U32 pexpt = is_hv ? JIT_HV_PLAIN_EXPECT
                                  : (is_wr ? JIT_AV_WRITE_EXPECT : JIT_AV_PLAIN_EXPECT);
                ir_ref sv = val_map[ins->op1];
                ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref if_rok = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                                            ir_CONST_U32(SVf_ROK)));
                ir_ref rv, rvf, if_type, if_obj, end_obj_ok, end_not_obj;

                ir_IF_TRUE_cold(if_rok);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_rok);

                rv  = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
                rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
                if_type = ir_IF(ir_NE(ir_AND_U32(rvf, ir_CONST_U32(pmask)), ir_CONST_U32(pexpt)));
                ir_IF_TRUE_cold(if_type);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_type);

                if_obj = ir_IF(ir_NE(ir_AND_U32(rvf, ir_CONST_U32(SVs_OBJECT)), ir_CONST_U32(0)));
                ir_IF_TRUE_cold(if_obj);
                {
                    ir_ref stash = ir_LOAD_A(ir_ADD_OFFSET(
                        ir_LOAD_A(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_ANY)),
                        (intptr_t)JIT_OFF_XPVMG_STASH));
                    ir_ref if_st = ir_IF(ir_NE(stash, ir_CONST_ADDR(NULL)));
                    ir_ref end_st_ok, end_no_st;
                    ir_IF_TRUE(if_st);
                    {
                        ir_ref stf = ir_LOAD_U32(ir_ADD_OFFSET(stash, (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref if_amg = ir_IF(ir_NE(ir_AND_U32(stf, ir_CONST_U32(SVf_AMAGIC)),
                                                    ir_CONST_U32(0)));
                        ir_IF_TRUE_cold(if_amg);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_amg);
                        end_st_ok = ir_END();
                    }
                    ir_IF_FALSE(if_st);
                    end_no_st = ir_END();
                    ir_MERGE_2(end_st_ok, end_no_st);
                    end_obj_ok = ir_END();
                }
                ir_IF_FALSE(if_obj);
                end_not_obj = ir_END();
                ir_MERGE_2(end_obj_ok, end_not_obj);
                val_map[cur] = rv;
                break;
            }

            case JIR_HV_FETCH_CONST: {
                SV *key_sv = (SV *)ins->imm_ptr;
                HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(key_sv));
                val_map[cur] = jit_emit_hv_fetch(
                    ctx, thx_ref, reg, ins, &cg->fn->snaps[ins->snap_id],
                    val_map[ins->op1], ir_CONST_ADDR(key_sv),
                    ir_CONST_ADDR(hek), ir_CONST_U32(hek->hek_hash),
                    FALSE, live_buf, scratch_sv_slot, val_map);
                break;
            }

            case JIR_HV_FETCH_DYN: {
                if (ins->imm_u32 == JIT_DYN_KEY_RUNTIME) {
                    ir_ref key_sv = val_map[ins->op2];
                    ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                    ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                                   thx_ref, val_map[ins->op1], key_sv,
                                   ir_CONST_U32(0), scratch_sv_slot);
#else
                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                                   val_map[ins->op1], key_sv,
                                   ir_CONST_U32(0), scratch_sv_slot);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    {
                        ir_ref res_sv = ir_LOAD_A(scratch_sv_slot);
                        if (ins->imm_u8) {
                            ir_ref if_undef = ir_IF(ir_EQ(res_sv, JIT_PL_ADDR(thx_ref, sv_undef)));
                            ir_IF_TRUE_cold(if_undef);
                            jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                    &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                            ir_IF_FALSE(if_undef);
                        }
                        val_map[cur] = res_sv;
                    }
                }
                else {
                    ir_ref dk_ptr = ir_ADD_OFFSET(dyn_key_buf, (intptr_t)(ins->imm_u32 * sizeof(JitDynKey)));
                    ir_ref target_hek = ir_LOAD_A(ir_ADD_OFFSET(dk_ptr, (intptr_t)offsetof(JitDynKey, shared_hek)));
                    ir_ref hash_u32   = ir_LOAD_U32(ir_ADD_OFFSET(dk_ptr, (intptr_t)offsetof(JitDynKey, hash)));
                    val_map[cur] = jit_emit_hv_fetch(
                        ctx, thx_ref, reg, ins, &cg->fn->snaps[ins->snap_id],
                        val_map[ins->op1], val_map[ins->op2],
                        target_hek, hash_u32, TRUE, live_buf, scratch_sv_slot, val_map);
                }
                break;
            }

            case JIR_AV_FETCH: {
                bool is_defer = (ins->imm_u8 & 1) ? TRUE : FALSE;
                bool is_wr    = (ins->imm_u8 & 2) ? TRUE : FALSE;
                ir_ref av = val_map[ins->op1];
                ir_ref idx = val_map[ins->op2];
                ir_ref fill, if_inb;
                ir_ref ok_ends[3], ok_vals[3];
                uint32_t n_ok = 0;

                if (is_wr) {
                    ir_ref avf = ir_LOAD_U32(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref if_bad_av = ir_IF(ir_NE(ir_AND_U32(avf, ir_CONST_U32(JIT_AV_WRITE_MASK)),
                                                   ir_CONST_U32(JIT_AV_WRITE_EXPECT)));
                    ir_IF_TRUE_cold(if_bad_av);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_bad_av);
                }
                fill = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_ANY)),
                                                 (intptr_t)JIT_OFF_XPVAV_FILL));
                if_inb = ir_IF(ir_AND_B(ir_GE(fill, ir_CONST_I64(0)), ir_ULE(idx, fill)));

                ir_IF_TRUE(if_inb);
                {
                    ir_ref arr = ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_AV_ARRAY));
                    ir_ref elem = ir_LOAD_A(ir_ADD_A(arr, ir_SHL_A(ir_BITCAST_A(idx), ir_CONST_ADDR(3))));
                    ir_ref if_null = ir_IF(ir_EQ(elem, ir_CONST_ADDR(NULL)));
                    ir_IF_TRUE_cold(if_null);
                    if (is_defer) {
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    }
                    else {
                        ok_ends[n_ok] = ir_END();
                        ok_vals[n_ok] = JIT_PL_ADDR(thx_ref, sv_undef);
                        n_ok++;
                    }
                    ir_IF_FALSE(if_null);
                    ok_ends[n_ok] = ir_END();
                    ok_vals[n_ok] = elem;
                    n_ok++;
                }
                ir_IF_FALSE(if_inb);
                if (is_defer) {
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                }
                else {
                    ir_ref if_neg = ir_IF(ir_LT(idx, ir_CONST_I64(0)));
                    ir_IF_TRUE_cold(if_neg);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_neg);
                    ok_ends[n_ok] = ir_END();
                    ok_vals[n_ok] = JIT_PL_ADDR(thx_ref, sv_undef);
                    n_ok++;
                }
                if (n_ok == 1) {
                    ir_BEGIN(ok_ends[0]);
                    val_map[cur] = ok_vals[0];
                }
                else {
                    ir_MERGE_N(n_ok, ok_ends);
                    val_map[cur] = ir_PHI_N(IR_ADDR, n_ok, ok_vals);
                }
                break;
            }

            case JIR_UNBOX_IV: {
                ir_ref sv = val_map[ins->op1];
                ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref if_bad = ir_IF(ir_NE(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK | SVf_NOK)),
                                            ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
                ir_IF_TRUE_cold(if_bad);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_bad);
                val_map[cur] = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                                                         (intptr_t)JIT_OFF_XPVIV_IV));
                break;
            }

            case JIR_UNBOX_NV: {
                ir_ref sv = val_map[ins->op1];
                ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref if_nv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_NV_MASK)),
                                           ir_CONST_U32(JIT_SV_READ_NV_EXPECT)));
                if (ins->imm_u8 & 1) {
                    ir_IF_FALSE_cold(if_nv);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_TRUE(if_nv);
                    val_map[cur] = ir_LOAD_D(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                                                           (intptr_t)JIT_OFF_XPVNV_NV));
                }
                else {
                    ir_ref ok_ends[2], ok_vals[2];
                    ir_IF_TRUE(if_nv);
                    {
                        ir_ref d = ir_LOAD_D(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                                                           (intptr_t)JIT_OFF_XPVNV_NV));
                        ok_ends[0] = ir_END();
                        ok_vals[0] = d;
                    }
                    ir_IF_FALSE(if_nv);
                    {
                        ir_ref if_iv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK)),
                                                   ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
                        ir_IF_TRUE(if_iv);
                        {
                            ir_ref iv = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                                                                  (intptr_t)JIT_OFF_XPVIV_IV));
                            if (!(ins->imm_u8 & 2)) {
                                ir_ref too_big = ir_OR_B(ir_GT(iv, ir_CONST_I64(9007199254740992LL)),
                                                         ir_LT(iv, ir_CONST_I64(-9007199254740992LL)));
                                ir_ref if_big = ir_IF(too_big);
                                ir_IF_TRUE_cold(if_big);
                                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                                ir_IF_FALSE(if_big);
                            }
                            ok_ends[1] = ir_END();
                            ok_vals[1] = ir_INT2D(iv);
                        }
                        ir_IF_FALSE(if_iv);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    }
                    ir_MERGE_2(ok_ends[0], ok_ends[1]);
                    val_map[cur] = ir_PHI_2(IR_DOUBLE, ok_vals[0], ok_vals[1]);
                }
                break;
            }

            case JIR_SV_DEFINED: {
                ir_ref sv = val_map[ins->op1];
                ir_ref ok_ends[3], ok_vals[3];
                int n_ok = 0;
                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_ref if_kb = ir_IF(ir_EQ(sv, ir_LOAD_A(cg->kb_sv_slot)));
                    ir_IF_TRUE(if_kb);
                    ok_ends[n_ok] = ir_END();
                    ok_vals[n_ok] = ir_CONST_BOOL(1);
                    n_ok++;
                    ir_IF_FALSE(if_kb);
                }
                {
                    ir_ref if_undef = ir_IF(ir_EQ(sv, JIT_PL_ADDR(thx_ref, sv_undef)));
                    ir_IF_TRUE(if_undef);
                    ok_ends[n_ok] = ir_END();
                    ok_vals[n_ok] = ir_CONST_BOOL(0);
                    n_ok++;
                    ir_IF_FALSE(if_undef);
                    {
                        ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref bad = ir_OR_B(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)),
                                             ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK)), ir_CONST_U32(SVt_PVCV)));
                        ir_ref if_bad = ir_IF(bad);
                        ir_IF_TRUE_cold(if_bad);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_bad);
                        ok_ends[n_ok] = ir_END();
                        ok_vals[n_ok] = ir_NE(ir_AND_U32(f, ir_CONST_U32(SVf_OK)), ir_CONST_U32(0));
                        n_ok++;
                    }
                }
                ir_MERGE_N(n_ok, ok_ends);
                val_map[cur] = ir_PHI_N(IR_BOOL, n_ok, ok_vals);
                break;
            }

            case JIR_SV_TRUTHY: {
                ir_ref sv = val_map[ins->op1];
                ir_ref ok_ends[10], ok_vals[10];
                int n_ok = 0;
                ir_ref if_imm_f, if_yes, f, if_iv, if_nv, if_pok, if_cur_z, if_c0, if_null, if_rok;
                ir_ref pv_cur, pvx, b0;

                if (ins->op1 >= 0 && cg->fn->insns[ins->op1].op == JIR_ENTRY_VAR) {
                    U16 rv = (U16)cg->fn->insns[ins->op1].imm_i64;
                    if (rv < cg->fn->num_vars && cg->ro_truthy_vals[rv] != IR_UNUSED) {
                        ir_ref cached = cg->ro_truthy_vals[rv];
                        ir_ref c_ok = ir_NE(cached, ir_CONST_U8(0));
                        if (cg->ro_clean_slot != IR_UNUSED) {
                            c_ok = ir_AND_B(ir_NE(ir_LOAD_U8(cg->ro_clean_slot), ir_CONST_U8(0)),
                                            c_ok);
                        }
                        {
                            ir_ref if_c = ir_IF(c_ok);
                            ir_IF_TRUE(if_c);
                            ok_ends[n_ok] = ir_END();
                            ok_vals[n_ok] = ir_EQ(cached, ir_CONST_U8(2));
                            n_ok++;
                            ir_IF_FALSE_cold(if_c);
                        }
                    }
                }

                if_imm_f = ir_IF(ir_OR_B(ir_EQ(sv, JIT_PL_ADDR(thx_ref, sv_undef)),
                                         ir_EQ(sv, JIT_PL_ADDR(thx_ref, sv_no))));
                ir_IF_TRUE(if_imm_f);
                ok_ends[n_ok] = ir_END();
                ok_vals[n_ok] = ir_CONST_BOOL(0);
                n_ok++;
                ir_IF_FALSE(if_imm_f);

                if_yes = ir_IF(ir_EQ(sv, JIT_PL_ADDR(thx_ref, sv_yes)));
                ir_IF_TRUE(if_yes);
                ok_ends[n_ok] = ir_END();
                ok_vals[n_ok] = ir_CONST_BOOL(1);
                n_ok++;
                ir_IF_FALSE(if_yes);

                f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                /* Check SVf_POK/SVf_NOK-free IV first, then SVf_POK-free NV (dualvars use PV). */
                if_iv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK | SVf_POK | SVf_NOK)),
                                    ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
                ir_IF_TRUE(if_iv);
                {
                    ir_ref iv = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                                                           (intptr_t)JIT_OFF_XPVIV_IV));
                    ok_ends[n_ok] = ir_END();
                    ok_vals[n_ok] = ir_NE(iv, ir_CONST_I64(0));
                    n_ok++;
                }
                ir_IF_FALSE(if_iv);

                if_nv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_NV_MASK | SVf_POK)),
                                    ir_CONST_U32(JIT_SV_READ_NV_EXPECT)));
                ir_IF_TRUE(if_nv);
                {
                    ir_ref dv = ir_LOAD_D(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                                                         (intptr_t)JIT_OFF_XPVNV_NV));
                    ok_ends[n_ok] = ir_END();
                    ok_vals[n_ok] = ir_NE(dv, ir_CONST_DOUBLE(0.0));
                    n_ok++;
                }
                ir_IF_FALSE(if_nv);

                /* Plain SVf_POK (including dualvars with SVf_POK): "" and "0" are false, else true. */
                if_pok = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVf_POK | SVs_GMG | SVf_ROK)),
                                     ir_CONST_U32(SVf_POK)));
                ir_IF_TRUE(if_pok);
                pv_cur = ir_LOAD_U64(ir_ADD_OFFSET(
                    ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                    (intptr_t)JIT_OFF_XPV_CUR));
                if_cur_z = ir_IF(ir_EQ(pv_cur, ir_CONST_U64(0)));
                ir_IF_TRUE(if_cur_z);
                ok_ends[n_ok] = ir_END();
                ok_vals[n_ok] = ir_CONST_BOOL(0);
                n_ok++;
                ir_IF_FALSE(if_cur_z);
                if_c0 = ir_IF(ir_EQ(pv_cur, ir_CONST_U64(1)));
                ir_IF_TRUE(if_c0);
                pvx = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_PVX));
                b0 = ir_LOAD_U8(pvx);
                ok_ends[n_ok] = ir_END();
                ok_vals[n_ok] = ir_NE(b0, ir_CONST_U8('0'));
                n_ok++;
                ir_IF_FALSE(if_c0);
                ok_ends[n_ok] = ir_END();
                ok_vals[n_ok] = ir_CONST_BOOL(1);
                n_ok++;
                ir_IF_FALSE(if_pok);

                if_null = ir_IF(ir_AND_B(
                    ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVf_OK | SVs_GMG)), ir_CONST_U32(0)),
                    ir_ULE(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK)), ir_CONST_U32(SVt_PVMG))));
                ir_IF_TRUE(if_null);
                ok_ends[n_ok] = ir_END();
                ok_vals[n_ok] = ir_CONST_BOOL(0);
                n_ok++;
                ir_IF_FALSE(if_null);

                if_rok = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                                     ir_CONST_U32(SVf_ROK)));
                ir_IF_TRUE(if_rok);
                {
                    ir_ref rv = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
                    ir_ref rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref if_obj = ir_IF(ir_NE(ir_AND_U32(rvf, ir_CONST_U32(SVs_OBJECT)), ir_CONST_U32(0)));
                    ir_IF_TRUE_cold(if_obj);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_obj);
                    ok_ends[n_ok] = ir_END();
                    ok_vals[n_ok] = ir_CONST_BOOL(1);
                    n_ok++;
                }
                ir_IF_FALSE(if_rok);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);

                ir_MERGE_N(n_ok, ok_ends);
                val_map[cur] = ir_PHI_N(IR_BOOL, n_ok, ok_vals);
                break;
            }

            case JIR_SV_STORE_IV:
            case JIR_SV_STORE_NV:
                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                }
                jit_emit_sv_store(ctx, thx_ref, reg, (U16)ins->snap_id,
                                  &cg->fn->snaps[ins->snap_id],
                                  (ins->op == JIR_SV_STORE_NV),
                                  val_map[ins->op1], val_map[ins->op2],
                                  live_buf, val_map);
                break;

            case JIR_AV_STORE_IV:
            case JIR_AV_STORE_NV: {
                bool is_nv = (ins->op == JIR_AV_STORE_NV);
                ir_ref av  = val_map[ins->op1];
                ir_ref idx = val_map[ins->op2];
                ir_ref val = val_map[ins->op3];
                ir_ref avf = ir_LOAD_U32(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref fill = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_ANY)),
                                                        (intptr_t)JIT_OFF_XPVAV_FILL));
                ir_ref fast_ok = ir_AND_B(
                    ir_EQ(ir_AND_U32(avf, ir_CONST_U32(JIT_AV_WRITE_MASK)), ir_CONST_U32(JIT_AV_WRITE_EXPECT)),
                    ir_AND_B(ir_GE(fill, ir_CONST_I64(0)), ir_ULE(idx, fill)));
                ir_ref if_fast = ir_IF(fast_ok);
                ir_ref end_fast, end_slow;

                ir_IF_TRUE(if_fast);
                {
                    ir_ref arr  = ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_AV_ARRAY));
                    ir_ref elem = ir_LOAD_A(ir_ADD_A(arr, ir_SHL_A(ir_BITCAST_A(idx), ir_CONST_ADDR(3))));
                    ir_ref if_elem = ir_IF(ir_NE(elem, ir_CONST_ADDR(NULL)));
                    ir_ref end_hit, end_miss;
                    ir_IF_TRUE(if_elem);
                    jit_emit_sv_store(ctx, thx_ref, reg, (U16)ins->snap_id,
                                      &cg->fn->snaps[ins->snap_id], is_nv, elem, val,
                                      live_buf, val_map);
                    end_hit = ir_END();
                    ir_IF_FALSE_cold(if_elem);
                    {
                        void *helper = is_nv ? (void *)jit_av_store_nv : (void *)jit_av_store_iv;
                        ir_ref iav = (cg->fn->kind == JIT_LOOP_PATTERN_B) ? iter_av : ir_CONST_ADDR(NULL);
                        ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                        ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(helper), thx_ref, av, idx, val, iav);
#else
                        ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(helper), av, idx, val, iav);
#endif
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_fail);
                        end_miss = ir_END();
                    }
                    ir_MERGE_2(end_hit, end_miss);
                    end_fast = ir_END();
                }
                ir_IF_FALSE_cold(if_fast);
                {
                    void *helper = is_nv ? (void *)jit_av_store_nv : (void *)jit_av_store_iv;
                    ir_ref iav = (cg->fn->kind == JIT_LOOP_PATTERN_B) ? iter_av : ir_CONST_ADDR(NULL);
                    ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                    ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(helper), thx_ref, av, idx, val, iav);
#else
                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(helper), av, idx, val, iav);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    end_slow = ir_END();
                }
                ir_MERGE_2(end_fast, end_slow);
                break;
            }

            case JIR_AV_STORE_SV: {
                ir_ref iav = (cg->fn->kind == JIT_LOOP_PATTERN_B) ? iter_av : ir_CONST_ADDR(NULL);
                ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_av_store_sv),
                               thx_ref, val_map[ins->op1], val_map[ins->op2],
                               val_map[ins->op3], iav);
#else
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_av_store_sv),
                               val_map[ins->op1], val_map[ins->op2],
                               val_map[ins->op3], iav);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                break;
            }

            case JIR_HV_STORE_CONST_SV:
            case JIR_HV_STORE_DYN_SV: {
                bool is_dyn = (ins->op == JIR_HV_STORE_DYN_SV);
                ir_ref hv   = val_map[ins->op1];
                ir_ref val  = is_dyn ? val_map[ins->op3] : val_map[ins->op2];
                ir_ref key_sv, hash_u32, ok, if_fail;
                if (is_dyn) {
                    key_sv = val_map[ins->op2];
                    if (ins->imm_u32 == JIT_DYN_KEY_RUNTIME) {
                        hash_u32 = ir_CONST_U32(0);
                    }
                    else {
                        ir_ref dk_ptr = ir_ADD_OFFSET(dyn_key_buf,
                                                      (intptr_t)(ins->imm_u32 * sizeof(JitDynKey)));
                        hash_u32 = ir_LOAD_U32(ir_ADD_OFFSET(dk_ptr,
                                                             (intptr_t)offsetof(JitDynKey, hash)));
                    }
                }
                else {
                    SV *ksv = (SV *)ins->imm_ptr;
                    HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(ksv));
                    key_sv   = ir_CONST_ADDR(ksv);
                    hash_u32 = ir_CONST_U32(hek->hek_hash);
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_store_sv),
                               thx_ref, hv, key_sv, hash_u32, val);
#else
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_store_sv),
                               hv, key_sv, hash_u32, val);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                break;
            }

            case JIR_HV_DELETE_CONST:
            case JIR_HV_DELETE_DYN: {
                bool is_dyn   = (ins->op == JIR_HV_DELETE_DYN);
                bool want_val = (ins->imm_u8 != 0);
                ir_ref hv     = val_map[ins->op1];
                ir_ref key_sv, hash_u32, ok, if_fail;
                if (is_dyn) {
                    key_sv = val_map[ins->op2];
                    if (ins->imm_u32 == JIT_DYN_KEY_RUNTIME) {
                        hash_u32 = ir_CONST_U32(0);
                    }
                    else {
                        ir_ref dk_ptr = ir_ADD_OFFSET(dyn_key_buf,
                                                      (intptr_t)(ins->imm_u32 * sizeof(JitDynKey)));
                        hash_u32 = ir_LOAD_U32(ir_ADD_OFFSET(dk_ptr,
                                                             (intptr_t)offsetof(JitDynKey, hash)));
                    }
                }
                else {
                    SV *ksv = (SV *)ins->imm_ptr;
                    HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(ksv));
                    key_sv   = ir_CONST_ADDR(ksv);
                    hash_u32 = ir_CONST_U32(hek->hek_hash);
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_6(IR_BOOL, ir_CONST_ADDR(jit_hv_delete_safe),
                               thx_ref, hv, key_sv, hash_u32,
                               ir_CONST_BOOL(want_val ? 1 : 0), scratch_sv_slot);
#else
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_delete_safe),
                               hv, key_sv, hash_u32,
                               ir_CONST_BOOL(want_val ? 1 : 0), scratch_sv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                if (want_val) {
                    val_map[cur] = ir_LOAD_A(scratch_sv_slot);
                }
                break;
            }

            case JIR_HV_STORE_CONST_IV:
            case JIR_HV_STORE_CONST_NV:
            case JIR_HV_STORE_DYN_IV:
            case JIR_HV_STORE_DYN_NV: {
                bool is_nv  = (ins->op == JIR_HV_STORE_CONST_NV || ins->op == JIR_HV_STORE_DYN_NV);
                bool is_dyn = (ins->op == JIR_HV_STORE_DYN_IV || ins->op == JIR_HV_STORE_DYN_NV);
                ir_ref hv   = val_map[ins->op1];
                ir_ref val  = is_dyn ? val_map[ins->op3] : val_map[ins->op2];
                ir_ref key_sv, target_hek, hash_u32, hv_arr, if_no_arr;
                ir_ref end_hit[4], end_fb1, end_fb2;
                if (is_dyn && ins->imm_u32 == JIT_DYN_KEY_RUNTIME) {
                    void *helper = is_nv ? (void *)jit_hv_store_nv : (void *)jit_hv_store_iv;
                    ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                    ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(helper),
                                   thx_ref, hv, val_map[ins->op2], ir_CONST_U32(0), val);
#else
                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(helper),
                                   hv, val_map[ins->op2], ir_CONST_U32(0), val);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    break;
                }
                if (is_dyn) {
                    ir_ref dk_ptr = ir_ADD_OFFSET(dyn_key_buf, (intptr_t)(ins->imm_u32 * sizeof(JitDynKey)));
                    key_sv     = val_map[ins->op2];
                    target_hek = ir_LOAD_A(ir_ADD_OFFSET(dk_ptr, (intptr_t)offsetof(JitDynKey, shared_hek)));
                    hash_u32   = ir_LOAD_U32(ir_ADD_OFFSET(dk_ptr, (intptr_t)offsetof(JitDynKey, hash)));
                }
                else {
                    SV *ksv = (SV *)ins->imm_ptr;
                    HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(ksv));
                    key_sv     = ir_CONST_ADDR(ksv);
                    target_hek = ir_CONST_ADDR(hek);
                    hash_u32   = ir_CONST_U32(hek->hek_hash);
                }

                hv_arr = ir_LOAD_A(ir_ADD_OFFSET(hv, (intptr_t)JIT_OFF_HV_ARRAY));
                if_no_arr = ir_IF(ir_EQ(hv_arr, ir_CONST_ADDR(NULL)));
                ir_IF_TRUE_cold(if_no_arr);
                {
                    void *helper = is_nv ? (void *)jit_hv_store_nv : (void *)jit_hv_store_iv;
                    ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                    ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(helper), thx_ref, hv, key_sv, hash_u32, val);
#else
                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(helper), hv, key_sv, hash_u32, val);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    end_fb1 = ir_END();
                }
                ir_IF_FALSE(if_no_arr);
                {
                    ir_ref hv_max = ir_LOAD_A(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(hv, (intptr_t)JIT_OFF_SV_ANY)),
                                                            (intptr_t)JIT_OFF_XPVHV_MAX));
                    ir_ref bucket_idx = ir_AND_A(ir_ZEXT_A(hash_u32), hv_max);
                    ir_ref he     = ir_LOAD_A(ir_ADD_A(hv_arr, ir_SHL_A(bucket_idx, ir_CONST_ADDR(3))));
                    ir_ref end_null[4];
                    uint32_t step;

                    for (step = 0; step < 4; step++) {
                        ir_ref if_null, he_hek, cond_hit, if_hit, vsv;
                        if_null = ir_IF(ir_EQ(he, ir_CONST_ADDR(NULL)));
                        ir_IF_TRUE(if_null);
                        end_null[step] = ir_END();
                        ir_IF_FALSE(if_null);

                        he_hek = ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_HEK));
                        cond_hit = is_dyn
                            ? ir_AND_B(ir_NE(target_hek, ir_CONST_ADDR(NULL)), ir_EQ(he_hek, target_hek))
                            : ir_EQ(he_hek, target_hek);
                        if_hit = ir_IF(cond_hit);
                        ir_IF_TRUE(if_hit);
                        vsv = ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_VAL));
                        jit_emit_sv_store(ctx, thx_ref, reg, (U16)ins->snap_id,
                                          &cg->fn->snaps[ins->snap_id], is_nv, vsv, val,
                                          live_buf, val_map);
                        end_hit[step] = ir_END();
                        ir_IF_FALSE(if_hit);
                        he = ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_NEXT));
                    }
                    {
                        ir_ref fb_ends[5];
                        void *helper = is_nv ? (void *)jit_hv_store_nv : (void *)jit_hv_store_iv;
                        ir_ref ok, if_fail;
                        for (step = 0; step < 4; step++) {
                            fb_ends[step] = end_null[step];
                        }
                        fb_ends[4] = ir_END();
                        ir_MERGE_N(5, fb_ends);
#ifdef MULTIPLICITY
                        ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(helper), thx_ref, hv, key_sv, hash_u32, val);
#else
                        ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(helper), hv, key_sv, hash_u32, val);
#endif
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_fail);
                        end_fb2 = ir_END();
                    }
                }
                {
                    ir_ref all_ends[6];
                    all_ends[0] = end_fb1;
                    all_ends[1] = end_fb2;
                    all_ends[2] = end_hit[0];
                    all_ends[3] = end_hit[1];
                    all_ends[4] = end_hit[2];
                    all_ends[5] = end_hit[3];
                    ir_MERGE_N(6, all_ends);
                }
                break;
            }

            case JIR_GUARD_OBJ_STASH: {
                ir_ref sv = val_map[ins->op1];
                ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref if_rok = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                                            ir_CONST_U32(SVf_ROK)));
                ir_ref rv, rvf, if_obj, stash, if_st;
                ir_IF_TRUE_cold(if_rok);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_rok);

                rv = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
                rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
                if_obj = ir_IF(ir_EQ(ir_AND_U32(rvf, ir_CONST_U32(SVs_OBJECT)),
                                     ir_CONST_U32(0)));
                ir_IF_TRUE_cold(if_obj);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_obj);

                stash = ir_LOAD_A(ir_ADD_OFFSET(
                    ir_LOAD_A(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_ANY)),
                    (intptr_t)JIT_OFF_XPVMG_STASH));
                if_st = ir_IF(ir_NE(stash, ir_CONST_ADDR(ins->imm_ptr)));
                ir_IF_TRUE_cold(if_st);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_st);
                break;
            }

            case JIR_OBJ_FIELD: {
#ifdef ObjectFIELDS
                ir_ref sv = val_map[ins->op1];
                ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref if_rok = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                                            ir_CONST_U32(SVf_ROK)));
                ir_ref obj, of, if_obj, obj_any, stash, if_st, maxf, if_maxf, flds, fld, if_fld;
                ir_IF_TRUE_cold(if_rok);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_rok);

                obj = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
                if (has_written_obj_field && self_obj_ref != IR_UNUSED) {
                    ir_ref if_self_alias = ir_IF(ir_EQ(obj, self_obj_ref));
                    ir_IF_TRUE_cold(if_self_alias);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_self_alias);
                }
                of  = ir_LOAD_U32(ir_ADD_OFFSET(obj, (intptr_t)JIT_OFF_SV_FLAGS));
                if_obj = ir_IF(ir_NE(ir_AND_U32(of, ir_CONST_U32(SVTYPEMASK | SVs_OBJECT)),
                                     ir_CONST_U32(SVt_PVOBJ | SVs_OBJECT)));
                ir_IF_TRUE_cold(if_obj);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_obj);

                obj_any = ir_LOAD_A(ir_ADD_OFFSET(obj, (intptr_t)JIT_OFF_SV_ANY));
                stash   = ir_LOAD_A(ir_ADD_OFFSET(obj_any, (intptr_t)JIT_OFF_XPVMG_STASH));
                if_st   = ir_IF(ir_NE(stash, ir_CONST_ADDR(ins->imm_ptr)));
                ir_IF_TRUE_cold(if_st);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_st);

                maxf    = ir_LOAD_I64(ir_ADD_OFFSET(obj_any, (intptr_t)JIT_OFF_XPVOBJ_MAXFIELD));
                if_maxf = ir_IF(ir_UGT(ir_CONST_I64((I64)ins->imm_u32), maxf));
                ir_IF_TRUE_cold(if_maxf);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_maxf);

                flds   = ir_LOAD_A(ir_ADD_OFFSET(obj_any, (intptr_t)JIT_OFF_XPVOBJ_FIELDS));
                fld    = ir_LOAD_A(ir_ADD_OFFSET(flds, (intptr_t)(ins->imm_u32 * sizeof(SV *))));
                if_fld = ir_IF(ir_EQ(fld, ir_CONST_ADDR(NULL)));
                ir_IF_TRUE_cold(if_fld);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fld);
                val_map[cur] = fld;
#else
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                val_map[cur] = JIT_PL_ADDR(thx_ref, sv_undef);
#endif
                break;
            }

            case JIR_SV_LENGTH: {
                ir_ref sv = val_map[ins->op1];
                ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref if_pv = ir_IF(ir_EQ(ir_AND_U32(sf, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                           ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
                ir_ref end_fast, end_slow, val_fast, val_slow;
                ir_IF_TRUE(if_pv);
                val_fast = ir_LOAD_I64(ir_ADD_OFFSET(
                    ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                    (intptr_t)JIT_OFF_XPV_CUR));
                end_fast = ir_END();
                ir_IF_FALSE_cold(if_pv);
                {
                    ir_ref out_slot = scratch_iv_slot;
                    ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_length), thx_ref, sv, out_slot);
#else
                    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_length), sv, out_slot);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    val_slow = ir_LOAD_I64(out_slot);
                    end_slow = ir_END();
                }
                ir_MERGE_2(end_fast, end_slow);
                val_map[cur] = ir_PHI_2(IR_I64, val_fast, val_slow);
                break;
            }

            case JIR_CMP_STR: {
                ir_ref a = val_map[ins->op1];
                ir_ref b = val_map[ins->op2];
                if (ins->cmp_op == JCMP_EQ || ins->cmp_op == JCMP_NE) {
                    bool is_eq = (ins->cmp_op == JCMP_EQ);
                    const JitIns *ia = &cg->fn->insns[ins->op1];
                    const JitIns *ib = &cg->fn->insns[ins->op2];
                    SV *c_sv = NULL;
                    ir_ref dyn_sv = IR_UNUSED;
                    if (ib->op == JIR_CONST_SV && ib->imm_ptr
                        && SvREADONLY((SV *)ib->imm_ptr)
                        && (SvFLAGS((SV *)ib->imm_ptr) & JIT_SV_READ_PV_MASK) == JIT_SV_READ_PV_EXPECT
                        && SvCUR((SV *)ib->imm_ptr) <= 1) {
                        c_sv   = (SV *)ib->imm_ptr;
                        dyn_sv = a;
                    }
                    else if (ia->op == JIR_CONST_SV && ia->imm_ptr
                             && SvREADONLY((SV *)ia->imm_ptr)
                             && (SvFLAGS((SV *)ia->imm_ptr) & JIT_SV_READ_PV_MASK) == JIT_SV_READ_PV_EXPECT
                             && SvCUR((SV *)ia->imm_ptr) <= 1) {
                        c_sv   = (SV *)ia->imm_ptr;
                        dyn_sv = b;
                    }
                    if (c_sv) {
                        STRLEN clen = SvCUR(c_sv);
                        if (clen == 0) {
                            ir_ref ends[3], vals[3];
                            int n_e = 0;
                            if (cg->kb_sv_slot != IR_UNUSED) {
                                ir_ref if_kb = ir_IF(ir_EQ(dyn_sv, ir_LOAD_A(cg->kb_sv_slot)));
                                ir_IF_TRUE(if_kb);
                                vals[n_e] = ir_CONST_BOOL(is_eq ? 0 : 1);
                                ends[n_e] = ir_END();
                                n_e++;
                                ir_IF_FALSE_cold(if_kb);
                            }
                            {
                                ir_ref fd = ir_LOAD_U32(ir_ADD_OFFSET(dyn_sv, (intptr_t)JIT_OFF_SV_FLAGS));
                                ir_ref if_pv = ir_IF(ir_EQ(ir_AND_U32(fd, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                                           ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
                                ir_IF_TRUE(if_pv);
                                {
                                    ir_ref ld = ir_LOAD_I64(ir_ADD_OFFSET(
                                        ir_LOAD_A(ir_ADD_OFFSET(dyn_sv, (intptr_t)JIT_OFF_SV_ANY)),
                                        (intptr_t)JIT_OFF_XPV_CUR));
                                    vals[n_e] = is_eq ? ir_EQ(ld, ir_CONST_I64(0))
                                                      : ir_NE(ld, ir_CONST_I64(0));
                                    ends[n_e] = ir_END();
                                    n_e++;
                                }
                                ir_IF_FALSE_cold(if_pv);
                                {
                                    ir_ref out_slot = scratch_iv_slot;
                                    ir_ref ok, if_fail, cmp_v;
#ifdef MULTIPLICITY
                                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                                   thx_ref, a, b, out_slot);
#else
                                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                                   a, b, out_slot);
#endif
                                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                                    ir_IF_TRUE_cold(if_fail);
                                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                                    ir_IF_FALSE(if_fail);
                                    cmp_v     = ir_LOAD_I64(out_slot);
                                    vals[n_e] = jit_emit_cmp(ctx, ins->cmp_op, cmp_v, ir_CONST_I64(0));
                                    ends[n_e] = ir_END();
                                    n_e++;
                                }
                            }
                            ir_MERGE_N(n_e, ends);
                            val_map[cur] = ir_PHI_N(IR_BOOL, n_e, vals);
                        }
                        else {
                            U8 cbyte = (U8)SvPVX_const(c_sv)[0];
                            ir_ref ends[4], vals[4];
                            int n_e = 0;
                            if (cg->kb_sv_slot != IR_UNUSED) {
                                ir_ref if_kb = ir_IF(ir_EQ(dyn_sv, ir_LOAD_A(cg->kb_sv_slot)));
                                ir_IF_TRUE(if_kb);
                                {
                                    ir_ref kb = ir_LOAD_U8(cg->kb_byte_slot);
                                    vals[n_e] = is_eq ? ir_EQ(kb, ir_CONST_U8(cbyte))
                                                      : ir_NE(kb, ir_CONST_U8(cbyte));
                                    ends[n_e] = ir_END();
                                    n_e++;
                                }
                                ir_IF_FALSE_cold(if_kb);
                            }
                            {
                                ir_ref fd = ir_LOAD_U32(ir_ADD_OFFSET(dyn_sv, (intptr_t)JIT_OFF_SV_FLAGS));
                                ir_ref if_pv = ir_IF(ir_EQ(ir_AND_U32(fd, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                                           ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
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
                                        vals[n_e] = is_eq ? ir_EQ(b0, ir_CONST_U8(cbyte))
                                                          : ir_NE(b0, ir_CONST_U8(cbyte));
                                        ends[n_e] = ir_END();
                                        n_e++;
                                    }
                                    ir_IF_FALSE(if_len1);
                                    vals[n_e] = ir_CONST_BOOL(is_eq ? 0 : 1);
                                    ends[n_e] = ir_END();
                                    n_e++;
                                }
                                ir_IF_FALSE_cold(if_pv);
                                {
                                    ir_ref out_slot = scratch_iv_slot;
                                    ir_ref ok, if_fail, cmp_v;
#ifdef MULTIPLICITY
                                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                                   thx_ref, a, b, out_slot);
#else
                                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                                   a, b, out_slot);
#endif
                                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                                    ir_IF_TRUE_cold(if_fail);
                                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                                    ir_IF_FALSE(if_fail);
                                    cmp_v     = ir_LOAD_I64(out_slot);
                                    vals[n_e] = jit_emit_cmp(ctx, ins->cmp_op, cmp_v, ir_CONST_I64(0));
                                    ends[n_e] = ir_END();
                                    n_e++;
                                }
                            }
                            ir_MERGE_N(n_e, ends);
                            val_map[cur] = ir_PHI_N(IR_BOOL, n_e, vals);
                        }
                    }
                    else {
                        ir_ref ends[6], vals[6];
                        int n_e = 0;
                        if (cg->kb_sv_slot != IR_UNUSED) {
                            U16 ro_v = (U16)-1;
                            ir_ref kb_cand = IR_UNUSED;
                            if (ins->op2 >= 0 && cg->fn->insns[ins->op2].op == JIR_ENTRY_VAR) {
                                U16 v2 = (U16)cg->fn->insns[ins->op2].imm_i64;
                                if (v2 < cg->fn->num_vars && cg->ro_byte_ok[v2] != IR_UNUSED) {
                                    ro_v    = v2;
                                    kb_cand = a;
                                }
                            }
                            else if (ins->op1 >= 0 && cg->fn->insns[ins->op1].op == JIR_ENTRY_VAR) {
                                U16 v1 = (U16)cg->fn->insns[ins->op1].imm_i64;
                                if (v1 < cg->fn->num_vars && cg->ro_byte_ok[v1] != IR_UNUSED) {
                                    ro_v    = v1;
                                    kb_cand = b;
                                }
                            }
                            if (kb_cand != IR_UNUSED) {
                                ir_ref cond_fast = ir_AND_B(
                                    ir_EQ(kb_cand, ir_LOAD_A(cg->kb_sv_slot)),
                                    cg->ro_byte_ok[ro_v]);
                                if (cg->ro_clean_slot != IR_UNUSED) {
                                    cond_fast = ir_AND_B(
                                        ir_NE(ir_LOAD_U8(cg->ro_clean_slot), ir_CONST_U8(0)),
                                        cond_fast);
                                }
                                {
                                    ir_ref if_kb = ir_IF(cond_fast);
                                    ir_IF_TRUE(if_kb);
                                    {
                                        ir_ref kb = ir_LOAD_U8(cg->kb_byte_slot);
                                        ir_ref rb = cg->ro_byte_vals[ro_v];
                                        vals[n_e] = is_eq ? ir_EQ(kb, rb) : ir_NE(kb, rb);
                                        ends[n_e] = ir_END();
                                        n_e++;
                                    }
                                    ir_IF_FALSE_cold(if_kb);
                                }
                            }
                        }
                        {
                            ir_ref fa = ir_LOAD_U32(ir_ADD_OFFSET(a, (intptr_t)JIT_OFF_SV_FLAGS));
                            ir_ref fb = ir_LOAD_U32(ir_ADD_OFFSET(b, (intptr_t)JIT_OFF_SV_FLAGS));
                            ir_ref both_pv = ir_AND_B(
                                ir_EQ(ir_AND_U32(fa, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                      ir_CONST_U32(JIT_SV_READ_PV_EXPECT)),
                                ir_EQ(ir_AND_U32(fb, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                      ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
                            ir_ref if_pv = ir_IF(both_pv);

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
                                ends[n_e] = ir_END();
                                vals[n_e] = ir_CONST_BOOL(is_eq ? 0 : 1);
                                n_e++;
                                ir_IF_FALSE(if_len_ne);
                                {
                                    ir_ref if_z = ir_IF(ir_EQ(la, ir_CONST_I64(0)));
                                    ir_IF_TRUE(if_z);
                                    ends[n_e] = ir_END();
                                    vals[n_e] = ir_CONST_BOOL(is_eq ? 1 : 0);
                                    n_e++;
                                    ir_IF_FALSE(if_z);
                                    {
                                        ir_ref pva = ir_LOAD_A(ir_ADD_OFFSET(a, (intptr_t)JIT_OFF_SV_PVX));
                                        ir_ref pvb = ir_LOAD_A(ir_ADD_OFFSET(b, (intptr_t)JIT_OFF_SV_PVX));
                                        ir_ref if_same = ir_IF(ir_EQ(pva, pvb));
                                        ir_IF_TRUE(if_same);
                                        ends[n_e] = ir_END();
                                        vals[n_e] = ir_CONST_BOOL(is_eq ? 1 : 0);
                                        n_e++;
                                        ir_IF_FALSE(if_same);
                                        {
                                            ir_ref if_one = ir_IF(ir_EQ(la, ir_CONST_I64(1)));
                                            ir_IF_TRUE(if_one);
                                            {
                                                ir_ref ba = ir_LOAD_U8(pva);
                                                ir_ref bb = ir_LOAD_U8(pvb);
                                                vals[n_e] = is_eq ? ir_EQ(ba, bb) : ir_NE(ba, bb);
                                                ends[n_e] = ir_END();
                                                n_e++;
                                            }
                                            ir_IF_FALSE(if_one);
                                        }
                                    }
                                }
                            }
                            {
                                ir_ref slow_starts[2];
                                ir_ref out_slot, ok, if_fail, cmp_v;
                                slow_starts[0] = ir_END();
                                ir_IF_FALSE_cold(if_pv);
                                slow_starts[1] = ir_END();
                                ir_MERGE_2(slow_starts[0], slow_starts[1]);
                                out_slot = scratch_iv_slot;
#ifdef MULTIPLICITY
                                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                               thx_ref, a, b, out_slot);
#else
                                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                               a, b, out_slot);
#endif
                                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                                ir_IF_TRUE_cold(if_fail);
                                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                                ir_IF_FALSE(if_fail);
                                cmp_v     = ir_LOAD_I64(out_slot);
                                ends[n_e] = ir_END();
                                vals[n_e] = jit_emit_cmp(ctx, ins->cmp_op, cmp_v, ir_CONST_I64(0));
                                n_e++;
                            }
                        }
                        ir_MERGE_N(n_e, ends);
                        val_map[cur] = ir_PHI_N(IR_BOOL, n_e, vals);
                    }
                }
                else {
                    ir_ref out_slot = scratch_iv_slot;
                    ir_ref ok, if_fail, cmp_v;
#ifdef MULTIPLICITY
                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                   thx_ref, a, b, out_slot);
#else
                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_cmp_str),
                                   a, b, out_slot);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    cmp_v = ir_LOAD_I64(out_slot);
                    val_map[cur] = jit_emit_cmp(ctx, ins->cmp_op, cmp_v, ir_CONST_I64(0));
                }
                break;
            }

            case JIR_SV_ORD: {
                ir_ref sv = val_map[ins->op1];
                ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref if_pv = ir_IF(ir_EQ(ir_AND_U32(sf, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                           ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
                ir_ref end_fast, val_fast, end_slow, val_slow, slow_0, slow_1;

                ir_IF_TRUE(if_pv);
                {
                    ir_ref len = ir_LOAD_I64(ir_ADD_OFFSET(
                        ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                        (intptr_t)JIT_OFF_XPV_CUR));
                    ir_ref if_ne0 = ir_IF(ir_GT(len, ir_CONST_I64(0)));
                    ir_IF_TRUE(if_ne0);
                    {
                        ir_ref pv = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_PVX));
                        val_fast = ir_ZEXT_I64(ir_LOAD_U8(pv));
                        end_fast = ir_END();
                    }
                    ir_IF_FALSE_cold(if_ne0);
                    slow_0 = ir_END();
                }
                ir_IF_FALSE_cold(if_pv);
                slow_1 = ir_END();
                ir_MERGE_2(slow_0, slow_1);
                {
                    ir_ref out_slot = scratch_iv_slot;
                    ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_ord), thx_ref, sv, out_slot);
#else
                    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_ord), sv, out_slot);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    val_slow = ir_LOAD_I64(out_slot);
                    end_slow = ir_END();
                }
                ir_MERGE_2(end_fast, end_slow);
                val_map[cur] = ir_PHI_2(IR_I64, val_fast, val_slow);
                break;
            }

            case JIR_SV_INDEX: {
                ir_ref out_slot = scratch_iv_slot;
                ir_ref has_off  = ir_CONST_BOOL(ins->op3 != JIT_VAL_NONE ? 1 : 0);
                ir_ref off_val  = (ins->op3 != JIT_VAL_NONE) ? val_map[ins->op3] : ir_CONST_I64(0);
                ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                ok = ir_CALL_6(IR_BOOL, ir_CONST_ADDR(jit_sv_index),
                               thx_ref, val_map[ins->op1], val_map[ins->op2],
                               off_val, has_off, out_slot);
#else
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_sv_index),
                               val_map[ins->op1], val_map[ins->op2],
                               off_val, has_off, out_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                val_map[cur] = ir_LOAD_I64(out_slot);
                break;
            }

            case JIR_SV_STORE_SV: {
                ir_ref ok, if_fail;
                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_store_sv_safe),
                               thx_ref, val_map[ins->op1], val_map[ins->op2]);
#else
                ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_store_sv_safe),
                               val_map[ins->op1], val_map[ins->op2]);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                break;
            }

            case JIR_SV_SET_UNDEF: {
                ir_ref ok, if_fail;
                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_set_undef_safe),
                               thx_ref, val_map[ins->op1]);
#else
                ok = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_sv_set_undef_safe),
                               val_map[ins->op1]);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                break;
            }

            case JIR_SV_MATCH_CCLASS: {
                const JitCclassSpec *spec = &reg->cclass_specs[ins->imm_u32];
                ir_ref sv = val_map[ins->op1];
                ir_ref res_vals[5];
                ir_ref res_ends[5];
                int n_done = 0;
                ir_ref len1_ends[2], len1_ch[2];
                int n_len1 = 0;

                if (spec->flags & JIT_CCLASS_IS_DYN_QR) {
                    bool has_ro_qr = (ins->imm_u32 < reg->num_cclass_specs
                                      && cg->ro_qr_ok[ins->imm_u32] != IR_UNUSED
                                      && ins->op2 >= 0
                                      && cg->fn->insns[ins->op2].op == JIR_ENTRY_VAR
                                      && (U16)cg->fn->insns[ins->op2].imm_i64 == cg->ro_qr_var[ins->imm_u32]);
                    ir_ref qr_e0 = IR_UNUSED, qr_e1 = IR_UNUSED;
                    if (has_ro_qr) {
                        ir_ref q_ok = cg->ro_qr_ok[ins->imm_u32];
                        if (cg->ro_clean_slot != IR_UNUSED) {
                            q_ok = ir_AND_B(ir_NE(ir_LOAD_U8(cg->ro_clean_slot), ir_CONST_U8(0)),
                                            q_ok);
                        }
                        {
                            ir_ref if_q = ir_IF(q_ok);
                            ir_IF_TRUE(if_q);
                            qr_e0 = ir_END();
                            ir_IF_FALSE_cold(if_q);
                        }
                    }
                    {
                        ir_ref re_sv = val_map[ins->op2];
                        ir_ref rf = ir_LOAD_U32(ir_ADD_OFFSET(re_sv, (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref if_rok = ir_IF(ir_EQ(ir_AND_U32(rf, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                                                    ir_CONST_U32(SVf_ROK)));
                        ir_ref rv, if_same_rx;
                        ir_IF_FALSE_cold(if_rok);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_TRUE(if_rok);
                        rv = ir_LOAD_A(ir_ADD_OFFSET(re_sv, (intptr_t)JIT_OFF_SV_RV));
                        if_same_rx = ir_IF(ir_NE(rv, ir_CONST_ADDR(spec->expected_rx)));
                        ir_IF_TRUE_cold(if_same_rx);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_same_rx);
                    }
                    if (has_ro_qr) {
                        qr_e1 = ir_END();
                        ir_MERGE_2(qr_e0, qr_e1);
                    }
                }

                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_ref if_kb = ir_IF(ir_EQ(sv, ir_LOAD_A(cg->kb_sv_slot)));
                    ir_IF_TRUE(if_kb);
                    len1_ch[n_len1]   = ir_ZEXT_U64(ir_LOAD_U8(cg->kb_byte_slot));
                    len1_ends[n_len1] = ir_END();
                    n_len1++;
                    ir_IF_FALSE_cold(if_kb);
                }

                {
                    ir_ref sf, if_pv, len, if_len1;
                    sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                    if_pv = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                        ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
                    ir_IF_TRUE_cold(if_pv);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_pv);

                    len = ir_LOAD_I64(ir_ADD_OFFSET(
                        ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                        (intptr_t)JIT_OFF_XPV_CUR));
                    if_len1 = ir_IF(ir_EQ(len, ir_CONST_I64(1)));
                    ir_IF_TRUE(if_len1);
                    {
                        ir_ref pv = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_PVX));
                        len1_ch[n_len1]   = ir_ZEXT_U64(ir_LOAD_U8(pv));
                        len1_ends[n_len1] = ir_END();
                        n_len1++;
                    }
                    ir_IF_FALSE_cold(if_len1);
                    if (spec->flags & JIT_CCLASS_ANCHORED_1) {
                        res_vals[n_done] = ir_CONST_BOOL(0);
                        res_ends[n_done] = ir_END();
                        n_done++;
                    }
                    else {
                        ir_ref if_len0 = ir_IF(ir_EQ(len, ir_CONST_I64(0)));
                        ir_IF_TRUE(if_len0);
                        res_vals[n_done] = ir_CONST_BOOL(0);
                        res_ends[n_done] = ir_END();
                        n_done++;
                        ir_IF_FALSE(if_len0);
                        {
                            ir_ref ok_scan, if_scan_fail, m_iv;
#ifdef MULTIPLICITY
                            ok_scan = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_match_cclass_scan),
                                                thx_ref, sv, ir_CONST_ADDR(spec), scratch_iv_slot);
#else
                            ok_scan = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_match_cclass_scan),
                                                sv, ir_CONST_ADDR(spec), scratch_iv_slot);
#endif
                            if_scan_fail = ir_IF(ir_EQ(ok_scan, ir_CONST_BOOL(0)));
                            ir_IF_TRUE_cold(if_scan_fail);
                            jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                    &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                            ir_IF_FALSE(if_scan_fail);
                            m_iv = ir_LOAD_I64(scratch_iv_slot);
                            res_vals[n_done] = ir_NE(m_iv, ir_CONST_I64(0));
                            res_ends[n_done] = ir_END();
                            n_done++;
                        }
                    }
                }

                /* Shared 1-byte ASCII/high-byte match block */
                {
                    ir_ref ch, if_high, matched, if_hit;
                    ir_ref hit_ends[2], hit_vals[2];
                    int n_hit = 0;
                    if (n_len1 == 2) {
                        ir_MERGE_2(len1_ends[0], len1_ends[1]);
                        ch = ir_PHI_2(IR_U64, len1_ch[0], len1_ch[1]);
                    }
                    else {
                        ir_BEGIN(len1_ends[0]);
                        ch = len1_ch[0];
                    }
                    if_high = ir_IF(ir_UGE(ch, ir_CONST_U64(128)));
                    ir_IF_TRUE_cold(if_high);
                    if (spec->flags & JIT_CCLASS_DEOPT_HIGH) {
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    }
                    else {
                        hit_vals[n_hit] = ir_CONST_BOOL((spec->flags & JIT_CCLASS_NON_ASCII) ? 1 : 0);
                        hit_ends[n_hit] = ir_END();
                        n_hit++;
                    }
                    ir_IF_FALSE(if_high);
                    {
                        ir_ref ascii_hit;
                        if (spec->lo_mask == 0 && spec->hi_mask == 0) {
                            ascii_hit = ir_CONST_BOOL(0);
                        }
                        else if (spec->hi_mask == 0) {
                            ir_ref if_lo = ir_IF(ir_ULT(ch, ir_CONST_U64(64)));
                            ir_ref lo_e[2], lo_v[2];
                            ir_IF_TRUE(if_lo);
                            lo_v[0] = ir_NE(ir_AND_U64(ir_SHR_U64(ir_CONST_U64(spec->lo_mask), ch),
                                                       ir_CONST_U64(1)),
                                            ir_CONST_U64(0));
                            lo_e[0] = ir_END();
                            ir_IF_FALSE(if_lo);
                            lo_v[1] = ir_CONST_BOOL(0);
                            lo_e[1] = ir_END();
                            ir_MERGE_2(lo_e[0], lo_e[1]);
                            ascii_hit = ir_PHI_2(IR_BOOL, lo_v[0], lo_v[1]);
                        }
                        else {
                            ir_ref if_lo = ir_IF(ir_ULT(ch, ir_CONST_U64(64)));
                            ir_ref m_e[2], m_v[2];
                            ir_IF_TRUE(if_lo);
                            m_v[0] = ir_NE(ir_AND_U64(ir_SHR_U64(ir_CONST_U64(spec->lo_mask), ch),
                                                      ir_CONST_U64(1)),
                                           ir_CONST_U64(0));
                            m_e[0] = ir_END();
                            ir_IF_FALSE(if_lo);
                            m_v[1] = ir_NE(ir_AND_U64(ir_SHR_U64(ir_CONST_U64(spec->hi_mask),
                                                                 ir_SUB_U64(ch, ir_CONST_U64(64))),
                                                      ir_CONST_U64(1)),
                                           ir_CONST_U64(0));
                            m_e[1] = ir_END();
                            ir_MERGE_2(m_e[0], m_e[1]);
                            ascii_hit = ir_PHI_2(IR_BOOL, m_v[0], m_v[1]);
                        }
                        hit_vals[n_hit] = ascii_hit;
                        hit_ends[n_hit] = ir_END();
                        n_hit++;
                    }
                    if (n_hit == 2) {
                        ir_MERGE_2(hit_ends[0], hit_ends[1]);
                        matched = ir_PHI_2(IR_BOOL, hit_vals[0], hit_vals[1]);
                    }
                    else {
                        ir_BEGIN(hit_ends[0]);
                        matched = hit_vals[0];
                    }
                    if_hit = ir_IF(matched);
                    ir_IF_TRUE(if_hit);
                    {
                        ir_ref ok_rec, if_rec_fail;
#ifdef MULTIPLICITY
                        ok_rec = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_match_cclass_record),
                                           thx_ref, ir_CONST_ADDR(spec), sv, ir_CONST_I64(0));
#else
                        ok_rec = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_match_cclass_record),
                                           ir_CONST_ADDR(spec), sv, ir_CONST_I64(0));
#endif
                        if_rec_fail = ir_IF(ir_EQ(ok_rec, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_rec_fail);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_rec_fail);
                        res_vals[n_done] = ir_CONST_BOOL(1);
                        res_ends[n_done] = ir_END();
                        n_done++;
                    }
                    ir_IF_FALSE(if_hit);
                    res_vals[n_done] = ir_CONST_BOOL(0);
                    res_ends[n_done] = ir_END();
                    n_done++;
                }
                ir_MERGE_N(n_done, res_ends);
                val_map[cur] = ir_PHI_N(IR_BOOL, n_done, res_vals);
                break;
            }

            case JIR_SV_APPEND_SV: {
                ir_ref dst = val_map[ins->op1];
                ir_ref src = val_map[ins->op2];
                ir_ref df  = ir_LOAD_U32(ir_ADD_OFFSET(dst, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref dst_ok = ir_AND_B(
                    ir_NE(dst, src),
                    ir_AND_B(
                        ir_EQ(ir_AND_U32(df, ir_CONST_U32(JIT_SV_WRITE_PV_MASK)),
                              ir_CONST_U32(JIT_SV_WRITE_PV_EXPECT)),
                        ir_ULE(ir_AND_U32(df, ir_CONST_U32(SVTYPEMASK)),
                               ir_CONST_U32(SVt_PVMG))));
                ir_ref done_ends[3];
                int n_done = 0;
                ir_ref slow_ends[4];
                int n_slow = 0;

                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_ref if_kb = ir_IF(ir_AND_B(dst_ok, ir_EQ(src, ir_LOAD_A(cg->kb_sv_slot))));
                    ir_IF_TRUE(if_kb);
                    {
                        ir_ref dst_any = ir_LOAD_A(ir_ADD_OFFSET(dst, (intptr_t)JIT_OFF_SV_ANY));
                        ir_ref dcur    = ir_LOAD_I64(ir_ADD_OFFSET(dst_any, (intptr_t)JIT_OFF_XPV_CUR));
                        ir_ref dlen    = ir_LOAD_I64(ir_ADD_OFFSET(dst_any, (intptr_t)JIT_OFF_XPV_LEN));
                        ir_ref ncur    = ir_ADD_I64(dcur, ir_CONST_I64(1));
                        ir_ref if_fit  = ir_IF(ir_UGT(dlen, ncur));
                        ir_IF_TRUE(if_fit);
                        {
                            ir_ref dpv = ir_LOAD_A(ir_ADD_OFFSET(dst, (intptr_t)JIT_OFF_SV_PVX));
                            ir_ref b0  = ir_LOAD_U8(cg->kb_byte_slot);
                            ir_ref wr  = ir_ADD_A(dpv, ir_BITCAST_A(dcur));
                            ir_STORE(wr, b0);
                            ir_STORE(ir_ADD_OFFSET(wr, 1), ir_CONST_U8(0));
                            ir_STORE(ir_ADD_OFFSET(dst_any, (intptr_t)JIT_OFF_XPV_CUR), ncur);
                            done_ends[n_done++] = ir_END();
                        }
                        ir_IF_FALSE_cold(if_fit);
                        slow_ends[n_slow++] = ir_END();
                    }
                    ir_IF_FALSE_cold(if_kb);
                }

                {
                    ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(src, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref ok_hdr = ir_AND_B(
                        dst_ok,
                        ir_EQ(ir_AND_U32(sf, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                              ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
                    ir_ref if_hdr = ir_IF(ok_hdr);
                    ir_IF_TRUE(if_hdr);
                    {
                        ir_ref src_any = ir_LOAD_A(ir_ADD_OFFSET(src, (intptr_t)JIT_OFF_SV_ANY));
                        ir_ref scur    = ir_LOAD_I64(ir_ADD_OFFSET(src_any, (intptr_t)JIT_OFF_XPV_CUR));
                        ir_ref dst_any = ir_LOAD_A(ir_ADD_OFFSET(dst, (intptr_t)JIT_OFF_SV_ANY));
                        ir_ref dcur    = ir_LOAD_I64(ir_ADD_OFFSET(dst_any, (intptr_t)JIT_OFF_XPV_CUR));
                        ir_ref dlen    = ir_LOAD_I64(ir_ADD_OFFSET(dst_any, (intptr_t)JIT_OFF_XPV_LEN));
                        ir_ref ncur    = ir_ADD_I64(dcur, ir_CONST_I64(1));
                        ir_ref if_fit  = ir_IF(ir_AND_B(ir_EQ(scur, ir_CONST_I64(1)),
                                                        ir_UGT(dlen, ncur)));
                        ir_IF_TRUE(if_fit);
                        {
                            ir_ref spv = ir_LOAD_A(ir_ADD_OFFSET(src, (intptr_t)JIT_OFF_SV_PVX));
                            ir_ref dpv = ir_LOAD_A(ir_ADD_OFFSET(dst, (intptr_t)JIT_OFF_SV_PVX));
                            ir_ref b0  = ir_LOAD_U8(spv);
                            ir_ref wr  = ir_ADD_A(dpv, ir_BITCAST_A(dcur));
                            ir_STORE(wr, b0);
                            ir_STORE(ir_ADD_OFFSET(wr, 1), ir_CONST_U8(0));
                            ir_STORE(ir_ADD_OFFSET(dst_any, (intptr_t)JIT_OFF_XPV_CUR), ncur);
                            if (cg->kb_sv_slot != IR_UNUSED) {
                                ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                            }
                            done_ends[n_done++] = ir_END();
                        }
                        ir_IF_FALSE_cold(if_fit);
                        slow_ends[n_slow++] = ir_END();
                    }
                    ir_IF_FALSE_cold(if_hdr);
                    slow_ends[n_slow++] = ir_END();
                }

                ir_MERGE_N(n_slow, slow_ends);
                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                }
                {
                    ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                    ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_append_sv),
                                   thx_ref, dst, src);
#else
                    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_append_sv),
                                   dst, src);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    done_ends[n_done++] = ir_END();
                }
                ir_MERGE_N(n_done, done_ends);
                break;
            }

            case JIR_SV_MULTICONCAT: {
                const JitMcSite *ms = &cg->fn->mc_sites[ins->imm_u32];
                ir_ref dst_ref = ms->is_padtmp
                    ? ir_LOAD_A(ir_ADD_OFFSET(curpad, (intptr_t)(ms->targ_padix * sizeof(SV *))))
                    : val_map[ins->op1];
                U32 type_mask = 0;
                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                }
                U8 a;
                ir_ref ok, if_fail;
                for (a = 0; a < ms->nargs; a++) {
                    ir_ref slot = ir_ADD_OFFSET(mc_val_buf, (intptr_t)(a * sizeof(JitValue)));
                    ir_STORE(slot, val_map[ms->arg_vals[a]]);
                    if (ms->arg_types[a] == JT_I64) {
                        type_mask |= (1U << (a * 2));
                    }
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_6(IR_BOOL, ir_CONST_ADDR(jit_sv_multiconcat_n),
                               thx_ref, dst_ref, ir_CONST_ADDR(ins->imm_ptr),
                               mc_val_buf, ir_CONST_U32(type_mask), ir_CONST_U8(ms->nargs));
#else
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_sv_multiconcat_n),
                               dst_ref, ir_CONST_ADDR(ins->imm_ptr),
                               mc_val_buf, ir_CONST_U32(type_mask), ir_CONST_U8(ms->nargs));
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                if (ms->is_padtmp) {
                    val_map[cur] = dst_ref;
                }
                break;
            }

            case JIR_SV_REF_STR: {
                ir_ref targ = ir_LOAD_A(ir_ADD_OFFSET(curpad,
                                                      (intptr_t)(ins->imm_u32 * sizeof(SV *))));
                ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_ref_str),
                               thx_ref, val_map[ins->op1], targ, scratch_sv_slot);
#else
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_ref_str),
                               val_map[ins->op1], targ, scratch_sv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                val_map[cur] = ir_LOAD_A(scratch_sv_slot);
                break;
            }

            case JIR_SV_SELECT_DEFINED: {
                ir_ref lhs = val_map[ins->op1];
                ir_ref rhs = val_map[ins->op2];
                ir_ref if_undef = ir_IF(ir_EQ(lhs, JIT_PL_ADDR(thx_ref, sv_undef)));
                ir_ref ok_ends[3], ok_vals[3];
                ir_IF_TRUE(if_undef);
                ok_ends[0] = ir_END();
                ok_vals[0] = rhs;
                ir_IF_FALSE(if_undef);
                {
                    ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(lhs, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref bad = ir_OR_B(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)),
                                         ir_UGT(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK)),
                                                ir_CONST_U32(SVt_PVMG)));
                    ir_ref if_bad = ir_IF(bad);
                    ir_ref if_def;
                    ir_IF_TRUE_cold(if_bad);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_bad);
                    if_def = ir_IF(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVf_OK)), ir_CONST_U32(0)));
                    ir_IF_TRUE(if_def);
                    ok_ends[1] = ir_END();
                    ok_vals[1] = lhs;
                    ir_IF_FALSE(if_def);
                    ok_ends[2] = ir_END();
                    ok_vals[2] = rhs;
                }
                ir_MERGE_N(3, ok_ends);
                val_map[cur] = ir_PHI_N(IR_ADDR, 3, ok_vals);
                break;
            }

            case JIR_SELECT_DEFINED_IV: {
                ir_ref lhs = val_map[ins->op1];
                ir_ref rhs = val_map[ins->op2];
                ir_ref if_undef = ir_IF(ir_EQ(lhs, JIT_PL_ADDR(thx_ref, sv_undef)));
                ir_ref ok_ends[3], ok_vals[3];
                ir_IF_TRUE(if_undef);
                ok_ends[0] = ir_END();
                ok_vals[0] = rhs;
                ir_IF_FALSE(if_undef);
                {
                    ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(lhs, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref bad = ir_OR_B(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)),
                                         ir_UGT(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK)),
                                                ir_CONST_U32(SVt_PVMG)));
                    ir_ref if_bad = ir_IF(bad);
                    ir_ref if_def;
                    ir_IF_TRUE_cold(if_bad);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_bad);
                    if_def = ir_IF(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVf_OK)), ir_CONST_U32(0)));
                    ir_IF_TRUE(if_def);
                    {
                        ir_ref if_not_iv = ir_IF(ir_NE(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK | SVf_NOK)),
                                                       ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
                        ir_IF_TRUE_cold(if_not_iv);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_not_iv);
                        ok_vals[1] = ir_LOAD_I64(ir_ADD_OFFSET(
                            ir_LOAD_A(ir_ADD_OFFSET(lhs, (intptr_t)JIT_OFF_SV_ANY)),
                            (intptr_t)JIT_OFF_XPVIV_IV));
                        ok_ends[1] = ir_END();
                    }
                    ir_IF_FALSE(if_def);
                    ok_ends[2] = ir_END();
                    ok_vals[2] = rhs;
                }
                ir_MERGE_N(3, ok_ends);
                val_map[cur] = ir_PHI_N(IR_I64, 3, ok_vals);
                break;
            }

            case JIR_SELECT_DEFINED_NV: {
                ir_ref lhs = val_map[ins->op1];
                ir_ref rhs = val_map[ins->op2];
                ir_ref if_undef = ir_IF(ir_EQ(lhs, JIT_PL_ADDR(thx_ref, sv_undef)));
                ir_ref ok_ends[3], ok_vals[3];
                ir_IF_TRUE(if_undef);
                ok_ends[0] = ir_END();
                ok_vals[0] = rhs;
                ir_IF_FALSE(if_undef);
                {
                    ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(lhs, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref bad = ir_OR_B(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)),
                                         ir_UGT(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK)),
                                                ir_CONST_U32(SVt_PVMG)));
                    ir_ref if_bad = ir_IF(bad);
                    ir_ref if_def;
                    ir_IF_TRUE_cold(if_bad);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_bad);
                    if_def = ir_IF(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVf_OK)), ir_CONST_U32(0)));
                    ir_IF_TRUE(if_def);
                    {
                        ir_ref if_nv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_NV_MASK)),
                                                   ir_CONST_U32(JIT_SV_READ_NV_EXPECT)));
                        ir_ref nv_e[2], nv_v[2];
                        ir_IF_TRUE(if_nv);
                        nv_v[0] = ir_LOAD_D(ir_ADD_OFFSET(
                            ir_LOAD_A(ir_ADD_OFFSET(lhs, (intptr_t)JIT_OFF_SV_ANY)),
                            (intptr_t)JIT_OFF_XPVNV_NV));
                        nv_e[0] = ir_END();
                        ir_IF_FALSE(if_nv);
                        {
                            ir_ref if_iv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK)),
                                                       ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
                            ir_IF_TRUE(if_iv);
                            nv_v[1] = ir_INT2FP(IR_DOUBLE, ir_LOAD_I64(ir_ADD_OFFSET(
                                ir_LOAD_A(ir_ADD_OFFSET(lhs, (intptr_t)JIT_OFF_SV_ANY)),
                                (intptr_t)JIT_OFF_XPVIV_IV)));
                            nv_e[1] = ir_END();
                            ir_IF_FALSE_cold(if_iv);
                            jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                    &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        }
                        ir_MERGE_2(nv_e[0], nv_e[1]);
                        ok_vals[1] = ir_PHI_2(IR_DOUBLE, nv_v[0], nv_v[1]);
                        ok_ends[1] = ir_END();
                    }
                    ir_IF_FALSE(if_def);
                    ok_ends[2] = ir_END();
                    ok_vals[2] = rhs;
                }
                ir_MERGE_N(3, ok_ends);
                val_map[cur] = ir_PHI_N(IR_DOUBLE, 3, ok_vals);
                break;
            }

            case JIR_AV_LEN:
            case JIR_AV_FILL: {
                ir_ref av = val_map[ins->op1];
                ir_ref avf = ir_LOAD_U32(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref if_bad = ir_IF(ir_NE(ir_AND_U32(avf, ir_CONST_U32(JIT_AV_PLAIN_MASK)),
                                            ir_CONST_U32(JIT_AV_PLAIN_EXPECT)));
                ir_ref fill;
                ir_IF_TRUE_cold(if_bad);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_bad);
                fill = ir_LOAD_I64(ir_ADD_OFFSET(
                    ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_ANY)),
                    (intptr_t)JIT_OFF_XPVAV_FILL));
                val_map[cur] = (ins->op == JIR_AV_LEN)
                               ? ir_ADD_I64(fill, ir_CONST_I64(1)) : fill;
                break;
            }

            case JIR_SV_IS_REF: {
                ir_ref sv = val_map[ins->op1];
                ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref if_gmg = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVs_GMG)),
                                            ir_CONST_U32(0)));
                ir_IF_TRUE_cold(if_gmg);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_gmg);
                val_map[cur] = ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK)), ir_CONST_U32(0));
                break;
            }

            case JIR_HV_EXISTS_CONST:
            case JIR_HV_EXISTS_DYN: {
                bool is_dyn = (ins->op == JIR_HV_EXISTS_DYN);
                ir_ref hv   = val_map[ins->op1];
                ir_ref key_sv, target_hek, hash_u32, hv_arr, if_no_arr;
                ir_ref ok_ends[10], ok_vals[10];
                uint32_t n_ok = 0;
                if (is_dyn && ins->imm_u32 == JIT_DYN_KEY_RUNTIME) {
                    ir_ref ok, if_fail;
                    key_sv = val_map[ins->op2];
#ifdef MULTIPLICITY
                    ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                                   thx_ref, hv, key_sv, ir_CONST_U32(0), scratch_iv_slot);
#else
                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                                   hv, key_sv, ir_CONST_U32(0), scratch_iv_slot);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    val_map[cur] = ir_NE(ir_LOAD_I64(scratch_iv_slot), ir_CONST_I64(0));
                    break;
                }
                if (is_dyn) {
                    ir_ref dk_ptr = ir_ADD_OFFSET(dyn_key_buf, (intptr_t)(ins->imm_u32 * sizeof(JitDynKey)));
                    key_sv     = val_map[ins->op2];
                    target_hek = ir_LOAD_A(ir_ADD_OFFSET(dk_ptr, (intptr_t)offsetof(JitDynKey, shared_hek)));
                    hash_u32   = ir_LOAD_U32(ir_ADD_OFFSET(dk_ptr, (intptr_t)offsetof(JitDynKey, hash)));
                }
                else {
                    SV *ksv = (SV *)ins->imm_ptr;
                    HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(ksv));
                    key_sv     = ir_CONST_ADDR(ksv);
                    target_hek = ir_CONST_ADDR(hek);
                    hash_u32   = ir_CONST_U32(hek->hek_hash);
                }
                hv_arr = ir_LOAD_A(ir_ADD_OFFSET(hv, (intptr_t)JIT_OFF_HV_ARRAY));
                if_no_arr = ir_IF(ir_EQ(hv_arr, ir_CONST_ADDR(NULL)));
                ir_IF_TRUE_cold(if_no_arr);
                ok_ends[n_ok] = ir_END();
                ok_vals[n_ok] = ir_CONST_BOOL(0);
                n_ok++;
                ir_IF_FALSE(if_no_arr);
                {
                    ir_ref hv_max = ir_LOAD_A(ir_ADD_OFFSET(
                        ir_LOAD_A(ir_ADD_OFFSET(hv, (intptr_t)JIT_OFF_SV_ANY)),
                        (intptr_t)JIT_OFF_XPVHV_MAX));
                    ir_ref bucket_idx = ir_AND_A(ir_ZEXT_A(hash_u32), hv_max);
                    ir_ref he     = ir_LOAD_A(ir_ADD_A(hv_arr, ir_SHL_A(bucket_idx, ir_CONST_ADDR(3))));
                    uint32_t step;
                    for (step = 0; step < 4; step++) {
                        ir_ref if_null, he_hek, cond_hit, if_hit;
                        if_null = ir_IF(ir_EQ(he, ir_CONST_ADDR(NULL)));
                        ir_IF_TRUE(if_null);
                        ok_ends[n_ok] = ir_END();
                        ok_vals[n_ok] = ir_CONST_BOOL(0);
                        n_ok++;
                        ir_IF_FALSE(if_null);

                        he_hek = ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_HEK));
                        cond_hit = is_dyn
                            ? ir_AND_B(ir_NE(target_hek, ir_CONST_ADDR(NULL)), ir_EQ(he_hek, target_hek))
                            : ir_EQ(he_hek, target_hek);
                        if_hit = ir_IF(cond_hit);
                        ir_IF_TRUE(if_hit);
                        ok_ends[n_ok] = ir_END();
                        ok_vals[n_ok] = ir_CONST_BOOL(1);
                        n_ok++;
                        ir_IF_FALSE(if_hit);
                        he = ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_NEXT));
                    }
                    {
                        ir_ref ok, if_fail, fb;
#ifdef MULTIPLICITY
                        ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                                       thx_ref, hv, key_sv, hash_u32, scratch_iv_slot);
#else
                        ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                                       hv, key_sv, hash_u32, scratch_iv_slot);
#endif
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_fail);
                        fb = ir_NE(ir_LOAD_I64(scratch_iv_slot), ir_CONST_I64(0));
                        ok_ends[n_ok] = ir_END();
                        ok_vals[n_ok] = fb;
                        n_ok++;
                    }
                }
                ir_MERGE_N(n_ok, ok_ends);
                val_map[cur] = ir_PHI_N(IR_BOOL, n_ok, ok_vals);
                break;
            }

            case JIR_SV_UC:
            case JIR_SV_LC: {
                ir_ref targ = ir_LOAD_A(ir_ADD_OFFSET(curpad,
                                                      (intptr_t)(ins->imm_u32 * sizeof(SV *))));
                ir_ref ok, if_fail;
                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_sv_case_fold),
                               thx_ref, val_map[ins->op1],
                               ir_CONST_BOOL(ins->op == JIR_SV_UC ? 1 : 0),
                               targ, scratch_sv_slot);
#else
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_case_fold),
                               val_map[ins->op1],
                               ir_CONST_BOOL(ins->op == JIR_SV_UC ? 1 : 0),
                               targ, scratch_sv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                val_map[cur] = ir_LOAD_A(scratch_sv_slot);
                break;
            }

            case JIR_SV_TRANS: {
                JitTransSpec *spec = &reg->trans_specs[ins->imm_u32];
                bool want_cnt = (spec->flags & JIT_TRANS_WANT_COUNT) ? TRUE : FALSE;
                ir_ref cnt_ptr = want_cnt ? scratch_iv_slot : ir_CONST_ADDR(NULL);
                ir_ref ok, if_fail;
                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_trans_ascii),
                               thx_ref, val_map[ins->op1],
                               ir_CONST_ADDR(spec), cnt_ptr);
#else
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_trans_ascii),
                               val_map[ins->op1],
                               ir_CONST_ADDR(spec), cnt_ptr);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                if (spec->flags & JIT_TRANS_IS_R) {
                    val_map[cur] = ir_CONST_ADDR(spec->out_sv);
                }
                else if (want_cnt) {
                    val_map[cur] = ir_LOAD_I64(scratch_iv_slot);
                }
                break;
            }

            case JIR_SV_SUBST: {
                JitSubstSpec *spec = &reg->subst_specs[ins->imm_u32];
                ir_ref out_sv_p = (spec->ret_mode == JIT_SUBST_RET_SV_R
                                   || spec->ret_mode == JIT_SUBST_RET_SV_COUNT)
                                  ? scratch_sv_slot : ir_CONST_ADDR(NULL);
                ir_ref out_b_p  = (spec->ret_mode == JIT_SUBST_RET_BOOL)
                                  ? scratch_iv_slot : ir_CONST_ADDR(NULL);
                ir_ref ok, if_fail;
                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                }
#ifdef MULTIPLICITY
                ok = ir_CALL_6(IR_BOOL, ir_CONST_ADDR(jit_sv_subst_ascii),
                               thx_ref, val_map[ins->op1], val_map[ins->op2],
                               ir_CONST_ADDR(spec), out_sv_p, out_b_p);
#else
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_sv_subst_ascii),
                               val_map[ins->op1], val_map[ins->op2],
                               ir_CONST_ADDR(spec), out_sv_p, out_b_p);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                if (spec->ret_mode == JIT_SUBST_RET_BOOL) {
                    val_map[cur] = ir_NE(ir_LOAD_I64(scratch_iv_slot), ir_CONST_I64(0));
                }
                else if (spec->ret_mode == JIT_SUBST_RET_SV_R
                         || spec->ret_mode == JIT_SUBST_RET_SV_COUNT) {
                    val_map[cur] = ir_LOAD_A(scratch_sv_slot);
                }
                break;
            }

            case JIR_CALL_SUB_JIT: {
                const JitSubCallSite *sc = &cg->fn->sub_call_sites[ins->imm_u32];
                const JitRegion *cr = sc->callee_reg;
                ir_ref alive_v, dc_v, sg_v, if_stale;
                ir_ref cargs[JIT_SUB_CALL_MAX_ARGS + 5];
                uint32_t na = 0;
                U8 ai;
                ir_ref ok, if_fail;

                /* Verify callee sub region is still alive; only check PL_sub_generation
                 * if this loop can call arbitrary Perl (preheader JitCallGuard already
                 * verified the callee GV/method when no_perl_calls). */
                alive_v = ir_LOAD_U8(ir_CONST_ADDR(&cr->sub_alive));
                dc_v    = ir_LOAD_U32(ir_CONST_ADDR(&cr->deopt_count));
                if (cr->sub_self_gv) {
                    ir_ref gp = ir_LOAD_A(ir_ADD_OFFSET(
                        ir_CONST_ADDR(cr->sub_self_gv), (intptr_t)JIT_OFF_SV_ANY));
                    ir_ref if_bad = ir_IF(ir_OR_B(
                        ir_OR_B(ir_EQ(alive_v, ir_CONST_U8(0)),
                                ir_UGE(dc_v, ir_CONST_U32(JIT_MAX_ENTRY_DEOPTS))),
                        ir_EQ(gp, ir_CONST_ADDR(NULL))));
                    ir_ref gcv, if_gcv;
                    ir_IF_TRUE_cold(if_bad);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_bad);
                    gcv = ir_LOAD_A(ir_ADD_OFFSET(gp, (intptr_t)JIT_OFF_GP_CV));
                    if_gcv = ir_IF(ir_NE(gcv, ir_CONST_ADDR(cr->sub_cv)));
                    ir_IF_TRUE_cold(if_gcv);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_gcv);
                }
                else if (cg->fn->num_perl_call_sites > 0) {
                    sg_v = ir_LOAD_U32(JIT_PL_ADDR(thx_ref, sub_generation));
                    if_stale = ir_IF(ir_OR_B(
                        ir_OR_B(ir_EQ(alive_v, ir_CONST_U8(0)),
                                ir_UGE(dc_v, ir_CONST_U32(JIT_MAX_ENTRY_DEOPTS))),
                        ir_NE(sg_v, ir_CONST_U32(cr->sub_gen))));
                    ir_IF_TRUE_cold(if_stale);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_stale);
                }
                else {
                    (void)sg_v;
                    if_stale = ir_IF(ir_OR_B(
                        ir_EQ(alive_v, ir_CONST_U8(0)),
                        ir_UGE(dc_v, ir_CONST_U32(JIT_MAX_ENTRY_DEOPTS))));
                    ir_IF_TRUE_cold(if_stale);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_stale);
                }

#ifdef MULTIPLICITY
                cargs[na++] = thx_ref;
#endif
                for (ai = 0; ai < cr->sub_argc; ai++) {
                    JitType pt = (JitType)cr->sub_param_types[ai];
                    if (ai >= sc->actual_argc) {
                        cargs[na++] = JIT_PL_ADDR(thx_ref, sv_undef);
                        continue;
                    }
                    {
                        JitType at = (JitType)sc->arg_types[ai];
                        ir_ref av  = val_map[sc->arg_vals[ai]];
                        if (pt == JT_I64) {
                            if (at == JT_SV) {
                                ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_FLAGS));
                                ir_ref if_bad = ir_IF(ir_NE(
                                    ir_AND_U32(sf, ir_CONST_U32(JIT_SV_READ_IV_MASK | SVf_NOK | SVf_POK)),
                                    ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
                                ir_IF_TRUE_cold(if_bad);
                                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                                ir_IF_FALSE(if_bad);
                                av = ir_LOAD_I64(ir_ADD_OFFSET(
                                    ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_ANY)),
                                    (intptr_t)JIT_OFF_XPVIV_IV));
                            }
                            cargs[na++] = av;
                        }
                        else if (pt == JT_F64) {
                            if (at == JT_I64) {
                                ir_ref if_big = ir_IF(ir_OR_B(
                                    ir_GT(av, ir_CONST_I64(9007199254740992LL)),
                                    ir_LT(av, ir_CONST_I64(-9007199254740992LL))));
                                ir_IF_TRUE_cold(if_big);
                                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                                ir_IF_FALSE(if_big);
                                av = ir_INT2FP(IR_DOUBLE, av);
                            }
                            else if (at == JT_SV) {
                                ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_FLAGS));
                                ir_ref if_nv = ir_IF(ir_EQ(
                                    ir_AND_U32(sf, ir_CONST_U32(JIT_SV_READ_NV_MASK | SVf_POK)),
                                    ir_CONST_U32(JIT_SV_READ_NV_EXPECT)));
                                ir_ref ends[2], vals[2];
                                ir_IF_TRUE(if_nv);
                                vals[0] = ir_LOAD_D(ir_ADD_OFFSET(
                                    ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_ANY)),
                                    (intptr_t)JIT_OFF_XPVNV_NV));
                                ends[0] = ir_END();
                                ir_IF_FALSE(if_nv);
                                {
                                    ir_ref if_iv = ir_IF(ir_EQ(
                                        ir_AND_U32(sf, ir_CONST_U32(JIT_SV_READ_IV_MASK | SVf_POK)),
                                        ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
                                    ir_ref iv, if_big;
                                    ir_IF_TRUE(if_iv);
                                    iv = ir_LOAD_I64(ir_ADD_OFFSET(
                                        ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_ANY)),
                                        (intptr_t)JIT_OFF_XPVIV_IV));
                                    if_big = ir_IF(ir_OR_B(
                                        ir_GT(iv, ir_CONST_I64(9007199254740992LL)),
                                        ir_LT(iv, ir_CONST_I64(-9007199254740992LL))));
                                    ir_IF_TRUE_cold(if_big);
                                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                                    ir_IF_FALSE(if_big);
                                    vals[1] = ir_INT2FP(IR_DOUBLE, iv);
                                    ends[1] = ir_END();
                                    ir_IF_FALSE_cold(if_iv);
                                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                                }
                                ir_MERGE_2(ends[0], ends[1]);
                                av = ir_PHI_2(IR_DOUBLE, vals[0], vals[1]);
                            }
                            cargs[na++] = av;
                        }
                        else { /* pt == JT_SV */
                            if (at == JT_SV) {
                                ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_FLAGS));
                                ir_ref if_gmg = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVs_GMG)),
                                                            ir_CONST_U32(0)));
                                ir_IF_TRUE_cold(if_gmg);
                                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                                ir_IF_FALSE(if_gmg);
                                cargs[na++] = av;
                            }
                            else if (at == JT_I64 || at == JT_F64) {
                                SV *bsv = sc->box_svs[ai];
                                ir_ref bsv_r = ir_CONST_ADDR(bsv);
                                ir_ref bf = ir_LOAD_U32(ir_ADD_OFFSET(bsv_r, (intptr_t)JIT_OFF_SV_FLAGS));
                                ir_ref exp_f = ir_CONST_U32(
                                    at == JT_F64 ? JIT_SV_WRITE_NV_EXPECT : JIT_SV_WRITE_IV_EXPECT);
                                ir_ref if_bf = ir_IF(ir_EQ(bf, exp_f));
                                ir_ref b_end0, b_end1;
                                ir_IF_TRUE(if_bf);
                                {
                                    ir_ref any_p = ir_LOAD_A(ir_ADD_OFFSET(bsv_r, (intptr_t)JIT_OFF_SV_ANY));
                                    ir_STORE(ir_ADD_OFFSET(any_p, (intptr_t)(
                                        at == JT_F64 ? JIT_OFF_XPVNV_NV : JIT_OFF_XPVIV_IV)), av);
                                    b_end0 = ir_END();
                                }
                                ir_IF_FALSE_cold(if_bf);
                                {
                                    void *sfn = (at == JT_F64) ? (void *)jit_sv_setnv_safe
                                                               : (void *)jit_sv_setiv_safe;
#ifdef MULTIPLICITY
                                    ir_CALL_3(IR_VOID, ir_CONST_ADDR(sfn), thx_ref, bsv_r, av);
#else
                                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(sfn), bsv_r, av);
#endif
                                    b_end1 = ir_END();
                                }
                                ir_MERGE_2(b_end0, b_end1);
                                cargs[na++] = bsv_r;
                            }
                            else { /* JT_BOOL */
                                cargs[na++] = ir_COND(IR_ADDR, av,
                                                      JIT_PL_ADDR(thx_ref, sv_yes),
                                                      JIT_PL_ADDR(thx_ref, sv_no));
                            }
                        }
                    }
                }
                cargs[na++] = ir_CONST_I64((I64)sc->actual_argc);
                cargs[na++] = ir_CONST_I64(100);
                cargs[na++] = scratch_sv_slot;

                ok = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(cr->sub_inner_fn), na, cargs);
                if (cr->sub_flags & JIT_SUB_HAS_MEM_WRITE) {
                    if (cg->kb_sv_slot != IR_UNUSED) {
                        ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                    }
                    if (cg->ro_clean_slot != IR_UNUSED) {
                        ir_STORE(cg->ro_clean_slot, ir_CONST_U8(0));
                    }
                }
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);

                if (sc->want_val) {
                    if (cr->sub_ret_type == JT_I64) {
                        val_map[cur] = ir_LOAD_I64(scratch_sv_slot);
                    }
                    else if (cr->sub_ret_type == JT_F64) {
                        val_map[cur] = ir_LOAD_D(scratch_sv_slot);
                    }
                    else if (cr->sub_ret_type == JT_BOOL) {
                        val_map[cur] = ir_NE(ir_LOAD_I64(scratch_sv_slot), ir_CONST_I64(0));
                    }
                    else {
                        ir_ref rv = ir_LOAD_A(scratch_sv_slot);
                        if (sc->need_ret_copy && cg->fn->num_perl_call_sites > 0) {
#ifdef MULTIPLICITY
                            val_map[cur] = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_mortalcopy_safe),
                                                     thx_ref, rv);
#else
                            val_map[cur] = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_mortalcopy_safe),
                                                     rv);
#endif
                        }
                        else if (sc->need_ret_copy && sc->ret_copy_sv) {
                            ir_ref cp_ok, if_cp_fail;
#ifdef MULTIPLICITY
                            cp_ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_store_sv_safe),
                                              thx_ref, ir_CONST_ADDR(sc->ret_copy_sv), rv);
#else
                            cp_ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_store_sv_safe),
                                              ir_CONST_ADDR(sc->ret_copy_sv), rv);
#endif
                            if_cp_fail = ir_IF(ir_EQ(cp_ok, ir_CONST_BOOL(0)));
                            ir_IF_TRUE_cold(if_cp_fail);
                            jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                    &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                            ir_IF_FALSE(if_cp_fail);
                            val_map[cur] = ir_CONST_ADDR(sc->ret_copy_sv);
                        }
                        else {
                            val_map[cur] = rv;
                        }
                    }
                }
                break;
            }

            case JIR_CALL_PERL: {
                const JitPerlCallSpec *ps = &cg->fn->perl_call_sites[ins->imm_u32];
                const JitPerlCallRuntime *rt = &reg->perl_call_sites[ins->imm_u32];
                U16 si;
                U8 ai;
                ir_ref out_p, jmp_ret, if_throw, sig_p, pdb_p, if_ev;

                /* 1. Spill live unboxed variables back to Perl SVs before calling Perl. */
                for (si = 0; si < ps->num_spills; si++) {
                    U16 v = ps->spill_vars[si];
                    ir_ref sv_dst = var_svs[v];
                    ir_ref vv = val_map[ps->spill_vals[si]];
                    if (cg->fn->vars[v].loop_type == JT_F64) {
#ifdef MULTIPLICITY
                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_sv_setnv_safe), thx_ref, sv_dst, vv);
#else
                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_setnv_safe), sv_dst, vv);
#endif
                    }
                    else {
                        ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv_dst, (intptr_t)JIT_OFF_SV_FLAGS));
                        ir_ref svt = ir_AND_U32(sf, ir_CONST_U32(SVTYPEMASK));
                        ir_ref fl_ok = ir_AND_B(
                            ir_EQ(ir_AND_U32(sf, ir_CONST_U32(JIT_SV_WRITE_FLAGS_MASK)),
                                  ir_CONST_U32(JIT_SV_WRITE_IV_FLAGS)),
                            ir_OR_B(ir_EQ(svt, ir_CONST_U32(SVt_IV)),
                                    ir_OR_B(ir_EQ(svt, ir_CONST_U32(SVt_PVIV)),
                                            ir_EQ(svt, ir_CONST_U32(SVt_PVNV)))));
                        ir_ref if_iv = ir_IF(fl_ok);
                        ir_ref sp_end0, sp_end1;
                        ir_IF_TRUE(if_iv);
                        {
                            ir_ref any_p = ir_LOAD_A(ir_ADD_OFFSET(sv_dst, (intptr_t)JIT_OFF_SV_ANY));
                            ir_STORE(ir_ADD_OFFSET(any_p, (intptr_t)JIT_OFF_XPVIV_IV), vv);
                            sp_end0 = ir_END();
                        }
                        ir_IF_FALSE_cold(if_iv);
                        {
#ifdef MULTIPLICITY
                            ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_sv_setiv_safe), thx_ref, sv_dst, vv);
#else
                            ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_setiv_safe), sv_dst, vv);
#endif
                            sp_end1 = ir_END();
                        }
                        ir_MERGE_2(sp_end0, sp_end1);
                    }
                }

                /* 2. Populate argument buffer for non-padix args. */
                for (ai = 0; ai < ps->argc; ai++) {
                    if (ps->arg_padix[ai] != 0) {
                        continue;
                    }
                    {
                        ir_ref slot = ir_ADD_OFFSET(pc_val_buf, (intptr_t)(ai * sizeof(JitValue)));
                        ir_ref av   = val_map[ps->arg_vals[ai]];
                        if (ps->arg_types[ai] == JT_BOOL) {
                            av = ir_ZEXT_I64(av);
                        }
                        ir_STORE(slot, av);
                    }
                }

                /* 3. Call Perl via jit_perl_call with JMPENV guard. */
                out_p = (ps->want_val == 2) ? val_map[ins->op1]
                      : ((ps->want_val == 1) ? scratch_sv_slot : ir_CONST_ADDR(NULL));
                if (ps->argc == 0 && !ps->is_method && ps->want_val != 2 && rt->sub_slot) {
                    jmp_ret = jit_emit_slot_0arg_fast(ctx, thx_ref, rt,
                                                      (ps->want_val == 1) ? scratch_sv_slot : IR_UNUSED,
                                                      cg->sret_slot, FALSE, TRUE);
                }
                else {
#ifdef MULTIPLICITY
                    jmp_ret = ir_CALL_5(IR_I32, ir_CONST_ADDR(jit_perl_call),
                                        thx_ref, ir_CONST_ADDR(rt), pc_val_buf, out_p, mut_iter_slot);
#else
                    jmp_ret = ir_CALL_4(IR_I32, ir_CONST_ADDR(jit_perl_call),
                                        ir_CONST_ADDR(rt), pc_val_buf, out_p, mut_iter_slot);
#endif
                }
                if_throw = ir_IF(ir_GT(jmp_ret, ir_CONST_I32(0)));
                ir_IF_TRUE_cold(if_throw);
                if (cg->fn->kind == JIT_LOOP_PATTERN_B) {
#ifdef MULTIPLICITY
                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), thx_ref, iter_av);
#else
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), iter_av);
#endif
                }
                {
                    ir_ref catch_f = ir_LOAD_U8(ir_CONST_ADDR(jit_runtime_loop_catch_throw_addr()));
                    ir_ref if_catch = ir_IF(ir_NE(catch_f, ir_CONST_U8(0)));
                    ir_IF_TRUE(if_catch);
                    ir_STORE(ir_CONST_ADDR(jit_runtime_pending_jmp_ret_addr()), jmp_ret);
                    ir_RETURN(ir_CONST_ADDR(JIT_LOOP_THROW_SENTINEL));
                    ir_IF_FALSE(if_catch);
                }
#ifdef MULTIPLICITY
                ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_rethrow_jmpenv), thx_ref, jmp_ret);
#else
                ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_rethrow_jmpenv), jmp_ret);
#endif
                ir_UNREACHABLE();
                ir_IF_FALSE(if_throw);

                if (cg->kb_sv_slot != IR_UNUSED) {
                    ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                }
                if (cg->ro_clean_slot != IR_UNUSED) {
                    ir_STORE(cg->ro_clean_slot, ir_CONST_U8(0));
                }

                if (ps->want_val == 1) {
                    val_map[cur] = ir_LOAD_A(scratch_sv_slot);
                }

                if (ps->iter_arg_mask != 0) {
                    ir_ref if_iter_mut = ir_IF(ir_LT(jmp_ret, ir_CONST_I32(0)));
                    ir_IF_TRUE_cold(if_iter_mut);
                    jit_emit_deopt_call_ex(ctx, thx_ref, reg, (U16)ins->snap_id,
                                           &cg->fn->snaps[ins->snap_id], live_buf, val_map,
                                           ir_LOAD_A(mut_iter_slot));
                    ir_IF_FALSE(if_iter_mut);
                }

                /* 4. Post-call safety: check signals/debugger, loop-local refcnts,
                 * and Pattern B array/element stability. */
                sig_p = ir_LOAD_I32(JIT_PL_ADDR(thx_ref, sig_pending));
                pdb_p = ir_LOAD_U32(JIT_PL_ADDR(thx_ref, perldb));
                if_ev = ir_IF(ir_OR_B(ir_NE(sig_p, ir_CONST_I32(0)),
                                      ir_NE(pdb_p, ir_CONST_U32(0))));
                ir_IF_TRUE_cold(if_ev);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_ev);

                for (ai = 0; ai < ps->argc; ai++) {
                    if (ps->arg_padix[ai] != 0) {
                        U16 lv;
                        for (lv = 0; lv < cg->fn->num_vars; lv++) {
                            if ((cg->fn->vars[lv].flags & JIT_VAR_LOOP_LOCAL)
                                && cg->fn->vars[lv].loop_type == JT_SV
                                && cg->fn->vars[lv].padix == ps->arg_padix[ai]
                                && var_svs[lv] != IR_UNUSED) {
                                ir_ref rc = ir_LOAD_U32(ir_ADD_OFFSET(var_svs[lv],
                                                                      (intptr_t)JIT_OFF_SV_REFCNT));
                                ir_ref if_rc = ir_IF(ir_NE(rc, ir_CONST_U32(1)));
                                ir_IF_TRUE_cold(if_rc);
                                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                                ir_IF_FALSE(if_rc);
                                break;
                            }
                        }
                    }
                }

                if (cg->fn->kind == JIT_LOOP_PATTERN_B) {
                    const JitSnapSpec *psnap = &cg->fn->snaps[ins->snap_id];
                    ir_ref avf  = ir_LOAD_U32(ir_ADD_OFFSET(iter_av, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref av_b = ir_LOAD_A(ir_ADD_OFFSET(iter_av, (intptr_t)JIT_OFF_AV_ARRAY));
                    ir_ref av_f = ir_LOAD_I64(ir_ADD_OFFSET(
                        ir_LOAD_A(ir_ADD_OFFSET(iter_av, (intptr_t)JIT_OFF_SV_ANY)),
                        (intptr_t)JIT_OFF_XPVAV_FILL));
                    ir_ref mut_cond = ir_OR_B(
                        ir_OR_B(ir_NE(ir_AND_U32(avf, ir_CONST_U32(JIT_AV_PLAIN_MASK)),
                                      ir_CONST_U32(JIT_AV_PLAIN_EXPECT)),
                                ir_NE(av_b, ary_base_ref)),
                        ir_NE(av_f, ary_fill_ref));
                    ir_ref if_mut = ir_IF(mut_cond);
                    ir_IF_TRUE_cold(if_mut);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            psnap, live_buf, val_map);
                    ir_IF_FALSE(if_mut);
                    if (psnap->loop_cur_val_id >= 0 && psnap->loop_elem_val_id >= 0) {
                        ir_ref cur_ix  = val_map[psnap->loop_cur_val_id];
                        ir_ref cur_el  = val_map[psnap->loop_elem_val_id];
                        ir_ref slot_el = ir_LOAD_A(ir_ADD_A(
                            ary_base_ref, ir_SHL_A(ir_BITCAST_A(cur_ix), ir_CONST_ADDR(3))));
                        ir_ref if_el = ir_IF(ir_NE(slot_el, cur_el));
                        ir_IF_TRUE_cold(if_el);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                psnap, live_buf, val_map);
                        ir_IF_FALSE(if_el);
                    }
                }
                break;
            }

            case JIR_RELOAD_IV:
            case JIR_RELOAD_NV: {
                const JitVarInfo *vi = &cg->fn->vars[ins->imm_u32];
                bool is_nv = (ins->op == JIR_RELOAD_NV);
                bool is_wr = ((vi->flags & (JIT_VAR_WRITTEN | JIT_VAR_LOOP_LOCAL)) != 0);
                ir_ref sv = var_svs[ins->imm_u32];
                ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref bad_cond;
                if (is_wr) {
                    U32 exp_f = is_nv ? JIT_SV_WRITE_NV_FLAGS : JIT_SV_WRITE_IV_FLAGS;
                    ir_ref f_ok = ir_EQ(ir_AND_U32(sf, ir_CONST_U32(JIT_SV_WRITE_FLAGS_MASK)),
                                        ir_CONST_U32(exp_f));
                    ir_ref sv_t = ir_AND_U32(sf, ir_CONST_U32(SVTYPEMASK));
                    ir_ref t_ok = is_nv
                                  ? ir_OR_B(ir_EQ(sv_t, ir_CONST_U32(SVt_NV)),
                                            ir_EQ(sv_t, ir_CONST_U32(SVt_PVNV)))
                                  : ir_OR_B(ir_EQ(sv_t, ir_CONST_U32(SVt_IV)),
                                            ir_OR_B(ir_EQ(sv_t, ir_CONST_U32(SVt_PVIV)),
                                                    ir_EQ(sv_t, ir_CONST_U32(SVt_PVNV))));
                    bad_cond = ir_EQ(ir_AND_B(f_ok, t_ok), ir_CONST_BOOL(0));
                }
                else {
                    U32 rmask = is_nv ? JIT_SV_READ_NV_MASK : (JIT_SV_READ_IV_MASK | SVf_NOK);
                    U32 rexpt = is_nv ? JIT_SV_READ_NV_EXPECT : JIT_SV_READ_IV_EXPECT;
                    bad_cond = ir_NE(ir_AND_U32(sf, ir_CONST_U32(rmask)), ir_CONST_U32(rexpt));
                }
                if (fn_use_rc_guard || (vi->flags & (JIT_VAR_LOOP_LOCAL | JIT_VAR_OBJECT_FIELD))) {
                    U32 base_rc = (vi->flags & JIT_VAR_OBJECT_FIELD) ? 2U : 1U;
                    ir_ref rc = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_REFCNT));
                    bad_cond = ir_OR_B(bad_cond, ir_NE(rc, ir_CONST_U32(base_rc)));
                }
                {
                    ir_ref if_bad = ir_IF(bad_cond);
                    ir_IF_TRUE_cold(if_bad);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_bad);
                }
                if (is_nv) {
                    val_map[cur] = ir_LOAD_D(ir_ADD_OFFSET(
                        ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                        (intptr_t)JIT_OFF_XPVNV_NV));
                }
                else {
                    val_map[cur] = ir_LOAD_I64(ir_ADD_OFFSET(
                        ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                        (intptr_t)JIT_OFF_XPVIV_IV));
                }
                break;
            }

            case JIR_SV_SUBSTR: {
                ir_ref src     = val_map[ins->op1];
                ir_ref off     = val_map[ins->op2];
                ir_ref targ    = ins->imm_ptr
                    ? ir_CONST_ADDR(ins->imm_ptr)
                    : ir_LOAD_A(ir_ADD_OFFSET(curpad, (intptr_t)(ins->imm_u32 * sizeof(SV *))));
                bool has_len   = (ins->op3 != JIT_VAL_NONE);
                bool is_len1   = (has_len && cg->fn->insns[ins->op3].op == JIR_CONST_I64
                                  && cg->fn->insns[ins->op3].imm_i64 == 1);
                ir_ref len_ref = has_len ? val_map[ins->op3] : ir_CONST_I64(0);

                if (is_len1) {
                    ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(src, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref tf = ir_LOAD_U32(ir_ADD_OFFSET(targ, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref ok_hdr = ir_AND_B(
                        ir_AND_B(
                            ir_NE(src, targ),
                            ir_EQ(ir_AND_U32(sf, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                  ir_CONST_U32(JIT_SV_READ_PV_EXPECT))),
                        ir_AND_B(
                            ir_EQ(ir_AND_U32(tf, ir_CONST_U32(JIT_SV_WRITE_PV_MASK)),
                                  ir_CONST_U32(JIT_SV_WRITE_PV_EXPECT)),
                            ir_ULE(ir_AND_U32(tf, ir_CONST_U32(SVTYPEMASK)),
                                   ir_CONST_U32(SVt_PVMG))));
                    ir_ref if_hdr = ir_IF(ok_hdr);
                    ir_ref end_fast, end_slow, val_fast, val_slow, slow_0, slow_1;

                    ir_IF_TRUE(if_hdr);
                    {
                        ir_ref src_any  = ir_LOAD_A(ir_ADD_OFFSET(src, (intptr_t)JIT_OFF_SV_ANY));
                        ir_ref slen     = ir_LOAD_I64(ir_ADD_OFFSET(src_any, (intptr_t)JIT_OFF_XPV_CUR));
                        ir_ref targ_any = ir_LOAD_A(ir_ADD_OFFSET(targ, (intptr_t)JIT_OFF_SV_ANY));
                        ir_ref tlen     = ir_LOAD_I64(ir_ADD_OFFSET(targ_any, (intptr_t)JIT_OFF_XPV_LEN));
                        ir_ref if_inb   = ir_IF(ir_AND_B(ir_UGT(slen, off),
                                                         ir_UGT(tlen, ir_CONST_I64(1))));
                        ir_IF_TRUE(if_inb);
                        {
                            ir_ref spv = ir_LOAD_A(ir_ADD_OFFSET(src, (intptr_t)JIT_OFF_SV_PVX));
                            ir_ref dpv = ir_LOAD_A(ir_ADD_OFFSET(targ, (intptr_t)JIT_OFF_SV_PVX));
                            ir_ref b0  = ir_LOAD_U8(ir_ADD_A(spv, ir_BITCAST_A(off)));
                            ir_STORE(dpv, b0);
                            ir_STORE(ir_ADD_OFFSET(dpv, 1), ir_CONST_U8(0));
                            ir_STORE(ir_ADD_OFFSET(targ_any, (intptr_t)JIT_OFF_XPV_CUR),
                                     ir_CONST_I64(1));
                            if (cg->kb_sv_slot != IR_UNUSED) {
                                ir_STORE(cg->kb_sv_slot, targ);
                                ir_STORE(cg->kb_byte_slot, b0);
                            }
                            val_fast = targ;
                            end_fast = ir_END();
                        }
                        ir_IF_FALSE_cold(if_inb);
                        slow_0 = ir_END();
                    }
                    ir_IF_FALSE_cold(if_hdr);
                    slow_1 = ir_END();
                    ir_MERGE_2(slow_0, slow_1);
                    if (cg->kb_sv_slot != IR_UNUSED) {
                        ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                    }
                    {
                        ir_ref cargs[7];
                        uint32_t na = 0;
                        ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                        cargs[na++] = thx_ref;
#endif
                        cargs[na++] = src;
                        cargs[na++] = off;
                        cargs[na++] = len_ref;
                        cargs[na++] = ir_CONST_BOOL(1);
                        cargs[na++] = targ;
                        cargs[na++] = scratch_sv_slot;
                        ok = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(jit_sv_substr), na, cargs);
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_fail);
                        val_slow = ir_LOAD_A(scratch_sv_slot);
                        end_slow = ir_END();
                    }
                    ir_MERGE_2(end_fast, end_slow);
                    val_map[cur] = ir_PHI_2(IR_ADDR, val_fast, val_slow);
                }
                else {
                    ir_ref cargs[7];
                    uint32_t na = 0;
                    ir_ref ok, if_fail;
                    if (cg->kb_sv_slot != IR_UNUSED) {
                        ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
                    }
#ifdef MULTIPLICITY
                    cargs[na++] = thx_ref;
#endif
                    cargs[na++] = src;
                    cargs[na++] = off;
                    cargs[na++] = len_ref;
                    cargs[na++] = ir_CONST_BOOL(has_len ? 1 : 0);
                    cargs[na++] = targ;
                    cargs[na++] = scratch_sv_slot;
                    ok = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(jit_sv_substr), na, cargs);
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    val_map[cur] = ir_LOAD_A(scratch_sv_slot);
                }
                break;
            }

            case JIR_AV_POP:
            case JIR_AV_SHIFT: {
                bool want_val = (ins->imm_u8 != 0);
                ir_ref iav = (cg->fn->kind == JIT_LOOP_PATTERN_B) ? iter_av : ir_CONST_ADDR(NULL);
                ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                ok = ir_CALL_6(IR_BOOL, ir_CONST_ADDR(jit_av_pop_shift),
                               thx_ref, val_map[ins->op1], iav,
                               ir_CONST_BOOL(ins->op == JIR_AV_SHIFT ? 1 : 0),
                               ir_CONST_BOOL(want_val ? 1 : 0),
                               scratch_sv_slot);
#else
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_av_pop_shift),
                               val_map[ins->op1], iav,
                               ir_CONST_BOOL(ins->op == JIR_AV_SHIFT ? 1 : 0),
                               ir_CONST_BOOL(want_val ? 1 : 0),
                               scratch_sv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                if (want_val) {
                    val_map[cur] = ir_LOAD_A(scratch_sv_slot);
                }
                break;
            }

            case JIR_AV_PUSH_IV:
            case JIR_AV_PUSH_NV:
            case JIR_AV_PUSH_SV: {
                void *helper = (ins->op == JIR_AV_PUSH_NV)
                               ? (void *)jit_av_push_nv
                               : ((ins->op == JIR_AV_PUSH_SV)
                                  ? (void *)jit_av_push_sv : (void *)jit_av_push_iv);
                ir_ref iav = (cg->fn->kind == JIT_LOOP_PATTERN_B) ? iter_av : ir_CONST_ADDR(NULL);
                ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(helper),
                               thx_ref, val_map[ins->op1], val_map[ins->op2], iav);
#else
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(helper),
                               val_map[ins->op1], val_map[ins->op2], iav);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                break;
            }

            case JIR_CURPM_PUSH: {
                ir_ref cur_pm = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curpm));
                ir_STORE(ir_ADD_OFFSET(live_buf,
                         (intptr_t)((max_live - 8 + ins->imm_u8) * sizeof(JitValue))),
                         cur_pm);
                break;
            }

            case JIR_CURPM_POP: {
                ir_ref old_pm = ir_LOAD_A(ir_ADD_OFFSET(live_buf,
                         (intptr_t)((max_live - 8 + ins->imm_u8) * sizeof(JitValue))));
                ir_STORE(JIT_PL_ADDR(thx_ref, curpm), old_pm);
                break;
            }

            case JIR_JMP:
                if (bb->succ[0] == cg->fn->header_bb) {
                    for (v_idx = 0; v_idx < cg->fn->num_vars; v_idx++) {
                        if ((cg->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL)
                            && cg->fn->vars[v_idx].loop_type == JT_SV
                            && var_svs[v_idx] != IR_UNUSED) {
#ifdef MULTIPLICITY
                            ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_clear_padlocal),
                                      thx_ref, var_svs[v_idx]);
#else
                            ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_sv_clear_padlocal),
                                      var_svs[v_idx]);
#endif
                        }
                    }
                    if (fn_has_mortals) {
                        ir_ref cur_tmps = ir_LOAD_I64(JIT_PL_ADDR(thx_ref, tmps_ix));
                        ir_ref if_gt    = ir_IF(ir_GT(cur_tmps, entry_tmps_ix_ref));
                        ir_ref end_t, end_f;
                        ir_IF_TRUE_cold(if_gt);
#ifdef MULTIPLICITY
                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_unwind_tmps_above),
                                  thx_ref, entry_tmps_ix_ref, ir_CONST_BOOL(0));
#else
                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_unwind_tmps_above),
                                  entry_tmps_ix_ref, ir_CONST_BOOL(0));
#endif
                        end_t = ir_END();
                        ir_IF_FALSE(if_gt);
                        end_f = ir_END();
                        ir_MERGE_2(end_t, end_f);
                    }
                }
                bb_info[b_idx].out_end = (bb->succ[0] == cg->fn->header_bb)
                                         ? ir_LOOP_END() : ir_END();
                break;

            case JIR_BR: {
                ir_ref if_n = ir_IF(val_map[ins->op1]);
                ir_IF_TRUE(if_n);
                bb_info[b_idx].out_branch_end[0] = ir_END();
                ir_IF_FALSE(if_n);
                bb_info[b_idx].out_branch_end[1] = ir_END();
                break;
            }

            case JIR_RET_EXIT: {
                if (b_idx == cg->fn->exit_bb) {
                    for (v_idx = 0; v_idx < cg->fn->num_vars; v_idx++) {
                        const JitVarInfo *vi = &cg->fn->vars[v_idx];
                        I32 ev_id = cg->fn->exit_vals[v_idx];
                        if (ev_id < 0 || (vi->flags & (JIT_VAR_LOOP_LOCAL | JIT_VAR_LOOP_ITER))
                            || !(vi->flags & JIT_VAR_WRITTEN)
                            || vi->loop_type == JT_SV) {
                            continue;
                        }
                        if (vi->entry_type == vi->loop_type) {
                            ir_ref any_p = ir_LOAD_A(ir_ADD_OFFSET(var_svs[v_idx], (intptr_t)JIT_OFF_SV_ANY));
                            ir_ref dst_p = ir_ADD_OFFSET(any_p, (intptr_t)(
                                vi->loop_type == JT_F64 ? JIT_OFF_XPVNV_NV : JIT_OFF_XPVIV_IV));
                            ir_STORE(dst_p, val_map[ev_id]);
                        }
                        else {
                            /* Entry was IV, loop promoted to NV */
#ifdef MULTIPLICITY
                            ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_sv_setnv_safe),
                                      thx_ref, var_svs[v_idx], val_map[ev_id]);
#else
                            ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_setnv_safe),
                                      var_svs[v_idx], val_map[ev_id]);
#endif
                        }
                    }
                }
                if (cg->fn->has_regex_match) {
                    ir_STORE(JIT_PL_ADDR(thx_ref, curpm), saved_curpm_ref);
                }
                if (cg->fn->kind == JIT_LOOP_PATTERN_B) {
#ifdef MULTIPLICITY
                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), thx_ref, iter_av);
#else
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), iter_av);
#endif
                }
                if (cg->fn->kind == JIT_LOOP_PATTERN_LIST) {
#ifdef MULTIPLICITY
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_enteriter_pop_list), thx_ref);
#else
                    ir_CALL(IR_VOID, ir_CONST_ADDR(jit_enteriter_pop_list));
#endif
                }
                {
                    U16 v_idx;
                    for (v_idx = 0; v_idx < cg->fn->num_vars; v_idx++) {
                        const JitVarInfo *vi = &cg->fn->vars[v_idx];
                        if ((vi->flags & JIT_VAR_LOOP_LOCAL) && vi->loop_type == JT_SV
                            && var_svs[v_idx] != IR_UNUSED) {
#ifdef MULTIPLICITY
                            ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_clear_padlocal),
                                      thx_ref, var_svs[v_idx]);
#else
                            ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_sv_clear_padlocal),
                                      var_svs[v_idx]);
#endif
                        }
                    }
                    if (fn_has_mortals) {
                        ir_ref cur_tmps = ir_LOAD_I64(JIT_PL_ADDR(thx_ref, tmps_ix));
                        ir_ref if_gt    = ir_IF(ir_GT(cur_tmps, entry_tmps_ix_ref));
                        ir_ref end_t, end_f;
                        ir_IF_TRUE_cold(if_gt);
#ifdef MULTIPLICITY
                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_unwind_tmps_above),
                                  thx_ref, entry_tmps_ix_ref, ir_CONST_BOOL(1));
#else
                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_unwind_tmps_above),
                                  entry_tmps_ix_ref, ir_CONST_BOOL(1));
#endif
                        end_t = ir_END();
                        ir_IF_FALSE(if_gt);
                        end_f = ir_END();
                        ir_MERGE_2(end_t, end_f);
                    }
                }
                if (cg->fn->want_mode != OPf_WANT_VOID) {
                    ir_ref is_last_ref = (ins->op1 != JIT_VAL_NONE)
                                         ? val_map[ins->op1]
                                         : ir_CONST_BOOL(ins->imm_u8 ? 1 : 0);
#ifdef MULTIPLICITY
                    ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_loop_exit_push_want),
                              thx_ref, ir_CONST_U8(cg->fn->want_mode), is_last_ref);
#else
                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_loop_exit_push_want),
                              ir_CONST_U8(cg->fn->want_mode), is_last_ref);
#endif
                }
                ir_RETURN(ir_CONST_ADDR(reg->exit_op));
                break;
            }

            case JIR_RET_SUB: {
                const JitRetSite *rs = &cg->fn->ret_sites[ins->imm_u32];
                ir_ref ret_val = val_map[ins->op1];
                bool has_sv_ll = FALSE;
                void *ret_helper;
                ir_ref ret_op;

                for (v_idx = 0; v_idx < cg->fn->num_vars; v_idx++) {
                    const JitVarInfo *vi = &cg->fn->vars[v_idx];
                    I32 rv_id = rs->var_vals[v_idx];
                    if ((vi->flags & JIT_VAR_LOOP_LOCAL) && vi->loop_type == JT_SV
                        && var_svs[v_idx] != IR_UNUSED) {
                        has_sv_ll = TRUE;
                        continue;
                    }
                    if (rv_id < 0 || (vi->flags & (JIT_VAR_LOOP_LOCAL | JIT_VAR_LOOP_ITER))
                        || !(vi->flags & JIT_VAR_WRITTEN)
                        || vi->loop_type == JT_SV) {
                        continue;
                    }
                    if (vi->entry_type == vi->loop_type) {
                        ir_ref any_p = ir_LOAD_A(ir_ADD_OFFSET(var_svs[v_idx], (intptr_t)JIT_OFF_SV_ANY));
                        ir_ref dst_p = ir_ADD_OFFSET(any_p, (intptr_t)(
                            vi->loop_type == JT_F64 ? JIT_OFF_XPVNV_NV : JIT_OFF_XPVIV_IV));
                        ir_STORE(dst_p, val_map[rv_id]);
                    }
                    else {
#ifdef MULTIPLICITY
                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_sv_setnv_safe),
                                  thx_ref, var_svs[v_idx], val_map[rv_id]);
#else
                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_setnv_safe),
                                  var_svs[v_idx], val_map[rv_id]);
#endif
                    }
                }
                if (ins->type == JT_SV && has_sv_ll) {
#ifdef MULTIPLICITY
                    ret_val = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_mortalcopy_safe),
                                        thx_ref, ret_val);
#else
                    ret_val = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(jit_sv_mortalcopy_safe),
                                        ret_val);
#endif
                }
                if (has_sv_ll) {
                    for (v_idx = 0; v_idx < cg->fn->num_vars; v_idx++) {
                        const JitVarInfo *vi = &cg->fn->vars[v_idx];
                        if ((vi->flags & JIT_VAR_LOOP_LOCAL) && vi->loop_type == JT_SV
                            && var_svs[v_idx] != IR_UNUSED) {
#ifdef MULTIPLICITY
                            ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_clear_padlocal),
                                      thx_ref, var_svs[v_idx]);
#else
                            ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_sv_clear_padlocal),
                                      var_svs[v_idx]);
#endif
                        }
                    }
                }
                if (cg->fn->has_regex_match) {
                    ir_STORE(JIT_PL_ADDR(thx_ref, curpm), saved_curpm_ref);
                }
                if (cg->fn->kind == JIT_LOOP_PATTERN_B) {
#ifdef MULTIPLICITY
                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), thx_ref, iter_av);
#else
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), iter_av);
#endif
                }
                if (cg->fn->kind == JIT_LOOP_PATTERN_LIST) {
#ifdef MULTIPLICITY
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_enteriter_pop_list), thx_ref);
#else
                    ir_CALL(IR_VOID, ir_CONST_ADDR(jit_enteriter_pop_list));
#endif
                }
                if (ins->type == JT_I64)      ret_helper = (void *)jit_loop_return_sub_iv;
                else if (ins->type == JT_F64) ret_helper = (void *)jit_loop_return_sub_nv;
                else                          ret_helper = (void *)jit_loop_return_sub_sv;
#ifdef MULTIPLICITY
                ret_op = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(ret_helper), thx_ref, ret_val);
#else
                ret_op = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(ret_helper), ret_val);
#endif
                ir_RETURN(ret_op);
                break;
            }

            case JIR_DEOPT_COLD:
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                break;

            default:
                break;
            }
            if (cg->kb_sv_slot != IR_UNUSED
                && ins->op != JIR_SV_SUBSTR
                && (jit_ir_op_effects(ins->op)
                    & (JIT_EFF_MAY_MUTATE_SV | JIT_EFF_MAY_MUTATE_CONT | JIT_EFF_MAY_REENTER)) != 0) {
                ir_STORE(cg->kb_sv_slot, ir_CONST_ADDR(NULL));
            }
            if (!fn_use_rc_guard
                && (ins->op == JIR_HV_FETCH_CONST || ins->op == JIR_HV_FETCH_DYN
                    || ins->op == JIR_AV_FETCH || ins->op == JIR_OBJ_FIELD)) {
                U16 av_i;
                for (av_i = 0; av_i < cg->fn->num_vars; av_i++) {
                    if (((cg->fn->vars[av_i].flags & JIT_VAR_WRITTEN) || fn_has_mem_store)
                        && cg->fn->vars[av_i].loop_type != JT_SV
                        && !(cg->fn->vars[av_i].flags & JIT_VAR_OBJECT_FIELD)
                        && var_svs[av_i] != IR_UNUSED) {
                        ir_ref if_al = ir_IF(ir_EQ(val_map[cur], var_svs[av_i]));
                        ir_IF_TRUE_cold(if_al);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &cg->fn->snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_al);
                    }
                }
            }
}
