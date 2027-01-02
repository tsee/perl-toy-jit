#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <stdlib.h>
#include <string.h>

#include "jit_frontend.h"
#include "jit_sub.h"
#include "jit_stateful_sub.h"
#include "jit_mapgrep.h"
#include "jit_codegen_internal.h"

static bool
jit_op_subtree_forbids_loop_sub(const OP *op, U16 depth)
{
    const OP *k;
    if (!op || depth > 64) {
        return TRUE;
    }
    if (op->op_type == OP_RETURN || op->op_type == OP_GOTO || op->op_type == OP_CALLER) {
        return TRUE;
    }
    if ((op->op_type == OP_LAST || op->op_type == OP_NEXT || op->op_type == OP_REDO)
        && !(op->op_flags & OPf_SPECIAL)) {
        /* Labeled loop control (e.g. last OUTER) could target an outer loop */
        return TRUE;
    }
    if (op->op_flags & OPf_KIDS) {
        for (k = cUNOPx((OP *)op)->op_first; k; k = OpSIBLING(k)) {
            if (jit_op_subtree_forbids_loop_sub(k, (U16)(depth + 1))) {
                return TRUE;
            }
        }
    }
    return FALSE;
}

static bool
jit_check_loop_sub_eligible(const JitFunc *fn)
{
    OP *nxt;
    U16 v;
    if (!fn || fn->kind != JIT_LOOP_PATTERN_C
        || fn->num_ret_sites > 0
        || !fn->loop_op || !fn->exit_op) {
        return FALSE;
    }
    for (v = 0; v < fn->num_vars; v++) {
        if (fn->vars[v].flags & JIT_VAR_LOOP_LOCAL) {
            return FALSE;
        }
    }
    nxt = fn->exit_op;
    while (nxt && nxt->op_type == OP_NULL) {
        nxt = nxt->op_next;
    }
    if (!nxt || nxt->op_type != OP_LEAVESUB) {
        return FALSE;
    }
    if (!fn->loop_op->op_lastop
        || jit_op_subtree_forbids_loop_sub(fn->loop_op->op_lastop, 0)) {
        return FALSE;
    }
    return TRUE;
}

static bool
jit_populate_snapshots(const JitFunc *fn, JitRegion *reg, U16 *out_max_live)
{
    U32 total_slots = 0;
    U16 i;
    U16 max_live = 0;

    for (i = 0; i < fn->num_snaps; i++) {
        total_slots += fn->snaps[i].num_pad_slots + fn->snaps[i].num_stack_slots
                       + fn->snaps[i].num_alive_locals;
    }

    reg->snapshots = (DeoptSnapshot *)calloc(fn->num_snaps ? fn->num_snaps : 1,
                                             sizeof(DeoptSnapshot));
    reg->slots_buf = (DeoptSlot *)calloc(total_slots ? total_slots : 1,
                                         sizeof(DeoptSlot));
    if (!reg->snapshots || !reg->slots_buf) {
        return FALSE;
    }
    reg->num_snapshots = fn->num_snaps;

    {
        U32 slot_off = 0;
        for (i = 0; i < fn->num_snaps; i++) {
            const JitSnapSpec *sp = &fn->snaps[i];
            DeoptSnapshot *ds = &reg->snapshots[i];
            U16 live_idx = 0;
            U16 k;

            ds->resume_op          = sp->resume_op;
            ds->resume_cop         = sp->resume_cop;
            ds->rebuild_loop_cx    = sp->rebuild_loop_cx;
            ds->block_depth        = sp->block_depth;
            ds->check_signals      = sp->check_signals;
            ds->loop_iter_is_defgv = sp->loop_iter_is_defgv;
            ds->loop_is_reversed   = sp->loop_is_reversed;
            ds->push_mark_at_base  = sp->push_mark_at_base;
            ds->mark_base_slot     = sp->mark_base_slot;
            ds->region             = reg;
            ds->deopt_reason    = sp->deopt_reason;
            ds->loop_iter_padix = fn->iter_padix;
            ds->loop_op         = fn->loop_op;
            ds->slots           = &reg->slots_buf[slot_off];
            ds->num_slots       = (U16)(sp->num_pad_slots + sp->num_stack_slots
                                        + sp->num_alive_locals);

            for (k = 0; k < sp->num_pad_slots; k++) {
                U16 vi = sp->pad_var_idx[k];
                DeoptSlot *sl = &reg->slots_buf[slot_off++];
                sl->val_idx = live_idx++;
                if (fn->vars[vi].flags & JIT_VAR_EXTERNAL_SV) {
                    sl->padix         = 0;
                    sl->ext_sv        = fn->vars[vi].ext_sv;
                    sl->is_loop_local = 0;
                    sl->kind          = (fn->vars[vi].loop_type == JT_F64)
                                        ? DEOPT_DEST_EXT_NV
                                        : ((fn->vars[vi].loop_type == JT_SV)
                                           ? DEOPT_DEST_EXT_SV : DEOPT_DEST_EXT_IV);
                }
                else {
                    sl->padix         = fn->vars[vi].padix;
                    sl->ext_sv        = NULL;
                    sl->is_loop_local = (fn->vars[vi].flags & JIT_VAR_LOOP_LOCAL) ? 1 : 0;
                    sl->kind          = (fn->vars[vi].loop_type == JT_F64)
                                        ? DEOPT_DEST_PAD_NV
                                        : ((fn->vars[vi].loop_type == JT_SV)
                                           ? DEOPT_DEST_PAD_SV : DEOPT_DEST_PAD_IV);
                }
            }
            for (k = 0; k < sp->num_stack_slots; k++) {
                DeoptSlot *sl = &reg->slots_buf[slot_off++];
                sl->kind          = sp->stack_kind[k];
                sl->padix         = sp->stack_padix[k];
                sl->val_idx       = live_idx++;
                sl->is_loop_local = 0;
            }
            for (k = 0; k < sp->num_alive_locals; k++) {
                DeoptSlot *sl = &reg->slots_buf[slot_off++];
                sl->kind          = DEOPT_DEST_PAD_LOCAL_ALIVE;
                sl->padix         = sp->alive_local_padix[k];
                sl->val_idx       = 0;
                sl->is_loop_local = 1;
            }
            if (sp->rebuild_loop_cx == JIT_REBUILD_LAZYIV
                || sp->rebuild_loop_cx == JIT_REBUILD_LAZYIV_BLOCK) {
                ds->loop_cur_val_idx = live_idx++;
                ds->loop_end_val_idx = live_idx++;
            }
            else if (sp->rebuild_loop_cx == JIT_REBUILD_ARY
                     || sp->rebuild_loop_cx == JIT_REBUILD_ARY_BLOCK) {
                ds->loop_ary_val_idx  = live_idx++;
                ds->loop_cur_val_idx  = live_idx++;
                ds->loop_elem_val_idx = live_idx++;
            }
            else if (sp->rebuild_loop_cx == JIT_REBUILD_ARY_ITER) {
                ds->loop_ary_val_idx  = live_idx++;
                ds->loop_cur_val_idx  = live_idx++;
            }
            else if (sp->rebuild_loop_cx == JIT_REBUILD_LIST
                     || sp->rebuild_loop_cx == JIT_REBUILD_LIST_BLOCK) {
                ds->loop_cur_val_idx  = live_idx++;
                ds->loop_elem_val_idx = live_idx++;
            }
            else if (sp->rebuild_loop_cx == JIT_REBUILD_LIST_ITER) {
                ds->loop_cur_val_idx  = live_idx++;
            }
            if (live_idx > max_live) {
                max_live = live_idx;
            }
        }
    }

    if (fn->has_regex_match) {
        for (i = 0; i < fn->num_snaps; i++) {
            reg->snapshots[i].has_saved_curpm     = 1;
            reg->snapshots[i].saved_curpm_val_idx = max_live;
        }
        /* slot 0 = loop-entry PL_curpm; slots 1..8 = nested OP_ENTER curpm stack (P1-2) */
        max_live += 9;
    }

    *out_max_live = max_live;
    return TRUE;
}

static void
jit_cg_free_region(pTHX_ JitRegion *reg)
{
    jit_region_release(aTHX_ reg, TRUE);
}

static void
jit_cg_dfs_rpo(const JitFunc *fn, U16 bb_id, U8 *vis, U16 *rpo_rev, U16 *cnt)
{
    const JitBlock *bb = &fn->blocks[bb_id];
    U8 s;
    if (vis[bb_id]) {
        return;
    }
    vis[bb_id] = 1;
    for (s = 0; s < bb->num_succs; s++) {
        jit_cg_dfs_rpo(fn, bb->succ[s], vis, rpo_rev, cnt);
    }
    rpo_rev[(*cnt)++] = bb_id;
}

JitRegion *
jit_compile_entry(pTHX_ JitEntry *entry)
{
    JitFunc fn;
    JitRegion *reg = NULL;
    U16 max_live = 0;
    ir_ctx ctx_s;
    ir_ctx *ctx = &ctx_s;

    ir_ref thx_ref = IR_UNUSED;
    ir_ref live_buf = IR_UNUSED;
    ir_ref saved_curpm_ref = IR_UNUSED;
    ir_ref entry_tmps_ix_ref = IR_UNUSED;
    bool   fn_has_mortals = FALSE;
    ir_ref scratch_iv_slot = IR_UNUSED;
    ir_ref scratch_sv_slot = IR_UNUSED;
    ir_ref mc_val_buf = IR_UNUSED;
    ir_ref pc_val_buf = IR_UNUSED;
    ir_ref sret_slot = IR_UNUSED;
    ir_ref anon_val_buf = IR_UNUSED;
    ir_ref mut_iter_slot = IR_UNUSED;
    ir_ref kb_sv_slot = IR_UNUSED;
    ir_ref kb_byte_slot = IR_UNUSED;
    ir_ref ro_clean_slot = IR_UNUSED;
    ir_ref ro_truthy_vals[JIT_MAX_VARS];
    ir_ref ro_byte_ok[JIT_MAX_VARS];
    ir_ref ro_byte_vals[JIT_MAX_VARS];
    ir_ref ro_qr_ok[JIT_MAX_CCLASS_SPECS];
    U16    ro_qr_var[JIT_MAX_CCLASS_SPECS];
    bool   has_len1_substr = FALSE;
    bool   need_ro_cache = FALSE;
    U8     need_ro_truthy[JIT_MAX_VARS];
    U8     need_ro_byte[JIT_MAX_VARS];
    U8     need_ro_qr[JIT_MAX_CCLASS_SPECS];
    I32    seed_kb_ins = -1;
    bool   seed_kb_multi = FALSE;
    ir_ref perldb, dis_thr, cond_raw, if_raw, bail_raw_op;
#ifdef PERL_RC_STACK
    ir_ref curstack, cs_flags, cs_info, nonrc_base, if_rc_flags, if_rc_base;
#endif
    ir_ref bail_list = IR_UNUSED;
    ir_ref sp, sbase, mptr, mark_bytes, mark_ptr, sp_diff, if_argc;
    ir_ref sv_lo = IR_UNUSED, sv_hi = IR_UNUSED, curpad;
    ir_ref lo_ref = IR_UNUSED, hi_ref = IR_UNUSED;
    ir_ref iter_av = IR_UNUSED, ary_base_ref = IR_UNUSED, ary_fill_ref = IR_UNUSED;
    ir_ref list_base_ref = IR_UNUSED, list_cnt_ref = IR_UNUSED;
    ir_ref dyn_key_buf = IR_UNUSED;
#ifdef ObjectFIELDS
    ir_ref obj_fields_ref = IR_UNUSED;
    ir_ref self_obj_ref   = IR_UNUSED;
    bool   has_written_obj_field = FALSE;
#endif
    bool   fn_has_mem_store = FALSE;
    bool   fn_has_cold_exits = FALSE;
    bool   fn_use_rc_guard = FALSE;
    ir_ref var_svs[JIT_MAX_VARS];
    ir_ref var_entry_vals[JIT_MAX_VARS];
    ir_ref val_map[JIT_MAX_INSNS];
    CgBlockInfo bb_info[JIT_MAX_BLOCKS];
    U8 vis[JIT_MAX_BLOCKS];
    U16 rpo_rev[JIT_MAX_BLOCKS];
    U16 rpo_cnt = 0;
    I32 rpo_i;
    U16 v_idx;
    void *code_fn;
    JitRejectInfo rej;

    memset(&rej, 0, sizeof(rej));
    if (entry->entry_op->op_type == OP_MAPSTART
        || entry->entry_op->op_type == OP_GREPSTART) {
        return jit_compile_mapgrep_entry(aTHX_ entry);
    }
    if (entry->entry_op->op_type == OP_PUSHMARK) {
        return jit_compile_stateful_sub_entry(aTHX_ entry);
    }
    if (entry->entry_op->op_type == OP_MULTIPARAM
        || entry->entry_op->op_type == OP_PADRANGE
        || entry->entry_op->op_type == OP_SHIFT
        || entry->entry_op->op_type == OP_MULTIDEREF
        || entry->entry_op->op_type == OP_GV
        || entry->entry_op->op_type == OP_AELEMFAST
        || entry->entry_op->op_type == OP_AELEMFAST_LEX
        || entry->entry_op->op_type == OP_PADAV) {
        JitRegion *sreg = jit_compile_sub_entry(aTHX_ entry);
        if (!sreg) {
            sreg = jit_compile_stateful_sub_entry(aTHX_ entry);
        }
        return sreg;
    }
    if (!jit_frontend_build_ir(aTHX_ entry->entry_op, &fn, &rej)) {
        jit_runtime_record_reject(aTHX_ &rej);
        jit_ir_free(&fn);
        return NULL;
    }

    reg = (JitRegion *)calloc(1, sizeof(JitRegion));
    if (!reg) {
        jit_ir_free(&fn);
        return NULL;
    }
    reg->refcnt      = 1;
    reg->sub_alive   = 1;
    reg->entry_op    = entry->entry_op;
    reg->orig_ppaddr = entry->orig_ppaddr;
    reg->exit_op     = fn.exit_op;
    reg->deopt_count = 0;

    if (fn.blocks[fn.header_bb].num_preds != 2) {
        rej.stage  = "codegen";
        rej.reason = "header_preds_ne_2";
        jit_runtime_record_reject(aTHX_ &rej);
        jit_cg_free_region(aTHX_ reg);
        jit_ir_free(&fn);
        return NULL;
    }

    if (!jit_populate_snapshots(&fn, reg, &max_live)) {
        rej.stage  = "codegen";
        rej.reason = "snapshot_alloc_failed";
        jit_runtime_record_reject(aTHX_ &rej);
        jit_cg_free_region(aTHX_ reg);
        jit_ir_free(&fn);
        return NULL;
    }

    if (fn.num_call_guards > 0) {
        U16 cg_i;
        reg->call_guards = (JitCallGuard *)calloc(fn.num_call_guards, sizeof(JitCallGuard));
        if (!reg->call_guards) {
            jit_cg_free_region(aTHX_ reg);
            jit_ir_free(&fn);
            return NULL;
        }
        memcpy(reg->call_guards, fn.call_guards,
               (size_t)fn.num_call_guards * sizeof(JitCallGuard));
        reg->num_call_guards = fn.num_call_guards;
        for (cg_i = 0; cg_i < reg->num_call_guards; cg_i++) {
            if (reg->call_guards[cg_i].cv) {
                SvREFCNT_inc_simple_void_NN((SV *)reg->call_guards[cg_i].cv);
            }
        }
    }

    if (fn.num_cclass_specs > 0) {
        U16 cc_i;
        reg->cclass_specs = (JitCclassSpec *)calloc(fn.num_cclass_specs, sizeof(JitCclassSpec));
        if (!reg->cclass_specs) {
            jit_cg_free_region(aTHX_ reg);
            jit_ir_free(&fn);
            return NULL;
        }
        memcpy(reg->cclass_specs, fn.cclass_specs,
               (size_t)fn.num_cclass_specs * sizeof(JitCclassSpec));
        reg->num_cclass_specs = fn.num_cclass_specs;
        for (cc_i = 0; cc_i < reg->num_cclass_specs; cc_i++) {
            if (reg->cclass_specs[cc_i].expected_rx) {
                (void)ReREFCNT_inc(reg->cclass_specs[cc_i].expected_rx);
            }
        }
    }

    if (fn.num_tok_rx_specs > 0) {
        U16 tk_i;
        reg->tok_rx_specs = (JitTokRxSpec *)calloc(fn.num_tok_rx_specs, sizeof(JitTokRxSpec));
        if (!reg->tok_rx_specs) {
            jit_cg_free_region(aTHX_ reg);
            jit_ir_free(&fn);
            return NULL;
        }
        memcpy(reg->tok_rx_specs, fn.tok_rx_specs,
               (size_t)fn.num_tok_rx_specs * sizeof(JitTokRxSpec));
        reg->num_tok_rx_specs = fn.num_tok_rx_specs;
        for (tk_i = 0; tk_i < reg->num_tok_rx_specs; tk_i++) {
            if (reg->tok_rx_specs[tk_i].expected_rx) {
                (void)ReREFCNT_inc(reg->tok_rx_specs[tk_i].expected_rx);
            }
        }
    }

    if (fn.num_trans_specs > 0) {
        reg->trans_specs = (JitTransSpec *)calloc(fn.num_trans_specs, sizeof(JitTransSpec));
        if (!reg->trans_specs) {
            jit_cg_free_region(aTHX_ reg);
            jit_ir_free(&fn);
            return NULL;
        }
        memcpy(reg->trans_specs, fn.trans_specs,
               (size_t)fn.num_trans_specs * sizeof(JitTransSpec));
        reg->num_trans_specs = fn.num_trans_specs;
    }

    if (fn.num_subst_specs > 0) {
        reg->subst_specs = (JitSubstSpec *)calloc(fn.num_subst_specs, sizeof(JitSubstSpec));
        if (!reg->subst_specs) {
            jit_cg_free_region(aTHX_ reg);
            jit_ir_free(&fn);
            return NULL;
        }
        memcpy(reg->subst_specs, fn.subst_specs,
               (size_t)fn.num_subst_specs * sizeof(JitSubstSpec));
        reg->num_subst_specs = fn.num_subst_specs;
    }

    if (fn.num_perl_call_sites > 0) {
        U16 pc_i;
        reg->perl_call_sites = (JitPerlCallRuntime *)calloc(fn.num_perl_call_sites,
                                                            sizeof(JitPerlCallRuntime));
        if (!reg->perl_call_sites) {
            jit_cg_free_region(aTHX_ reg);
            jit_ir_free(&fn);
            return NULL;
        }
        for (pc_i = 0; pc_i < fn.num_perl_call_sites; pc_i++) {
            const JitPerlCallSpec *src_pc = &fn.perl_call_sites[pc_i];
            JitPerlCallRuntime *dst_pc    = &reg->perl_call_sites[pc_i];
            dst_pc->dispatch_sv   = src_pc->dispatch_sv;
            dst_pc->call_cop      = src_pc->call_cop;
            if (src_pc->callee_first_op && src_pc->callee_cv) {
                dst_pc->sub_slot  = jit_sub_slot_get_or_create(aTHX_ src_pc->callee_first_op,
                                                               src_pc->callee_cv);
                dst_pc->direct_cv = src_pc->callee_cv;
            }
            dst_pc->is_method     = src_pc->is_method;
            dst_pc->want_val      = src_pc->want_val;
            dst_pc->argc          = src_pc->argc;
            dst_pc->iter_arg_mask = src_pc->iter_arg_mask;
            memcpy(dst_pc->arg_types, src_pc->arg_types, sizeof(dst_pc->arg_types));
            memcpy(dst_pc->arg_padix, src_pc->arg_padix, sizeof(dst_pc->arg_padix));
        }
        reg->num_perl_call_sites = fn.num_perl_call_sites;
    }

    if (fn.num_anon_sites > 0) {
        U16 as_i;
        reg->anon_sites = (JitAnonRuntime *)calloc(fn.num_anon_sites,
                                                   sizeof(JitAnonRuntime));
        if (!reg->anon_sites) {
            jit_cg_free_region(aTHX_ reg);
            jit_ir_free(&fn);
            return NULL;
        }
        for (as_i = 0; as_i < fn.num_anon_sites; as_i++) {
            const JitAnonSite *src_as = &fn.anon_sites[as_i];
            JitAnonRuntime    *dst_as = &reg->anon_sites[as_i];
            U8 p;
            dst_as->is_hash             = src_as->is_hash;
            dst_as->nitems              = src_as->nitems;
            dst_as->targ_padix          = src_as->targ_padix;
            dst_as->stash_needs_recheck = (fn.num_perl_call_sites > 0) ? 1 : 0;
            dst_as->bless_stash         = src_as->bless_stash;
            memcpy(dst_as->item_types, src_as->item_types, sizeof(dst_as->item_types));
            for (p = 0; p < (U8)(src_as->nitems / 2); p++) {
                SV *ksv = src_as->const_keys[p];
                dst_as->const_keys[p] = ksv;
                if (ksv && SvIsCOW_shared_hash(ksv)) {
                    HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(ksv));
                    dst_as->key_hashes[p] = hek->hek_hash;
                }
            }
        }
        reg->num_anon_sites = fn.num_anon_sites;
    }

    /* M22: allocate 2-entry inline caches for constant-class JIR_SV_ISA sites. */
    {
        U32 iu;
        U16 n_isa = 0;
        for (iu = 0; iu < fn.num_insns; iu++) {
            if (fn.insns[iu].op == JIR_SV_ISA && fn.insns[iu].imm_u8 == 1) {
                n_isa++;
            }
        }
        if (n_isa > 0) {
            U16 ic_i = 0;
            reg->isa_pics = (JitIsaPic *)calloc(n_isa, sizeof(JitIsaPic));
            if (!reg->isa_pics) {
                jit_cg_free_region(aTHX_ reg);
                jit_ir_free(&fn);
                return NULL;
            }
            reg->num_isa_pics = n_isa;
            for (iu = 0; iu < fn.num_insns; iu++) {
                if (fn.insns[iu].op == JIR_SV_ISA && fn.insns[iu].imm_u8 == 1) {
                    fn.insns[iu].imm_u32 = ic_i++;
                }
            }
        }
    }

    /* Pin callee JitRegions referenced by JIR_CALL_SUB_JIT sites. */
    if (fn.num_sub_call_sites > 0) {
        U16 sc_i, j, n_uniq = 0;
        JitRegion *uniq[JIT_MAX_SUB_CALL_SITES];
        for (sc_i = 0; sc_i < fn.num_sub_call_sites; sc_i++) {
            JitRegion *cr = fn.sub_call_sites[sc_i].callee_reg;
            U16 same_cnt = 0;
            bool seen = FALSE;
            for (j = 0; j < fn.num_sub_call_sites; j++) {
                if (fn.sub_call_sites[j].callee_reg == cr) same_cnt++;
            }
            if ((cr->sub_flags & JIT_SUB_HAS_SCRATCH_SV)
                && cr->sub_ret_type == JT_SV
                && fn.sub_call_sites[sc_i].want_val
                && (same_cnt > 1 || fn.num_perl_call_sites > 0)) {
                fn.sub_call_sites[sc_i].need_ret_copy = 1;
            }
            for (j = 0; j < n_uniq; j++) {
                if (uniq[j] == cr) { seen = TRUE; break; }
            }
            if (!seen) {
                uniq[n_uniq++] = cr;
            }
        }
        reg->pinned_sub_regs = (JitRegion **)calloc(n_uniq, sizeof(JitRegion *));
        if (!reg->pinned_sub_regs) {
            jit_cg_free_region(aTHX_ reg);
            jit_ir_free(&fn);
            return NULL;
        }
        for (j = 0; j < n_uniq; j++) {
            jit_region_retain(uniq[j]);
            reg->pinned_sub_regs[j] = uniq[j];
        }
        reg->num_pinned_sub_regs = n_uniq;
    }

    /* Pin ext_svs (P0-3/P0-6) and allocate dedicated scratch SVs for inlined substr / tr///r / s/// / sub-JIT args. */
    {
        U32 n_pin = 0;
        U32 iu;
        U16 ti, si, sc_i;
        for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
            if (fn.vars[v_idx].ext_sv) n_pin++;
        }
        for (iu = 0; iu < fn.num_insns; iu++) {
            if (fn.insns[iu].op == JIR_SV_SUBSTR && fn.insns[iu].imm_u8 == 1) {
                n_pin++;
            }
        }
        for (ti = 0; ti < reg->num_trans_specs; ti++) {
            if (reg->trans_specs[ti].flags & JIT_TRANS_IS_R) {
                n_pin++;
            }
        }
        for (si = 0; si < reg->num_subst_specs; si++) {
            n_pin++; /* out_sv for /r, or buf_sv for in-place */
            if (!(reg->subst_specs[si].flags & JIT_SUBST_NONDESTRUCT)
                && reg->subst_specs[si].ret_mode == JIT_SUBST_RET_SV_COUNT) {
                n_pin++; /* out_sv for scalar count SV */
            }
        }
        for (sc_i = 0; sc_i < fn.num_sub_call_sites; sc_i++) {
            const JitSubCallSite *sc = &fn.sub_call_sites[sc_i];
            U8 ai;
            for (ai = 0; ai < sc->actual_argc; ai++) {
                if (sc->callee_reg->sub_param_types[ai] == JT_SV
                    && (sc->arg_types[ai] == JT_I64 || sc->arg_types[ai] == JT_F64)) {
                    n_pin++;
                }
            }
            if (sc->need_ret_copy) n_pin++;
        }
        n_pin += fn.num_perl_call_sites;
        for (iu = 0; iu < fn.num_anon_sites; iu++) {
            U8 p;
            if (fn.anon_sites[iu].bless_stash) n_pin++;
            for (p = 0; p < (U8)(fn.anon_sites[iu].nitems / 2); p++) {
                if (fn.anon_sites[iu].const_keys[p]) n_pin++;
            }
            if (fn.anon_sites[iu].is_hash >= 2) {
                for (p = 0; p < fn.anon_sites[iu].nitems; p++) {
                    if (fn.anon_sites[iu].item_types[p] == JT_I64
                        || fn.anon_sites[iu].item_types[p] == JT_F64) {
                        n_pin++;
                    }
                }
            }
        }
        for (iu = 0; iu < fn.num_insns; iu++) {
            if (fn.insns[iu].op == JIR_BLESS && fn.insns[iu].imm_ptr) {
                n_pin++;
            }
            else if (fn.insns[iu].op == JIR_RX_CAPTURE && fn.num_perl_call_sites == 0) {
                bool returned_directly = FALSE;
                U32 rk;
                for (rk = 0; rk < fn.num_insns; rk++) {
                    if (fn.insns[rk].op == JIR_RET_SUB && fn.insns[rk].op1 == (I32)iu) {
                        returned_directly = TRUE;
                        break;
                    }
                }
                if (!returned_directly) {
                    fn.insns[iu].imm_u8 = 1;
                    n_pin++;
                }
            }
        }
        if (n_pin > 0) {
            U16 pi = 0;
            reg->pinned_svs = (SV **)calloc(n_pin, sizeof(SV *));
            if (!reg->pinned_svs) {
                jit_cg_free_region(aTHX_ reg);
                jit_ir_free(&fn);
                return NULL;
            }
            for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
                if (fn.vars[v_idx].ext_sv) {
                    SvREFCNT_inc_simple_void_NN(fn.vars[v_idx].ext_sv);
                    reg->pinned_svs[pi++] = fn.vars[v_idx].ext_sv;
                }
            }
            for (iu = 0; iu < fn.num_insns; iu++) {
                if (fn.insns[iu].op == JIR_SV_SUBSTR && fn.insns[iu].imm_u8 == 1) {
                    SV *scratch = newSV(0);
                    reg->pinned_svs[pi++] = scratch;
                    fn.insns[iu].imm_ptr  = (void *)scratch;
                }
            }
            for (ti = 0; ti < reg->num_trans_specs; ti++) {
                if (reg->trans_specs[ti].flags & JIT_TRANS_IS_R) {
                    SV *scratch = newSVpvn("", 0);
                    reg->pinned_svs[pi++]        = scratch;
                    reg->trans_specs[ti].out_sv  = scratch;
                }
            }
            for (si = 0; si < reg->num_subst_specs; si++) {
                if (reg->subst_specs[si].flags & JIT_SUBST_NONDESTRUCT) {
                    SV *scratch = newSVpvn("", 0);
                    reg->pinned_svs[pi++]       = scratch;
                    reg->subst_specs[si].out_sv = scratch;
                }
                else {
                    SV *buf = newSVpvn("", 0);
                    reg->pinned_svs[pi++]       = buf;
                    reg->subst_specs[si].buf_sv = buf;
                    if (reg->subst_specs[si].ret_mode == JIT_SUBST_RET_SV_COUNT) {
                        SV *cnt = newSViv(0);
                        reg->pinned_svs[pi++]       = cnt;
                        reg->subst_specs[si].out_sv = cnt;
                    }
                }
            }
            for (sc_i = 0; sc_i < fn.num_sub_call_sites; sc_i++) {
                JitSubCallSite *sc = &fn.sub_call_sites[sc_i];
                U8 ai;
                for (ai = 0; ai < sc->actual_argc; ai++) {
                    if (sc->callee_reg->sub_param_types[ai] == JT_SV) {
                        if (sc->arg_types[ai] == JT_I64) {
                            SV *bsv = newSViv(0);
                            reg->pinned_svs[pi++] = bsv;
                            sc->box_svs[ai]       = bsv;
                        }
                        else if (sc->arg_types[ai] == JT_F64) {
                            SV *bsv = newSVnv(0.0);
                            reg->pinned_svs[pi++] = bsv;
                            sc->box_svs[ai]       = bsv;
                        }
                    }
                }
                if (sc->need_ret_copy) {
                    SV *rsv = newSVpvn("", 0);
                    reg->pinned_svs[pi++] = rsv;
                    sc->ret_copy_sv       = rsv;
                }
            }
            {
                U16 pc_i, as_i;
                for (pc_i = 0; pc_i < fn.num_perl_call_sites; pc_i++) {
                    SV *dsv = fn.perl_call_sites[pc_i].dispatch_sv;
                    if (dsv) {
                        SvREFCNT_inc_simple_void_NN(dsv);
                        reg->pinned_svs[pi++] = dsv;
                    }
                }
                for (as_i = 0; as_i < fn.num_anon_sites; as_i++) {
                    U8 p;
                    if (fn.anon_sites[as_i].bless_stash) {
                        SV *ssv = (SV *)fn.anon_sites[as_i].bless_stash;
                        SvREFCNT_inc_simple_void_NN(ssv);
                        reg->pinned_svs[pi++] = ssv;
                    }
                    for (p = 0; p < (U8)(fn.anon_sites[as_i].nitems / 2); p++) {
                        SV *ksv = fn.anon_sites[as_i].const_keys[p];
                        if (ksv) {
                            SvREFCNT_inc_simple_void_NN(ksv);
                            reg->pinned_svs[pi++] = ksv;
                        }
                    }
                    if (fn.anon_sites[as_i].is_hash >= 2) {
                        for (p = 0; p < fn.anon_sites[as_i].nitems; p++) {
                            U8 ty = fn.anon_sites[as_i].item_types[p];
                            if (ty == JT_I64 || ty == JT_F64) {
                                SV *bsv = (ty == JT_I64) ? newSViv(0) : newSVnv(0.0);
                                SvPADTMP_on(bsv);
                                reg->pinned_svs[pi++]            = bsv;
                                reg->anon_sites[as_i].box_svs[p] = bsv;
                            }
                        }
                    }
                }
                for (iu = 0; iu < fn.num_insns; iu++) {
                    if (fn.insns[iu].op == JIR_BLESS && fn.insns[iu].imm_ptr) {
                        SV *ssv = (SV *)fn.insns[iu].imm_ptr;
                        SvREFCNT_inc_simple_void_NN(ssv);
                        reg->pinned_svs[pi++] = ssv;
                    }
                    else if (fn.insns[iu].op == JIR_RX_CAPTURE && fn.insns[iu].imm_u8 == 1) {
                        SV *sc = newSVpvn("", 0);
                        SvPADTMP_on(sc);
                        reg->pinned_svs[pi++] = sc;
                        fn.insns[iu].imm_i64  = (I64)(intptr_t)sc;
                    }
                }
            }
            reg->num_pinned_svs = pi;
        }
    }

     

    memset(var_svs, 0, sizeof(var_svs));
    memset(var_entry_vals, 0, sizeof(var_entry_vals));
    memset(val_map, 0, sizeof(val_map));
    memset(bb_info, 0, sizeof(bb_info));
    memset(ro_truthy_vals, 0, sizeof(ro_truthy_vals));
    memset(ro_byte_ok, 0, sizeof(ro_byte_ok));
    memset(ro_byte_vals, 0, sizeof(ro_byte_vals));
    memset(ro_qr_ok, 0, sizeof(ro_qr_ok));
    memset(ro_qr_var, 0xFF, sizeof(ro_qr_var));
    memset(need_ro_truthy, 0, sizeof(need_ro_truthy));
    memset(need_ro_byte, 0, sizeof(need_ro_byte));
    memset(need_ro_qr, 0, sizeof(need_ro_qr));

    /* Pre-scan for M15a-3 single-byte PV tracking and RO entry_var SV caching */
    {
        I32 si_k;
        bool ro_disallowed = (fn.kind == JIT_LOOP_PATTERN_B
                              || fn.kind == JIT_LOOP_PATTERN_LIST) ? TRUE : FALSE;
        for (si_k = 0; si_k < (I32)fn.num_insns; si_k++) {
            const JitIns *ik = &fn.insns[si_k];
            U8 eff = jit_ir_op_effects(ik->op);
            if (ik->op == JIR_SV_SUBSTR
                && ik->op3 != JIT_VAL_NONE
                && fn.insns[ik->op3].op == JIR_CONST_I64
                && fn.insns[ik->op3].imm_i64 == 1) {
                has_len1_substr = TRUE;
                if (seed_kb_ins < 0) {
                    seed_kb_ins = si_k;
                }
                else if (fn.insns[seed_kb_ins].imm_ptr != ik->imm_ptr
                         || fn.insns[seed_kb_ins].imm_u32 != ik->imm_u32) {
                    seed_kb_multi = TRUE;
                }
            }
            if (ro_disallowed) {
                continue;
            }
            if (eff & JIT_EFF_MAY_MUTATE_CONT) {
                ro_disallowed = TRUE;
                continue;
            }
            if ((eff & JIT_EFF_MAY_MUTATE_SV) && !(eff & JIT_EFF_MAY_REENTER)) {
                I32 tgt = JIT_VAL_NONE;
                bool tgt_safe = FALSE;
                if (ik->op == JIR_SV_UC || ik->op == JIR_SV_LC || ik->op == JIR_SV_REF_STR) {
                    tgt_safe = TRUE; /* writes private PADTMP */
                }
                else if (ik->op == JIR_SV_SUBSTR) {
                    if (ik->imm_u8 != 2) {
                        tgt_safe = TRUE; /* writes private PADTMP */
                    }
                    else {
                        /* Fused substr->store targets padix (imm_u32) or ext_sv (imm_ptr). */
                        U16 vi_s;
                        for (vi_s = 0; vi_s < fn.num_vars; vi_s++) {
                            const JitVarInfo *vs = &fn.vars[vi_s];
                            bool match = ik->imm_ptr
                                ? ((vs->flags & JIT_VAR_EXTERNAL_SV) && vs->ext_sv == (SV *)ik->imm_ptr)
                                : (!(vs->flags & JIT_VAR_EXTERNAL_SV) && (U32)vs->padix == ik->imm_u32);
                            if (match && (vs->flags & JIT_VAR_WRITTEN)
                                && !(vs->flags & JIT_VAR_LOOP_ITER)) {
                                tgt_safe = TRUE;
                                break;
                            }
                        }
                    }
                }
                else if (ik->op == JIR_SV_MULTICONCAT) {
                    if (ik->op1 < 0) tgt_safe = TRUE;
                    else tgt = ik->op1;
                }
                else if (ik->op == JIR_SV_TRANS) {
                    if (ik->imm_u32 < reg->num_trans_specs
                        && (reg->trans_specs[ik->imm_u32].flags & JIT_TRANS_IS_R)) {
                        tgt_safe = TRUE;
                    }
                    else {
                        tgt = ik->op1;
                    }
                }
                else if (ik->op == JIR_SV_SUBST) {
                    if (ik->imm_u32 < reg->num_subst_specs
                        && (reg->subst_specs[ik->imm_u32].flags & JIT_SUBST_NONDESTRUCT)) {
                        tgt_safe = TRUE;
                    }
                    else {
                        tgt = ik->op1;
                    }
                }
                else if (ik->op == JIR_SV_MATCH_GENERAL || ik->op == JIR_SV_MATCH_TOK
                         || ik->op == JIR_SV_POS_SET) {
                    tgt_safe = TRUE;
                }
                else {
                    tgt = ik->op1;
                }
                if (!tgt_safe && tgt >= 0 && (U32)tgt < fn.num_insns) {
                    const JitIns *ti = &fn.insns[tgt];
                    if (ti->op == JIR_ENTRY_VAR
                        && (U16)ti->imm_i64 < fn.num_vars
                        && (fn.vars[ti->imm_i64].flags & JIT_VAR_WRITTEN)
                        && !(fn.vars[ti->imm_i64].flags & JIT_VAR_LOOP_ITER)) {
                        tgt_safe = TRUE;
                    }
                    else if (ti->op == JIR_PHI && ti->phi_count > 0) {
                        U16 pi;
                        tgt_safe = TRUE;
                        for (pi = 0; pi < ti->phi_count; pi++) {
                            I32 pv = fn.phi_args[ti->phi_start + pi].val_id;
                            if (pv == tgt) continue;
                            if (pv < 0 || (U32)pv >= fn.num_insns
                                || fn.insns[pv].op != JIR_ENTRY_VAR
                                || (U16)fn.insns[pv].imm_i64 >= fn.num_vars
                                || !(fn.vars[fn.insns[pv].imm_i64].flags & JIT_VAR_WRITTEN)
                                || (fn.vars[fn.insns[pv].imm_i64].flags & JIT_VAR_LOOP_ITER)) {
                                tgt_safe = FALSE;
                                break;
                            }
                        }
                    }
                }
                if (!tgt_safe) {
                    ro_disallowed = TRUE;
                    continue;
                }
            }
            if (ik->op == JIR_SV_TRUTHY && ik->op1 >= 0
                && fn.insns[ik->op1].op == JIR_ENTRY_VAR) {
                U16 rv = (U16)fn.insns[ik->op1].imm_i64;
                if (rv < fn.num_vars && fn.vars[rv].loop_type == JT_SV
                    && !(fn.vars[rv].flags & JIT_VAR_WRITTEN)) {
                    need_ro_truthy[rv] = 1;
                    need_ro_cache = TRUE;
                }
            }
            else if (ik->op == JIR_CMP_STR
                     && (ik->cmp_op == JCMP_EQ || ik->cmp_op == JCMP_NE)) {
                if (ik->op2 >= 0 && fn.insns[ik->op2].op == JIR_ENTRY_VAR) {
                    U16 rv = (U16)fn.insns[ik->op2].imm_i64;
                    if (rv < fn.num_vars && fn.vars[rv].loop_type == JT_SV
                        && !(fn.vars[rv].flags & JIT_VAR_WRITTEN)) {
                        need_ro_byte[rv] = 1;
                        need_ro_cache = TRUE;
                    }
                }
                if (ik->op1 >= 0 && fn.insns[ik->op1].op == JIR_ENTRY_VAR) {
                    U16 rv = (U16)fn.insns[ik->op1].imm_i64;
                    if (rv < fn.num_vars && fn.vars[rv].loop_type == JT_SV
                        && !(fn.vars[rv].flags & JIT_VAR_WRITTEN)) {
                        need_ro_byte[rv] = 1;
                        need_ro_cache = TRUE;
                    }
                }
            }
            else if (ik->op == JIR_SV_MATCH_CCLASS
                     && ik->imm_u32 < reg->num_cclass_specs
                     && (reg->cclass_specs[ik->imm_u32].flags & JIT_CCLASS_IS_DYN_QR)
                     && ik->op2 >= 0 && fn.insns[ik->op2].op == JIR_ENTRY_VAR) {
                U16 rv = (U16)fn.insns[ik->op2].imm_i64;
                if (rv < fn.num_vars && fn.vars[rv].loop_type == JT_SV
                    && !(fn.vars[rv].flags & JIT_VAR_WRITTEN)) {
                    need_ro_qr[ik->imm_u32] = 1;
                    need_ro_cache = TRUE;
                }
            }
        }
        if (ro_disallowed) {
            need_ro_cache = FALSE;
            memset(need_ro_truthy, 0, sizeof(need_ro_truthy));
            memset(need_ro_byte, 0, sizeof(need_ro_byte));
            memset(need_ro_qr, 0, sizeof(need_ro_qr));
        }
    }

    ir_init(ctx, JIT_IR_FLAGS, 256, 1024);
    ctx->mflags   = jit_codegen_cpu_mflags();
    ctx->ret_type = IR_ADDR;

    ir_START();
#ifdef MULTIPLICITY
    thx_ref = ir_PARAM(IR_ADDR, "thx", 1);
#endif
    if (max_live > 0) {
        live_buf = ir_ALLOCA(ir_CONST_I32((int32_t)(max_live * sizeof(JitValue))));
    }
    if (fn.has_regex_match) {
        saved_curpm_ref = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curpm));
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)((max_live - 9) * sizeof(JitValue))),
                 saved_curpm_ref);
    }
    scratch_iv_slot = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(IV)));
    scratch_sv_slot = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(SV *)));
    if (fn.num_mc_sites > 0) {
        mc_val_buf = ir_ALLOCA(ir_CONST_I32((int32_t)(JIT_MC_MAX_ARGS * sizeof(JitValue))));
    }
    if (fn.num_perl_call_sites > 0) {
        pc_val_buf    = ir_ALLOCA(ir_CONST_I32((int32_t)(JIT_PERL_CALL_MAX_ARGS * sizeof(JitValue))));
        sret_slot     = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(JitSlotScratch)));
        mut_iter_slot = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(SV *)));
    }
    if (fn.num_anon_sites > 0) {
        anon_val_buf = ir_ALLOCA(ir_CONST_I32((int32_t)(JIT_ANON_MAX_ITEMS * sizeof(JitValue))));
    }
    if (has_len1_substr) {
        kb_sv_slot   = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(SV *)));
        kb_byte_slot = ir_ALLOCA(ir_CONST_I32(1));
    }
    if (need_ro_cache && (fn.num_perl_call_sites > 0 || fn.num_sub_call_sites > 0)) {
        ro_clean_slot = ir_ALLOCA(ir_CONST_I32(1));
    }

    /* 1. Fast prologue checks (no deopt_count write on failure) */
    perldb  = ir_LOAD_U32(JIT_PL_ADDR(thx_ref, perldb));
    dis_thr = ir_LOAD_U32(ir_CONST_ADDR(jit_runtime_disabled_threads_addr()));
    cond_raw = ir_OR_U32(perldb, dis_thr);
#ifndef NO_TAINT_SUPPORT
    {
        ir_ref taint = ir_ZEXT_U32(ir_LOAD_U8(JIT_PL_ADDR(thx_ref, tainting)));
        cond_raw = ir_OR_U32(cond_raw, taint);
    }
#endif
    if_raw = ir_IF(ir_NE(cond_raw, ir_CONST_U32(0)));
    ir_IF_TRUE_cold(if_raw);
#ifdef MULTIPLICITY
    bail_raw_op = ir_CALL_1(IR_ADDR, ir_CONST_ADDR(entry->orig_ppaddr), thx_ref);
#else
    bail_raw_op = ir_CALL(IR_ADDR, ir_CONST_ADDR(entry->orig_ppaddr));
#endif
    ir_RETURN(bail_raw_op);

    ir_IF_FALSE(if_raw);
#ifdef PERL_RC_STACK
    curstack = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curstack));
    cs_flags = ir_LOAD_U32(ir_ADD_OFFSET(curstack, (intptr_t)JIT_OFF_SV_FLAGS));
    if_rc_flags = ir_IF(ir_EQ(ir_AND_U32(cs_flags, ir_CONST_U32(SVpav_REAL)), ir_CONST_U32(0)));
    ir_IF_TRUE_cold(if_rc_flags);
    ir_END_list(bail_list);
    ir_IF_FALSE(if_rc_flags);

    cs_info    = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curstackinfo));
    nonrc_base = ir_LOAD_I32(ir_ADD_OFFSET(cs_info, (intptr_t)JIT_OFF_SI_NONRC_BASE));
    if_rc_base = ir_IF(ir_NE(nonrc_base, ir_CONST_I32(0)));
    ir_IF_TRUE_cold(if_rc_base);
    ir_END_list(bail_list);
    ir_IF_FALSE(if_rc_base);
#endif

    /* 2. Pattern A bound peek + guards */
    if (fn.kind == JIT_LOOP_PATTERN_A) {
        ir_ref f_lo, f_hi, if_lo, if_hi, if_lo_min, if_hi_min, if_hi_max;
        intptr_t expect_bytes = (fn.iter_is_defgv ? 3 : 2) * (intptr_t)sizeof(SV *);
        sp         = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_sp));
        sbase      = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_base));
        mptr       = ir_LOAD_A(JIT_PL_ADDR(thx_ref, markstack_ptr));
        mark_bytes = jit_emit_mark_offset_bytes(ctx, mptr);
        mark_ptr   = ir_ADD_A(sbase, mark_bytes);
        sp_diff    = ir_SUB_A(sp, mark_ptr);
        if_argc    = ir_IF(ir_NE(sp_diff, ir_CONST_ADDR(expect_bytes)));
        ir_IF_TRUE_cold(if_argc);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_argc);

        if (fn.iter_is_defgv) {
            sv_lo = ir_LOAD_A(ir_ADD_OFFSET(sp, -2 * (intptr_t)sizeof(SV *)));
            sv_hi = ir_LOAD_A(ir_ADD_OFFSET(sp, -(intptr_t)sizeof(SV *)));
        }
        else {
            sv_lo = ir_LOAD_A(ir_ADD_OFFSET(sp, -(intptr_t)sizeof(SV *)));
            sv_hi = ir_LOAD_A(sp);
        }

        f_lo  = ir_LOAD_U32(ir_ADD_OFFSET(sv_lo, (intptr_t)JIT_OFF_SV_FLAGS));
        if_lo = ir_IF(ir_NE(ir_AND_U32(f_lo, ir_CONST_U32(JIT_SV_READ_BOUND_IV_MASK)),
                            ir_CONST_U32(JIT_SV_READ_BOUND_IV_EXPECT)));
        ir_IF_TRUE_cold(if_lo);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_lo);

        f_hi  = ir_LOAD_U32(ir_ADD_OFFSET(sv_hi, (intptr_t)JIT_OFF_SV_FLAGS));
        if_hi = ir_IF(ir_NE(ir_AND_U32(f_hi, ir_CONST_U32(JIT_SV_READ_BOUND_IV_MASK)),
                            ir_CONST_U32(JIT_SV_READ_BOUND_IV_EXPECT)));
        ir_IF_TRUE_cold(if_hi);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_hi);

        lo_ref = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv_lo, (intptr_t)JIT_OFF_SV_ANY)),
                                           (intptr_t)JIT_OFF_XPVIV_IV));
        hi_ref = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv_hi, (intptr_t)JIT_OFF_SV_ANY)),
                                           (intptr_t)JIT_OFF_XPVIV_IV));

        if_lo_min = ir_IF(ir_LE(lo_ref, ir_CONST_I64(IV_MIN + 1024)));
        ir_IF_TRUE_cold(if_lo_min);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_lo_min);

        if_hi_min = ir_IF(ir_LE(hi_ref, ir_CONST_I64(IV_MIN + 1024)));
        ir_IF_TRUE_cold(if_hi_min);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_hi_min);

        if_hi_max = ir_IF(ir_EQ(hi_ref, ir_CONST_I64(IV_MAX)));
        ir_IF_TRUE_cold(if_hi_max);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_hi_max);
    }
    else if (fn.kind == JIT_LOOP_PATTERN_B) {
        ir_ref f_av, if_av;
        intptr_t expect_bytes = (fn.iter_is_defgv ? 2 : 1) * (intptr_t)sizeof(SV *);
        sp         = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_sp));
        sbase      = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_base));
        mptr       = ir_LOAD_A(JIT_PL_ADDR(thx_ref, markstack_ptr));
        mark_bytes = jit_emit_mark_offset_bytes(ctx, mptr);
        mark_ptr   = ir_ADD_A(sbase, mark_bytes);
        sp_diff    = ir_SUB_A(sp, mark_ptr);
        if_argc    = ir_IF(ir_NE(sp_diff, ir_CONST_ADDR(expect_bytes)));
        ir_IF_TRUE_cold(if_argc);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_argc);

        iter_av = fn.iter_is_defgv
                  ? ir_LOAD_A(ir_ADD_OFFSET(sp, -(intptr_t)sizeof(SV *)))
                  : ir_LOAD_A(sp);
        f_av    = ir_LOAD_U32(ir_ADD_OFFSET(iter_av, (intptr_t)JIT_OFF_SV_FLAGS));
        if_av   = ir_IF(ir_NE(ir_AND_U32(f_av, ir_CONST_U32(JIT_AV_PLAIN_MASK)),
                              ir_CONST_U32(JIT_AV_PLAIN_EXPECT)));
        ir_IF_TRUE_cold(if_av);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_av);

#ifdef PERL_RC_STACK
        {
            ir_ref rc_av = ir_LOAD_U32(ir_ADD_OFFSET(iter_av, (intptr_t)JIT_OFF_SV_REFCNT));
            ir_ref if_rc_av = ir_IF(ir_ULT(rc_av, ir_CONST_U32(2)));
            ir_IF_TRUE_cold(if_rc_av);
            ir_END_list(bail_list);
            ir_IF_FALSE(if_rc_av);
        }
#endif
    }

    else if (fn.kind == JIT_LOOP_PATTERN_LIST) {
        ir_ref item_cnt, min_cnt, if_bad_cnt;
        sp         = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_sp));
        sbase      = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_base));
        mptr       = ir_LOAD_A(JIT_PL_ADDR(thx_ref, markstack_ptr));
        mark_bytes = jit_emit_mark_offset_bytes(ctx, mptr);
        mark_ptr   = ir_ADD_A(sbase, mark_bytes);
        sp_diff    = ir_SUB_A(sp, mark_ptr);
        item_cnt   = ir_SAR_I64(ir_BITCAST_I64(sp_diff), ir_CONST_I64(3));
        min_cnt    = ir_CONST_I64(fn.iter_is_defgv ? 1 : 0);
        if_bad_cnt = ir_IF(ir_LT(item_cnt, min_cnt));
        ir_IF_TRUE_cold(if_bad_cnt);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_bad_cnt);
        list_cnt_ref  = fn.iter_is_defgv
                        ? ir_SUB_I64(item_cnt, ir_CONST_I64(1)) : item_cnt;
        list_base_ref = ir_ADD_OFFSET(mark_ptr, (intptr_t)sizeof(SV *));
    }

    /* 3. Pad variable, class field, and invariant container guards */
    curpad = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curpad));
#ifdef ObjectFIELDS
    if (fn.methstart_op != NULL) {
        ir_ref self_sv, sf, if_srok, obj, of, if_obj, obj_any, maxf, if_maxf;
        self_sv = ir_LOAD_A(ir_ADD_OFFSET(curpad, (intptr_t)(fn.self_padix * sizeof(SV *))));
        sf = ir_LOAD_U32(ir_ADD_OFFSET(self_sv, (intptr_t)JIT_OFF_SV_FLAGS));
        if_srok = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                              ir_CONST_U32(SVf_ROK)));
        ir_IF_TRUE_cold(if_srok);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_srok);

        obj = ir_LOAD_A(ir_ADD_OFFSET(self_sv, (intptr_t)JIT_OFF_SV_RV));
        of  = ir_LOAD_U32(ir_ADD_OFFSET(obj, (intptr_t)JIT_OFF_SV_FLAGS));
        if_obj = ir_IF(ir_NE(ir_AND_U32(of, ir_CONST_U32(SVTYPEMASK | SVs_OBJECT)),
                             ir_CONST_U32(SVt_PVOBJ | SVs_OBJECT)));
        ir_IF_TRUE_cold(if_obj);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_obj);

        obj_any = ir_LOAD_A(ir_ADD_OFFSET(obj, (intptr_t)JIT_OFF_SV_ANY));
        maxf    = ir_LOAD_I64(ir_ADD_OFFSET(obj_any, (intptr_t)JIT_OFF_XPVOBJ_MAXFIELD));
        if_maxf = ir_IF(ir_UGT(ir_CONST_I64((I64)fn.max_obj_fieldix), maxf));
        ir_IF_TRUE_cold(if_maxf);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_maxf);

        obj_fields_ref = ir_LOAD_A(ir_ADD_OFFSET(obj_any, (intptr_t)JIT_OFF_XPVOBJ_FIELDS));
        self_obj_ref   = obj;
    }
    for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
        if ((fn.vars[v_idx].flags & (JIT_VAR_OBJECT_FIELD | JIT_VAR_WRITTEN))
            == (JIT_VAR_OBJECT_FIELD | JIT_VAR_WRITTEN)) {
            has_written_obj_field = TRUE;
            break;
        }
    }
#endif
    fn_use_rc_guard = (fn.kind == JIT_LOOP_PATTERN_B || fn.kind == JIT_LOOP_PATTERN_LIST);
    {
        U32 iu;
        bool has_shared_unboxed = FALSE;
        for (iu = 0; iu < fn.num_insns; iu++) {
            JitIrOp op = fn.insns[iu].op;
            if (((op == JIR_AV_POP || op == JIR_AV_SHIFT
                  || op == JIR_HV_DELETE_CONST || op == JIR_HV_DELETE_DYN)
                 && fn.insns[iu].imm_u8 != 0)) {
                fn_has_mortals = TRUE;
            }
            if ((op >= JIR_SV_STORE_IV && op <= JIR_HV_STORE_DYN_NV)
                || op == JIR_SV_STORE_SV || op == JIR_SV_APPEND_SV
                || op == JIR_SV_MULTICONCAT || op == JIR_SV_SET_UNDEF
                || (op == JIR_SV_SUBSTR && fn.insns[iu].imm_u8 == 2)
                || op == JIR_AV_STORE_SV
                || op == JIR_HV_STORE_CONST_SV || op == JIR_HV_STORE_DYN_SV
                || op == JIR_HV_DELETE_CONST || op == JIR_HV_DELETE_DYN) {
                fn_has_mem_store = TRUE;
            }
            if (op == JIR_SV_TRANS) {
                U8 tf = fn.trans_specs[fn.insns[iu].imm_u32].flags;
                if (!(tf & JIT_TRANS_IS_R)
                    && (!(tf & JIT_TRANS_IDENTICAL) || !(tf & JIT_TRANS_SIMPLE_LUT))) {
                    fn_has_mem_store = TRUE;
                    fn_use_rc_guard  = TRUE;
                }
            }
            if (op == JIR_SV_SUBST) {
                if (!(fn.subst_specs[fn.insns[iu].imm_u32].flags & JIT_SUBST_NONDESTRUCT)) {
                    fn_has_mem_store = TRUE;
                    fn_use_rc_guard  = TRUE;
                }
            }
            if (op == JIR_CALL_SUB_JIT) {
                const JitRegion *cr = fn.sub_call_sites[fn.insns[iu].imm_u32].callee_reg;
                fn_use_rc_guard = TRUE;
                if (cr && (cr->sub_flags & JIT_SUB_HAS_MEM_WRITE)) {
                    fn_has_mem_store = TRUE;
                    fn_has_mortals   = TRUE;
                }
            }
            if (op == JIR_CALL_PERL) {
                fn_has_mem_store = TRUE;
                fn_has_mortals   = TRUE;
            }
            if (op == JIR_ANONHASH || op == JIR_ANONLIST
                || op == JIR_SV_BLESSED
                || (op == JIR_SV_REFTYPE && fn.insns[iu].imm_u32 == 0)
                || (op == JIR_SV_POS_GET && fn.insns[iu].imm_u32 == 0)
                || (op == JIR_RX_CAPTURE && fn.insns[iu].imm_u8 == 0)
                || ((op == JIR_SV_JOIN || op == JIR_SV_SPRINTF)
                    && fn.anon_sites[fn.insns[iu].imm_u32].targ_padix == 0)) {
                fn_has_mortals = TRUE;
            }
            if ((((op == JIR_SV_STORE_IV || op == JIR_SV_STORE_NV) && fn.insns[iu].imm_u8 == 0)
                 || (op > JIR_SV_STORE_NV && op <= JIR_HV_STORE_DYN_NV))
                || (op == JIR_SV_MULTICONCAT && !fn.mc_sites[fn.insns[iu].imm_u32].is_padtmp)
                || op == JIR_AV_STORE_SV
                || op == JIR_HV_DELETE_CONST || op == JIR_HV_DELETE_DYN
                || op == JIR_AV_POP || op == JIR_AV_SHIFT) {
                fn_use_rc_guard = TRUE;
            }
        }
        {
            U16 si;
            for (si = 0; si < fn.num_snaps; si++) {
                if (fn.snaps[si].deopt_reason == JIT_DEOPT_COLD_BRANCH) {
                    fn_has_cold_exits = TRUE;
                    break;
                }
            }
        }
        if (!fn_use_rc_guard) {
            for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
                const JitVarInfo *vi = &fn.vars[v_idx];
                SV *sv;
                if ((vi->flags & (JIT_VAR_LOOP_ITER | JIT_VAR_LOOP_LOCAL | JIT_VAR_OBJECT_FIELD | JIT_VAR_INVARIANT_SV))
                    || vi->loop_type == JT_SV) {
                    continue;
                }
                if (!(vi->flags & JIT_VAR_WRITTEN) && !fn_has_mem_store) {
                    continue;
                }
                sv = (vi->flags & JIT_VAR_EXTERNAL_SV) ? vi->ext_sv : PL_curpad[vi->padix];
                if (sv && SvREFCNT(sv) > 1) {
                    has_shared_unboxed = TRUE;
                    break;
                }
            }
            if (!has_shared_unboxed) {
                fn_use_rc_guard = TRUE;
            }
        }
    }
    /* 2b. If loop has native early OP_RETURN, verify enclosing CXt_SUB (no eval/outer loop) */
    if (fn.num_ret_sites > 0) {
        ir_ref sf_ptr = ir_LOAD_A(ir_CONST_ADDR(jit_runtime_stateful_frame_addr()));
        ir_ref if_nosf = ir_IF(ir_EQ(sf_ptr, ir_CONST_ADDR(NULL)));
        ir_ref end_fast, end_slow;
        ir_IF_TRUE(if_nosf);
        {
            ir_ref ok_ret, if_noret;
#ifdef MULTIPLICITY
            ok_ret = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_loop_can_return_sub), thx_ref);
#else
            ok_ret = ir_CALL(IR_BOOL, ir_CONST_ADDR(jit_loop_can_return_sub));
#endif
            if_noret = ir_IF(ir_EQ(ok_ret, ir_CONST_BOOL(0)));
            ir_IF_TRUE_cold(if_noret);
            ir_END_list(bail_list);
            ir_IF_FALSE(if_noret);
            end_slow = ir_END();
        }
        ir_IF_FALSE(if_nosf);
        end_fast = ir_END();
        ir_MERGE_2(end_fast, end_slow);
    }

    /* 2c. Preheader direct-sub and method-generation invalidation guards MUST run
     * BEFORE loading/dereferencing any JIT_VAR_EXTERNAL_SV captured from a callee (P0-3). */
    if (fn.num_call_guards > 0) {
        U16 cg_i;
        for (cg_i = 0; cg_i < fn.num_call_guards; cg_i++) {
            JitCallGuard *cg = &reg->call_guards[cg_i];
            if (cg->kind == JIT_CGUARD_DIRECT) {
                ir_ref cv_ref = ir_CONST_ADDR(cg->cv);
                if (cg->gv) {
                    ir_ref gv_ref = ir_CONST_ADDR(cg->gv);
                    ir_ref gv_f   = ir_LOAD_U32(ir_ADD_OFFSET(gv_ref, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref if_ngv = ir_IF(ir_NE(
                        ir_AND_U32(gv_f, ir_CONST_U32(SVTYPEMASK | SVp_POK | SVpgv_GP)),
                        ir_CONST_U32(SVt_PVGV | SVpgv_GP)));
                    ir_ref gp, if_ngp, gp_cvgen, if_cgen, gp_cv, if_ncv;
                    ir_IF_TRUE_cold(if_ngv);
                    ir_END_list(bail_list);
                    ir_IF_FALSE(if_ngv);
                    gp     = ir_LOAD_A(ir_ADD_OFFSET(gv_ref, (intptr_t)JIT_OFF_GV_GP));
                    if_ngp = ir_IF(ir_EQ(gp, ir_CONST_ADDR(NULL)));
                    ir_IF_TRUE_cold(if_ngp);
                    ir_END_list(bail_list);
                    ir_IF_FALSE(if_ngp);
                    gp_cvgen = ir_LOAD_U32(ir_ADD_OFFSET(gp, (intptr_t)JIT_OFF_GP_CVGEN));
                    if_cgen  = ir_IF(ir_NE(gp_cvgen, ir_CONST_U32(0)));
                    ir_IF_TRUE_cold(if_cgen);
                    ir_END_list(bail_list);
                    ir_IF_FALSE(if_cgen);
                    gp_cv  = ir_LOAD_A(ir_ADD_OFFSET(gp, (intptr_t)JIT_OFF_GP_CV));
                    if_ncv = ir_IF(ir_NE(gp_cv, cv_ref));
                    ir_IF_TRUE_cold(if_ncv);
                    ir_END_list(bail_list);
                    ir_IF_FALSE(if_ncv);
                }
                {
                    ir_ref cv_any = ir_LOAD_A(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_ANY));
                    ir_ref croot  = ir_LOAD_A(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_ROOT));
                    ir_ref if_nrt = ir_IF(ir_NE(croot, ir_CONST_ADDR(cg->cv_root)));
                    ir_IF_TRUE_cold(if_nrt);
                    ir_END_list(bail_list);
                    ir_IF_FALSE(if_nrt);
                }
            }
            else {
                ir_ref ok_cg, if_cg;
#ifdef MULTIPLICITY
                ok_cg = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_check_method_gen),
                                  thx_ref, ir_CONST_ADDR(cg));
#else
                ok_cg = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_check_method_gen),
                                  ir_CONST_ADDR(cg));
#endif
                if_cg = ir_IF(ir_EQ(ok_cg, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_cg);
                ir_END_list(bail_list);
                ir_IF_FALSE(if_cg);
            }
        }
    }

    for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
        const JitVarInfo *vi = &fn.vars[v_idx];
        ir_ref sv, f_sv, if_f;
        if (vi->flags & JIT_VAR_LOOP_ITER) {
            continue;
        }
        if (vi->flags & JIT_VAR_LOOP_LOCAL) {
            ir_ref rc, if_bad_ll;
            sv   = ir_LOAD_A(ir_ADD_OFFSET(curpad, (intptr_t)(vi->padix * sizeof(SV *))));
            var_svs[v_idx] = sv;
            f_sv = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
            rc   = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_REFCNT));
            if_bad_ll = ir_IF(ir_OR_B(
                ir_NE(ir_AND_U32(f_sv, ir_CONST_U32(SVs_GMG | SVs_SMG | SVs_RMG | SVf_READONLY | SVf_PROTECT)),
                      ir_CONST_U32(0)),
                ir_NE(rc, ir_CONST_U32(1))));
            ir_IF_TRUE_cold(if_bad_ll);
            ir_END_list(bail_list);
            ir_IF_FALSE(if_bad_ll);
            continue;
        }
        sv = (vi->flags & JIT_VAR_EXTERNAL_SV)
             ? ir_CONST_ADDR(vi->ext_sv)
             : ir_LOAD_A(ir_ADD_OFFSET(curpad, (intptr_t)(vi->padix * sizeof(SV *))));
        var_svs[v_idx] = sv;
        /* Guard pad slot identity when an inlined callee shares this caller lexical (P0-6). */
        if (!(vi->flags & JIT_VAR_EXTERNAL_SV) && vi->ext_sv != NULL) {
            ir_ref if_ext = ir_IF(ir_NE(sv, ir_CONST_ADDR(vi->ext_sv)));
            ir_IF_TRUE_cold(if_ext);
            ir_END_list(bail_list);
            ir_IF_FALSE(if_ext);
        }
        f_sv = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));

#ifdef ObjectFIELDS
        if (vi->flags & JIT_VAR_OBJECT_FIELD) {
            ir_ref fld_sv = ir_LOAD_A(ir_ADD_OFFSET(obj_fields_ref,
                                                    (intptr_t)(vi->obj_field_ix * sizeof(SV *))));
            ir_ref if_fld = ir_IF(ir_NE(fld_sv, sv));
            ir_IF_TRUE_cold(if_fld);
            ir_END_list(bail_list);
            ir_IF_FALSE(if_fld);
        }
#endif

        if (vi->flags & JIT_VAR_INVARIANT_SV) {
            if (vi->entry_type == JT_AV) {
                if_f = ir_IF(ir_NE(ir_AND_U32(f_sv, ir_CONST_U32(JIT_AV_PLAIN_MASK)),
                                   ir_CONST_U32(JIT_AV_PLAIN_EXPECT)));
                ir_IF_TRUE_cold(if_f);
                ir_END_list(bail_list);
                ir_IF_FALSE(if_f);
            }
            else if (vi->entry_type == JT_HV) {
                if_f = ir_IF(ir_NE(ir_AND_U32(f_sv, ir_CONST_U32(JIT_HV_PLAIN_MASK)),
                                   ir_CONST_U32(JIT_HV_PLAIN_EXPECT)));
                ir_IF_TRUE_cold(if_f);
                ir_END_list(bail_list);
                ir_IF_FALSE(if_f);
            }
            var_entry_vals[v_idx] = sv;
        }
        else if (vi->flags & JIT_VAR_WRITTEN) {
            U32 base_rc = (vi->flags & JIT_VAR_OBJECT_FIELD) ? 2U : 1U;
            if (vi->loop_type == JT_SV) {
                ir_ref bad_flags = ir_NE(ir_AND_U32(f_sv, ir_CONST_U32(
                    SVf_READONLY | SVf_PROTECT | SVs_GMG | SVs_SMG | SVs_RMG)),
                    ir_CONST_U32(0));
                ir_ref bad_type  = ir_UGT(ir_AND_U32(f_sv, ir_CONST_U32(SVTYPEMASK)),
                                          ir_CONST_U32(SVt_PVMG));
                if_f = ir_IF(ir_OR_B(bad_flags, bad_type));
                ir_IF_TRUE_cold(if_f);
                ir_END_list(bail_list);
                ir_IF_FALSE(if_f);
            }
            else {
                U32 expect_flags = (vi->entry_type == JT_F64)
                                   ? JIT_SV_WRITE_NV_FLAGS : JIT_SV_WRITE_IV_FLAGS;
                ir_ref f_hi_ok, sv_t, type_ok;
                f_hi_ok = ir_EQ(ir_AND_U32(f_sv, ir_CONST_U32(JIT_SV_WRITE_FLAGS_MASK)),
                                ir_CONST_U32(expect_flags));
                sv_t    = ir_AND_U32(f_sv, ir_CONST_U32(SVTYPEMASK));
                if (vi->entry_type == JT_F64) {
                    type_ok = ir_OR_B(ir_EQ(sv_t, ir_CONST_U32(SVt_NV)),
                                      ir_EQ(sv_t, ir_CONST_U32(SVt_PVNV)));
                }
                else {
                    type_ok = ir_OR_B(ir_EQ(sv_t, ir_CONST_U32(SVt_IV)),
                                      ir_OR_B(ir_EQ(sv_t, ir_CONST_U32(SVt_PVIV)),
                                              ir_EQ(sv_t, ir_CONST_U32(SVt_PVNV))));
                }
                if_f = ir_IF(ir_EQ(ir_AND_B(f_hi_ok, type_ok), ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_f);
                ir_END_list(bail_list);
                ir_IF_FALSE(if_f);

                if (fn_use_rc_guard || (vi->flags & JIT_VAR_OBJECT_FIELD)) {
                    ir_ref rc = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_REFCNT));
                    ir_ref exp_rc, if_rc;
#ifdef PERL_RC_STACK
                    if (fn.kind == JIT_LOOP_PATTERN_A) {
                        ir_ref eq_lo = ir_ZEXT_U32(ir_EQ(sv_lo, sv));
                        ir_ref eq_hi = ir_ZEXT_U32(ir_EQ(sv_hi, sv));
                        exp_rc = ir_ADD_U32(ir_CONST_U32(base_rc), ir_ADD_U32(eq_lo, eq_hi));
                    }
                    else {
                        exp_rc = ir_CONST_U32(base_rc);
                    }
#else
                    exp_rc = ir_CONST_U32(base_rc);
#endif
                    if_rc = ir_IF(ir_NE(rc, exp_rc));
                    ir_IF_TRUE_cold(if_rc);
                    ir_END_list(bail_list);
                    ir_IF_FALSE(if_rc);
                }
            }
#ifndef PERL_RC_STACK
            if (fn.kind == JIT_LOOP_PATTERN_LIST) {
                ir_ref ok_na, if_na;
#ifdef MULTIPLICITY
                ok_na = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_check_list_no_alias),
                                  thx_ref, list_base_ref, list_cnt_ref, sv);
#else
                ok_na = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_check_list_no_alias),
                                  list_base_ref, list_cnt_ref, sv);
#endif
                if_na = ir_IF(ir_EQ(ok_na, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_na);
                ir_END_list(bail_list);
                ir_IF_FALSE(if_na);
            }
#endif
        }
        else if (vi->entry_type == JT_SV) {
            if_f = ir_IF(ir_NE(ir_AND_U32(f_sv, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)));
            ir_IF_TRUE_cold(if_f);
            ir_END_list(bail_list);
            ir_IF_FALSE(if_f);
        }
        else {
            U32 mask = (vi->entry_type == JT_F64)
                       ? (JIT_SV_READ_NV_MASK | SVf_POK)
                       : (JIT_SV_READ_IV_MASK | SVf_NOK | SVf_POK);
            U32 expt = (vi->entry_type == JT_F64)
                       ? JIT_SV_READ_NV_EXPECT : JIT_SV_READ_IV_EXPECT;
            if_f = ir_IF(ir_NE(ir_AND_U32(f_sv, ir_CONST_U32(mask)), ir_CONST_U32(expt)));
            ir_IF_TRUE_cold(if_f);
            ir_END_list(bail_list);
            ir_IF_FALSE(if_f);
            if (fn_has_mem_store && (fn_use_rc_guard || (vi->flags & JIT_VAR_OBJECT_FIELD))) {
                U32 base_rc = (vi->flags & JIT_VAR_OBJECT_FIELD) ? 2U : 1U;
                ir_ref rc = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_REFCNT));
                ir_ref exp_rc, if_rc;
#ifdef PERL_RC_STACK
                if (fn.kind == JIT_LOOP_PATTERN_A) {
                    ir_ref eq_lo = ir_ZEXT_U32(ir_EQ(sv_lo, sv));
                    ir_ref eq_hi = ir_ZEXT_U32(ir_EQ(sv_hi, sv));
                    exp_rc = ir_ADD_U32(ir_CONST_U32(base_rc), ir_ADD_U32(eq_lo, eq_hi));
                }
                else {
                    exp_rc = ir_CONST_U32(base_rc);
                }
#else
                exp_rc = ir_CONST_U32(base_rc);
#endif
                if_rc = ir_IF(ir_NE(rc, exp_rc));
                ir_IF_TRUE_cold(if_rc);
                ir_END_list(bail_list);
                ir_IF_FALSE(if_rc);
            }
        }
    }

    /* 3a. Pairwise distinctness for unboxed written/read vars when skipping refcnt==1 */
    if (!fn_use_rc_guard) {
        U16 vi_a, vi_b;
        for (vi_a = 0; vi_a < fn.num_vars; vi_a++) {
            const JitVarInfo *va = &fn.vars[vi_a];
            if (var_svs[vi_a] == IR_UNUSED) continue;
            for (vi_b = (U16)(vi_a + 1); vi_b < fn.num_vars; vi_b++) {
                const JitVarInfo *vb = &fn.vars[vi_b];
                bool need_chk = FALSE;
                if (var_svs[vi_b] == IR_UNUSED) continue;
                if (((va->flags & JIT_VAR_WRITTEN) && va->loop_type != JT_SV)
                    || ((vb->flags & JIT_VAR_WRITTEN) && vb->loop_type != JT_SV)) {
                    need_chk = TRUE;
                }
                else if (fn_has_mem_store
                         && (((va->flags & JIT_VAR_WRITTEN) && vb->loop_type != JT_SV)
                             || ((vb->flags & JIT_VAR_WRITTEN) && va->loop_type != JT_SV))) {
                    need_chk = TRUE;
                }
                if (need_chk) {
                    ir_ref if_alias = ir_IF(ir_EQ(var_svs[vi_a], var_svs[vi_b]));
                    ir_IF_TRUE_cold(if_alias);
                    ir_END_list(bail_list);
                    ir_IF_FALSE(if_alias);
                }
            }
        }
    }

    /* 3b. Pre-compute dynamic HV key info before popping ENTERITER stack */
    if (fn.num_dyn_keys > 0) {
        U16 dk;
        dyn_key_buf = ir_ALLOCA(ir_CONST_I32((int32_t)(fn.num_dyn_keys * sizeof(JitDynKey))));
        for (dk = 0; dk < fn.num_dyn_keys; dk++) {
            ir_ref dk_ptr = ir_ADD_OFFSET(dyn_key_buf, (intptr_t)(dk * sizeof(JitDynKey)));
            ir_ref k_sv   = var_svs[fn.dyn_key_var[dk]];
            ir_ref ok_dk, if_dk;
            if (fn_has_mem_store) {
                ir_ref k_rc = ir_LOAD_U32(ir_ADD_OFFSET(k_sv, (intptr_t)JIT_OFF_SV_REFCNT));
                ir_ref if_krc = ir_IF(ir_NE(k_rc, ir_CONST_U32(1)));
                ir_IF_TRUE_cold(if_krc);
                ir_END_list(bail_list);
                ir_IF_FALSE(if_krc);
            }
#ifdef MULTIPLICITY
            ok_dk = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_preheader_key_info),
                              thx_ref, k_sv, dk_ptr);
#else
            ok_dk = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_preheader_key_info),
                              k_sv, dk_ptr);
#endif
            if_dk = ir_IF(ir_EQ(ok_dk, ir_CONST_BOOL(0)));
            ir_IF_TRUE_cold(if_dk);
            ir_END_list(bail_list);
            ir_IF_FALSE(if_dk);
        }
    }

    /* 4. Pop Pattern A/B stack args after all entry guards pass, then unbox entry vars */
    if (fn.kind == JIT_LOOP_PATTERN_A) {
        void *pop_fn = fn.iter_is_defgv
                       ? (void *)jit_enteriter_pop_2_clean_ivs_def
                       : (void *)jit_enteriter_pop_2_clean_ivs;
#ifdef MULTIPLICITY
        ir_CALL_1(IR_VOID, ir_CONST_ADDR(pop_fn), thx_ref);
#else
        ir_CALL(IR_VOID, ir_CONST_ADDR(pop_fn));
#endif
    }
    else if (fn.kind == JIT_LOOP_PATTERN_B) {
        void *pop_fn = fn.iter_is_defgv
                       ? (void *)jit_enteriter_pop_1_av_def
                       : (void *)jit_enteriter_pop_1_av;
#ifdef MULTIPLICITY
        ir_CALL_1(IR_VOID, ir_CONST_ADDR(pop_fn), thx_ref);
#else
        ir_CALL(IR_VOID, ir_CONST_ADDR(pop_fn));
#endif
        ary_base_ref = ir_LOAD_A(ir_ADD_OFFSET(iter_av, (intptr_t)JIT_OFF_AV_ARRAY));
        ary_fill_ref = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(iter_av, (intptr_t)JIT_OFF_SV_ANY)),
                                                 (intptr_t)JIT_OFF_XPVAV_FILL));
    }

    for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
        const JitVarInfo *vi = &fn.vars[v_idx];
        ir_ref any_p, val;
        if (vi->flags & JIT_VAR_LOOP_LOCAL) {
            if (vi->loop_type == JT_SV) {
                var_entry_vals[v_idx] = var_svs[v_idx];
            }
            continue;
        }
        if (vi->flags & (JIT_VAR_LOOP_ITER | JIT_VAR_INVARIANT_SV)) {
            continue;
        }
        if (vi->entry_type == JT_SV) {
            var_entry_vals[v_idx] = var_svs[v_idx];
            continue;
        }
        any_p = ir_LOAD_A(ir_ADD_OFFSET(var_svs[v_idx], (intptr_t)JIT_OFF_SV_ANY));
        if (vi->entry_type == JT_F64) {
            val = ir_LOAD_D(ir_ADD_OFFSET(any_p, (intptr_t)JIT_OFF_XPVNV_NV));
        }
        else {
            val = ir_LOAD_I64(ir_ADD_OFFSET(any_p, (intptr_t)JIT_OFF_XPVIV_IV));
            if (vi->loop_type == JT_F64) {
                val = ir_INT2D(val);
            }
        }
        var_entry_vals[v_idx] = val;
    }

    if (fn_has_mortals) {
        entry_tmps_ix_ref = ir_LOAD_I64(JIT_PL_ADDR(thx_ref, tmps_ix));
    }

    /* 4b. Seed M15a-3 single-byte PV cache and RO entry_var SV caches in preheader */
    if (has_len1_substr) {
        ir_STORE(kb_sv_slot, ir_CONST_ADDR(NULL));
        ir_STORE(kb_byte_slot, ir_CONST_U8(0));
        if (!seed_kb_multi && seed_kb_ins >= 0) {
            const JitIns *sk = &fn.insns[seed_kb_ins];
            ir_ref starg = sk->imm_ptr
                ? ir_CONST_ADDR(sk->imm_ptr)
                : ir_LOAD_A(ir_ADD_OFFSET(curpad, (intptr_t)(sk->imm_u32 * sizeof(SV *))));
            ir_ref stf = ir_LOAD_U32(ir_ADD_OFFSET(starg, (intptr_t)JIT_OFF_SV_FLAGS));
            ir_ref if_spv = ir_IF(ir_EQ(ir_AND_U32(stf, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                        ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
            ir_ref se0, se1, se2;
            ir_IF_TRUE(if_spv);
            {
                ir_ref sany = ir_LOAD_A(ir_ADD_OFFSET(starg, (intptr_t)JIT_OFF_SV_ANY));
                ir_ref scur = ir_LOAD_I64(ir_ADD_OFFSET(sany, (intptr_t)JIT_OFF_XPV_CUR));
                ir_ref if_s1 = ir_IF(ir_EQ(scur, ir_CONST_I64(1)));
                ir_IF_TRUE(if_s1);
                {
                    ir_ref spv = ir_LOAD_A(ir_ADD_OFFSET(starg, (intptr_t)JIT_OFF_SV_PVX));
                    ir_STORE(kb_sv_slot, starg);
                    ir_STORE(kb_byte_slot, ir_LOAD_U8(spv));
                    se0 = ir_END();
                }
                ir_IF_FALSE(if_s1);
                se1 = ir_END();
            }
            ir_IF_FALSE(if_spv);
            se2 = ir_END();
            {
                ir_ref sends[3];
                sends[0] = se0; sends[1] = se1; sends[2] = se2;
                ir_MERGE_N(3, sends);
            }
        }
    }
    if (need_ro_cache) {
        U16 rv, wv, ci_q;
        if (ro_clean_slot != IR_UNUSED) {
            ir_STORE(ro_clean_slot, ir_CONST_U8(1));
        }
        for (rv = 0; rv < fn.num_vars; rv++) {
            ir_ref sv_r, no_alias;
            bool has_alias_chk = FALSE;
            bool is_aliased = FALSE;
            if (!need_ro_truthy[rv] && !need_ro_byte[rv]) continue;
            sv_r = var_svs[rv];
            if (sv_r == IR_UNUSED) continue;
            no_alias = ir_CONST_BOOL(1);
            for (wv = 0; wv < fn.num_vars; wv++) {
                if (wv == rv || var_svs[wv] == IR_UNUSED) continue;
                if (fn.vars[wv].flags & JIT_VAR_WRITTEN) {
                    if (fn.vars[rv].ext_sv && fn.vars[wv].ext_sv) {
                        if (fn.vars[rv].ext_sv == fn.vars[wv].ext_sv) {
                            is_aliased = TRUE;
                            break;
                        }
                        continue;
                    }
                    no_alias = ir_AND_B(no_alias, ir_NE(sv_r, var_svs[wv]));
                    has_alias_chk = TRUE;
                }
            }
            if (is_aliased) continue;
            if (has_alias_chk && IR_IS_CONST_REF(no_alias)) {
                if (!ctx->ir_base[no_alias].val.b) continue;
                has_alias_chk = FALSE;
            }
            if (need_ro_truthy[rv]) {
                ir_ref if_na = has_alias_chk ? ir_IF(no_alias) : IR_UNUSED;
                ir_ref te[8], tv[8];
                int nt = 0;
                if (has_alias_chk) {
                    ir_IF_TRUE(if_na);
                }
                {
                    ir_ref f, if_iv, if_pok, if_null;
                    if (!fn.vars[rv].ext_sv) {
                        ir_ref if_f = ir_IF(ir_OR_B(ir_EQ(sv_r, JIT_PL_ADDR(thx_ref, sv_undef)),
                                                    ir_EQ(sv_r, JIT_PL_ADDR(thx_ref, sv_no))));
                        ir_ref if_y;
                        ir_IF_TRUE(if_f);
                        te[nt] = ir_END(); tv[nt] = ir_CONST_U8(1); nt++;
                        ir_IF_FALSE(if_f);
                        if_y = ir_IF(ir_EQ(sv_r, JIT_PL_ADDR(thx_ref, sv_yes)));
                        ir_IF_TRUE(if_y);
                        te[nt] = ir_END(); tv[nt] = ir_CONST_U8(2); nt++;
                        ir_IF_FALSE(if_y);
                    }
                    f = ir_LOAD_U32(ir_ADD_OFFSET(sv_r, (intptr_t)JIT_OFF_SV_FLAGS));
                    if_iv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK | SVf_POK | SVf_NOK)),
                                        ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
                    ir_IF_TRUE(if_iv);
                    {
                        ir_ref iv = ir_LOAD_I64(ir_ADD_OFFSET(
                            ir_LOAD_A(ir_ADD_OFFSET(sv_r, (intptr_t)JIT_OFF_SV_ANY)),
                            (intptr_t)JIT_OFF_XPVIV_IV));
                        tv[nt] = ir_COND(IR_U8, ir_NE(iv, ir_CONST_I64(0)),
                                         ir_CONST_U8(2), ir_CONST_U8(1));
                        te[nt] = ir_END();
                        nt++;
                    }
                    ir_IF_FALSE(if_iv);
                    if_pok = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVf_POK | SVs_GMG | SVf_ROK)),
                                         ir_CONST_U32(SVf_POK)));
                    ir_IF_TRUE(if_pok);
                    {
                        ir_ref cur = ir_LOAD_U64(ir_ADD_OFFSET(
                            ir_LOAD_A(ir_ADD_OFFSET(sv_r, (intptr_t)JIT_OFF_SV_ANY)),
                            (intptr_t)JIT_OFF_XPV_CUR));
                        ir_ref if_z = ir_IF(ir_EQ(cur, ir_CONST_U64(0)));
                        ir_ref if_1;
                        ir_IF_TRUE(if_z);
                        te[nt] = ir_END(); tv[nt] = ir_CONST_U8(1); nt++;
                        ir_IF_FALSE(if_z);
                        if_1 = ir_IF(ir_EQ(cur, ir_CONST_U64(1)));
                        ir_IF_TRUE(if_1);
                        {
                            ir_ref b0 = ir_LOAD_U8(ir_LOAD_A(ir_ADD_OFFSET(sv_r, (intptr_t)JIT_OFF_SV_PVX)));
                            tv[nt] = ir_COND(IR_U8, ir_NE(b0, ir_CONST_U8('0')),
                                             ir_CONST_U8(2), ir_CONST_U8(1));
                            te[nt] = ir_END();
                            nt++;
                        }
                        ir_IF_FALSE(if_1);
                        te[nt] = ir_END(); tv[nt] = ir_CONST_U8(2); nt++;
                    }
                    ir_IF_FALSE(if_pok);
                    if_null = ir_IF(ir_AND_B(
                        ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVf_OK | SVs_GMG)), ir_CONST_U32(0)),
                        ir_ULE(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK)), ir_CONST_U32(SVt_PVMG))));
                    ir_IF_TRUE(if_null);
                    te[nt] = ir_END(); tv[nt] = ir_CONST_U8(1); nt++;
                    ir_IF_FALSE(if_null);
                    te[nt] = ir_END(); tv[nt] = ir_CONST_U8(0); nt++;
                }
                {
                    ir_ref m_ends[9], m_vals[9];
                    int k, nm = nt;
                    for (k = 0; k < nt; k++) { m_ends[k] = te[k]; m_vals[k] = tv[k]; }
                    if (has_alias_chk) {
                        ir_IF_FALSE(if_na);
                        m_ends[nm] = ir_END(); m_vals[nm] = ir_CONST_U8(0);
                        nm++;
                    }
                    ir_MERGE_N(nm, m_ends);
                    ro_truthy_vals[rv] = ir_PHI_N(IR_U8, nm, m_vals);
                }
            }
            if (need_ro_byte[rv]) {
                ir_ref bf = ir_LOAD_U32(ir_ADD_OFFSET(sv_r, (intptr_t)JIT_OFF_SV_FLAGS));
                ir_ref is_pv = ir_EQ(ir_AND_U32(bf, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                     ir_CONST_U32(JIT_SV_READ_PV_EXPECT));
                ir_ref if_pv;
                ir_ref be[3], bok[3], bv[3];
                if (has_alias_chk) {
                    is_pv = ir_AND_B(no_alias, is_pv);
                }
                if_pv = ir_IF(is_pv);
                ir_IF_TRUE(if_pv);
                {
                    ir_ref cur = ir_LOAD_I64(ir_ADD_OFFSET(
                        ir_LOAD_A(ir_ADD_OFFSET(sv_r, (intptr_t)JIT_OFF_SV_ANY)),
                        (intptr_t)JIT_OFF_XPV_CUR));
                    ir_ref if_1 = ir_IF(ir_EQ(cur, ir_CONST_I64(1)));
                    ir_IF_TRUE(if_1);
                    {
                        ir_ref pv = ir_LOAD_A(ir_ADD_OFFSET(sv_r, (intptr_t)JIT_OFF_SV_PVX));
                        ir_ref b0 = ir_LOAD_U8(pv);
                        bok[0] = ir_CONST_BOOL(1);
                        bv[0]  = b0;
                        be[0]  = ir_END();
                    }
                    ir_IF_FALSE(if_1);
                    be[1] = ir_END(); bok[1] = ir_CONST_BOOL(0); bv[1] = ir_CONST_U8(0);
                }
                ir_IF_FALSE(if_pv);
                be[2] = ir_END(); bok[2] = ir_CONST_BOOL(0); bv[2] = ir_CONST_U8(0);
                ir_MERGE_N(3, be);
                ro_byte_ok[rv]   = ir_PHI_N(IR_BOOL, 3, bok);
                ro_byte_vals[rv] = ir_PHI_N(IR_U8, 3, bv);
            }
        }
        for (ci_q = 0; ci_q < reg->num_cclass_specs; ci_q++) {
            I32 si_q;
            U16 qv = 0;
            bool found_qv = FALSE;
            if (!need_ro_qr[ci_q]) continue;
            for (si_q = 0; si_q < (I32)fn.num_insns; si_q++) {
                const JitIns *iq = &fn.insns[si_q];
                if (iq->op == JIR_SV_MATCH_CCLASS && iq->imm_u32 == ci_q
                    && iq->op2 >= 0 && fn.insns[iq->op2].op == JIR_ENTRY_VAR) {
                    qv = (U16)fn.insns[iq->op2].imm_i64;
                    found_qv = TRUE;
                    break;
                }
            }
            if (found_qv && qv < fn.num_vars && var_svs[qv] != IR_UNUSED) {
                ir_ref sv_q = var_svs[qv];
                ir_ref no_alias = ir_CONST_BOOL(1);
                bool has_qa = FALSE;
                bool q_aliased = FALSE;
                ir_ref qf, qcond, if_rok, qe[2], qv_r[2];
                for (wv = 0; wv < fn.num_vars; wv++) {
                    if (wv == qv || var_svs[wv] == IR_UNUSED) continue;
                    if (fn.vars[wv].flags & JIT_VAR_WRITTEN) {
                        if (fn.vars[qv].ext_sv && fn.vars[wv].ext_sv) {
                            if (fn.vars[qv].ext_sv == fn.vars[wv].ext_sv) {
                                q_aliased = TRUE;
                                break;
                            }
                            continue;
                        }
                        no_alias = ir_AND_B(no_alias, ir_NE(sv_q, var_svs[wv]));
                        has_qa = TRUE;
                    }
                }
                if (q_aliased) continue;
                if (has_qa && IR_IS_CONST_REF(no_alias)) {
                    if (!ctx->ir_base[no_alias].val.b) continue;
                    has_qa = FALSE;
                }
                qf = ir_LOAD_U32(ir_ADD_OFFSET(sv_q, (intptr_t)JIT_OFF_SV_FLAGS));
                qcond = ir_EQ(ir_AND_U32(qf, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                              ir_CONST_U32(SVf_ROK));
                if (has_qa) {
                    qcond = ir_AND_B(no_alias, qcond);
                }
                if_rok = ir_IF(qcond);
                ir_IF_TRUE(if_rok);
                {
                    ir_ref rv_p = ir_LOAD_A(ir_ADD_OFFSET(sv_q, (intptr_t)JIT_OFF_SV_RV));
                    qv_r[0] = ir_EQ(rv_p, ir_CONST_ADDR(reg->cclass_specs[ci_q].expected_rx));
                    qe[0]   = ir_END();
                }
                ir_IF_FALSE(if_rok);
                qe[1]   = ir_END();
                qv_r[1] = ir_CONST_BOOL(0);
                ir_MERGE_2(qe[0], qe[1]);
                ro_qr_ok[ci_q]  = ir_PHI_2(IR_BOOL, qv_r[0], qv_r[1]);
                ro_qr_var[ci_q] = qv;
            }
        }
    }

    /* 5. Emit CFG blocks in RPO order */
    memset(vis, 0, sizeof(vis));
    jit_cg_dfs_rpo(&fn, fn.entry_bb, vis, rpo_rev, &rpo_cnt);
    for (rpo_i = (I32)rpo_cnt - 1; rpo_i >= 0; rpo_i--) {
        U16 b_idx = rpo_rev[rpo_i];
        const JitBlock *bb = &fn.blocks[b_idx];
        I32 cur;

        if (b_idx > 0) {
            if (bb->is_loop_header) {
                bb_info[b_idx].loop_begin = ir_LOOP_BEGIN(bb_info[fn.entry_bb].out_branch_end[1]
                    ? bb_info[fn.entry_bb].out_branch_end[1]
                    : bb_info[fn.entry_bb].out_end);
                /* Wait: preheader may connect via JMP (out_end) or BR (false branch -> header) */
            }
            else if (bb->num_preds == 1) {
                U16 p = bb->preds[0];
                if (fn.blocks[p].num_succs == 2) {
                    ir_ref b_end = (fn.blocks[p].succ[0] == b_idx)
                                   ? bb_info[p].out_branch_end[0]
                                   : bb_info[p].out_branch_end[1];
                    ir_BEGIN(b_end);
                }
                else {
                    ir_BEGIN(bb_info[p].out_end);
                }
            }
            else if (bb->num_preds >= 2) {
                ir_ref pred_ends[JIT_MAX_PREDS];
                U16 p;
                for (p = 0; p < bb->num_preds; p++) {
                    U16 pid = bb->preds[p];
                    if (fn.blocks[pid].num_succs == 2) {
                        pred_ends[p] = (fn.blocks[pid].succ[0] == b_idx)
                                       ? bb_info[pid].out_branch_end[0]
                                       : bb_info[pid].out_branch_end[1];
                    }
                    else {
                        pred_ends[p] = bb_info[pid].out_end;
                    }
                }
                if (bb->num_preds == 2) {
                    ir_MERGE_2(pred_ends[0], pred_ends[1]);
                }
                else {
                    ir_MERGE_N(bb->num_preds, pred_ends);
                }
            }
        }

        cur = bb->first_ins;
        while (cur >= 0) {
            const JitIns *ins = &fn.insns[cur];
            {
                JitCgCtx cg;
                cg.ctx               = ctx;
                cg.fn                = &fn;
                cg.reg               = reg;
                cg.max_live          = max_live;
                cg.thx_ref           = thx_ref;
                cg.live_buf          = live_buf;
                cg.saved_curpm_ref   = saved_curpm_ref;
                cg.entry_tmps_ix_ref = entry_tmps_ix_ref;
                cg.fn_has_mortals    = fn_has_mortals;
                cg.scratch_iv_slot   = scratch_iv_slot;
                cg.scratch_sv_slot   = scratch_sv_slot;
                cg.mc_val_buf        = mc_val_buf;
                cg.pc_val_buf        = pc_val_buf;
                cg.sret_slot         = sret_slot;
                cg.anon_val_buf      = anon_val_buf;
                cg.mut_iter_slot     = mut_iter_slot;
                cg.kb_sv_slot        = kb_sv_slot;
                cg.kb_byte_slot      = kb_byte_slot;
                cg.ro_clean_slot     = ro_clean_slot;
                cg.ro_truthy_vals    = ro_truthy_vals;
                cg.ro_byte_ok        = ro_byte_ok;
                cg.ro_byte_vals      = ro_byte_vals;
                cg.ro_qr_ok          = ro_qr_ok;
                cg.ro_qr_var         = ro_qr_var;
                cg.curpad            = curpad;
                cg.lo_ref            = lo_ref;
                cg.hi_ref            = hi_ref;
                cg.iter_av           = iter_av;
                cg.ary_base_ref      = ary_base_ref;
                cg.ary_fill_ref      = ary_fill_ref;
                cg.list_base_ref     = list_base_ref;
                cg.list_cnt_ref      = list_cnt_ref;
                cg.dyn_key_buf       = dyn_key_buf;
#ifdef ObjectFIELDS
                cg.obj_fields_ref        = obj_fields_ref;
                cg.self_obj_ref          = self_obj_ref;
                cg.has_written_obj_field = has_written_obj_field;
#endif
                cg.fn_has_mem_store  = fn_has_mem_store;
                cg.fn_use_rc_guard   = fn_use_rc_guard;
                cg.fn_has_cold_exits = fn_has_cold_exits;
                cg.var_svs           = var_svs;
                cg.var_entry_vals    = var_entry_vals;
                cg.val_map           = val_map;
                cg.bb_info           = bb_info;
                jit_cg_emit_ins(&cg, b_idx, bb, cur, ins);
            }
            cur = ins->next_in_block;
        }
    }

    /* 6. Wire header_bb backedge to loop_begin + header PHIs */
    {
        const JitBlock *hdr = &fn.blocks[fn.header_bb];
        ir_ref back_end = IR_UNUSED;
        U16 p;
        for (p = 0; p < hdr->num_preds; p++) {
            if (hdr->preds[p] != fn.entry_bb) {
                back_end = bb_info[hdr->preds[p]].out_end;
                break;
            }
        }
        if (back_end == IR_UNUSED) {
            ir_free(ctx);
            jit_cg_free_region(aTHX_ reg);
            jit_ir_free(&fn);
            return NULL;
        }
        ir_MERGE_SET_OP(bb_info[fn.header_bb].loop_begin, 2, back_end);

        {
            I32 cur = hdr->first_ins;
            while (cur >= 0) {
                const JitIns *ins = &fn.insns[cur];
                if (ins->op == JIR_PHI && ins->phi_count >= 2) {
                    ir_PHI_SET_OP(val_map[cur], 2,
                                  val_map[fn.phi_args[ins->phi_start + 1].val_id]);
                }
                cur = ins->next_in_block;
            }
        }
    }

    /* 7. Cold entry bailout merge */
    ir_MERGE_list(bail_list);
    {
        ir_ref args_bail[2], bail_ret;
#ifdef MULTIPLICITY
        args_bail[0] = thx_ref;
        args_bail[1] = ir_CONST_ADDR(reg);
        bail_ret = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), 2, args_bail);
#else
        args_bail[0] = ir_CONST_ADDR(reg);
        bail_ret = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), 1, args_bail);
#endif
        ir_RETURN(bail_ret);
    }

    {
        bool loop_sub_ok     = jit_check_loop_sub_eligible(&fn);
        bool has_perl_calls  = (fn.num_perl_call_sites > 0) ? TRUE : FALSE;
        bool no_direct_croak = (fn.kind != JIT_LOOP_PATTERN_B) ? TRUE : FALSE;
        OP  *loop_exit       = fn.exit_op;
        char lbl[224];
        if (no_direct_croak) {
            U32 ii_c;
            for (ii_c = 0; ii_c < fn.num_insns; ii_c++) {
                if (jit_ir_op_effects(fn.insns[ii_c].op) & JIT_EFF_MAY_CROAK) {
                    no_direct_croak = FALSE;
                    break;
                }
            }
        }
        snprintf(lbl, sizeof(lbl), "loop@%s:%ld",
                 jit_cop_file(PL_curcop),
                 PL_curcop ? (long)CopLINE(PL_curcop) : 0L);
        if (UNLIKELY((jit_runtime_trace_flags() & JIT_TRACE_IR)
                     && jit_runtime_trace_match(lbl))) {
            char *irbuf = (char *)malloc(65536);
            if (irbuf) {
                jit_ir_dump(&fn, irbuf, 65536);
                fprintf(stderr, "=== [jit:ir] %s ===\n%s", lbl, irbuf);
                free(irbuf);
            }
        }
        code_fn = jit_codegen_emit_ir(ctx, lbl);
        ir_free(ctx);
        jit_ir_free(&fn);

        if (!code_fn) {
            jit_cg_free_region(aTHX_ reg);
            return NULL;
        }

        reg->code_fn         = (JitPpFn)code_fn;
        reg->sub_alive       = 1;
        reg->has_perl_calls  = has_perl_calls ? 1 : 0;
        reg->no_direct_croak = no_direct_croak ? 1 : 0;
        if (loop_sub_ok && no_direct_croak) {
            reg->loop_sub_eligible = 1;
            reg->exit_op           = loop_exit;
        }
        return reg;
    }
}
