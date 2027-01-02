#include "jit_frontend_internal.h"

I32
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

I32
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

I32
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
    if (!check_sig && fe->open_mark_snap >= 0) {
        return fe->open_mark_snap;
    }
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
        else if (stk[s].type == JT_SV || stk[s].type == JT_AV || stk[s].type == JT_HV) {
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
fe_stk_has_container(const OpStackEntry *stk, int n)
{
    int i;
    for (i = 0; i < n; i++) {
        if (stk[i].type == JT_AV || stk[i].type == JT_HV) {
            return TRUE;
        }
    }
    return FALSE;
}

static bool
fe_lower_block(pTHX_ FeCtx *fe, U16 bb_id, OP *start_op)
{
    U16 orig_bb_id = bb_id;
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

    fe->open_mark_snap = -1;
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
    else if (fe->has_in_stack_val[bb_id]) {
        stk[sp].val_id      = fe->in_stack_val[bb_id];
        stk[sp].type        = (JitType)fe->in_stack_val_type[bb_id];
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
                    if (sp == 1
                        && (op->op_type == OP_AND || op->op_type == OP_OR
                            || op->op_type == OP_COND_EXPR || op->op_type == OP_NOT)) {
                        I32 bval;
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
                            if (bval < 0) return FALSE;
                        }
                        fe->has_in_stack_bool[tgt] = TRUE;
                        fe->out_stack_bool[bb_id]  = bval;
                        sp = 0;
                    }
                    else if (op->op_type == OP_UNSTACK || op->op_type == OP_NEXTSTATE) {
                        if (mark_sp != 0) return FALSE;
                        sp = 0;
                    }
                    else if (sp == 1 && mark_sp == 0
                             && !fe->has_in_stack_bool[tgt]
                             && !stk[0].is_pad_lval && !stk[0].is_sv_lval
                             && (stk[0].type == JT_I64 || stk[0].type == JT_F64
                                 || stk[0].type == JT_SV || stk[0].type == JT_BOOL)) {
                        fe->has_in_stack_val[tgt]     = TRUE;
                        fe->out_stack_val[bb_id]      = stk[0].val_id;
                        fe->out_stack_val_type[bb_id] = (U8)stk[0].type;
                        sp = 0;
                    }
                    else if (sp != 0) {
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
            op = op->op_next;
            break;

        case OP_UNSTACK:
            if (mark_sp != 0) return FALSE;
            sp = 0;
            op = op->op_next;
            break;

        case OP_NEXTSTATE:
            if (mark_sp == 0) sp = 0;
            cur_cop = (COP *)op;
            op = op->op_next;
            break;

        case OP_ENTER:
            if (bdepth >= 8) return FALSE;
            if (fe->fn->has_regex_match) {
                I32 cp = jit_ir_emit(fe->fn, bb_id, JIR_CURPM_PUSH, JT_VOID,
                                     JIT_VAL_NONE, JIT_VAL_NONE);
                if (cp < 0) return FALSE;
                fe->fn->insns[cp].imm_u8 = bdepth;
            }
            bdepth++;
            op = op->op_next;
            break;

        case OP_LEAVE:
            if (bdepth == 0) return FALSE;
            bdepth--;
            if (fe->fn->has_regex_match) {
                I32 cp = jit_ir_emit(fe->fn, bb_id, JIR_CURPM_POP, JT_VOID,
                                     JIT_VAL_NONE, JIT_VAL_NONE);
                if (cp < 0) return FALSE;
                fe->fn->insns[cp].imm_u8 = bdepth;
            }
            op = op->op_next;
            break;

        case OP_PUSHMARK: {
            FeInlineCall *ic = fe_find_inline_call_by_pushmark(fe, op);
            FePushSite *ps = ic ? NULL : fe_find_push_site_by_pushmark(fe, op);
            OP *ret_cons = NULL;
            OP *anon_cons = NULL;
            I32 snap_id;
            if (!ic && !ps) {
                OP *c = fe_find_mark_consumer(op);
                if (c && (c->op_type == OP_ANONHASH || c->op_type == OP_ANONLIST
                          || c->op_type == OP_JOIN || c->op_type == OP_SPRINTF)) {
                    anon_cons = c;
                }
                else if (mark_sp == 0 && c && c->op_type == OP_RETURN) {
                    ret_cons = c;
                }
            }
            if ((!ic && !ps && !ret_cons && !anon_cons) || mark_sp >= JIT_MAX_MARK_DEPTH) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            marks[mark_sp].snap_id       = snap_id;
            marks[mark_sp].stk_base      = sp;
            marks[mark_sp].ic            = ic;
            marks[mark_sp].push_op       = ps ? ps->push_op : NULL;
            marks[mark_sp].push_rv2av_op = ps ? ps->rv2av_op : NULL;
            marks[mark_sp].return_op     = ret_cons;
            marks[mark_sp].anon_op       = anon_cons;
            mark_sp++;
            fe->open_mark_snap = marks[0].snap_id;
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
            OpStackEntry args[JIT_PERL_CALL_MAX_ARGS];
            OpStackEntry call_res;
            bool has_res = FALSE;
            U8 a_i;
            if (mark_sp <= 0) return FALSE;
            mf = marks[--mark_sp];
            ic = mf.ic;
            if (!ic || ic->entersub_op != op || mf.snap_id < 0
                || ic->argc > JIT_PERL_CALL_MAX_ARGS
                || sp != mf.stk_base + ic->argc) {
                return FALSE;
            }
            if (ic->is_perl_call) {
                U16 site_idx, v_i;
                JitPerlCallSpec *ps;
                I32 call_id, post_snap;
                U8 want_bits = (op->op_flags & OPf_WANT);
                bool is_push_list = (want_bits == OPf_WANT_LIST);
                bool want_val = (!is_push_list && want_bits != OPf_WANT_VOID) ? TRUE : FALSE;
                I32 push_av_val = JIT_VAL_NONE;
                OP *after_op = op->op_next;
                /* Allow top-level calls or calls directly inside a push/return mark. */
                if (mark_sp > 1 || (mark_sp == 1 && !marks[0].push_op && !marks[0].return_op)) {
                    return FALSE;
                }
                if (fe->fn->num_perl_call_sites >= JIT_MAX_PERL_CALL_SITES
                    || !ic->perl_dispatch_sv) {
                    return FALSE;
                }
                for (a_i = 0; a_i < ic->argc; a_i++) {
                    args[a_i] = stk[sp - ic->argc + a_i];
                }
                sp -= ic->argc;

                if (is_push_list) {
                    OP *pop_op;
                    if (mark_sp != 1 || !marks[0].push_op || op->op_next != marks[0].push_op
                        || sp != marks[0].stk_base + 1 || stk[sp - 1].type != JT_AV) {
                        return FALSE;
                    }
                    pop_op = marks[--mark_sp].push_op;
                    push_av_val = stk[--sp].val_id;
                    after_op = pop_op->op_next;
                }
                if (fe_stk_has_container(stk, sp)) {
                    return FALSE;
                }

                site_idx = fe->fn->num_perl_call_sites++;
                ps = &fe->fn->perl_call_sites[site_idx];
                memset(ps, 0, sizeof(*ps));
                ps->dispatch_sv     = ic->perl_dispatch_sv;
                ps->callee_first_op = ic->perl_callee_first_op;
                ps->callee_cv       = ic->perl_callee_cv;
                ps->call_cop        = cur_cop;
                ps->is_method   = ic->is_method ? 1 : 0;
                ps->want_val    = is_push_list ? 2 : (want_val ? 1 : 0);
                ps->argc        = ic->argc;

                /* Spill all live unboxed non-LOOP_ITER vars before calling Perl. */
                for (v_i = 0; v_i < fe->fn->num_vars; v_i++) {
                    const JitVarInfo *vi = &fe->fn->vars[v_i];
                    if ((vi->loop_type == JT_I64 || vi->loop_type == JT_F64)
                        && !(vi->flags & JIT_VAR_LOOP_ITER)
                        && cur_vals[v_i] >= 0) {
                        if ((vi->flags & JIT_VAR_WRITTEN) || (vi->flags & JIT_VAR_LOOP_LOCAL)) {
                            ps->spill_vars[ps->num_spills] = v_i;
                            ps->spill_vals[ps->num_spills] = cur_vals[v_i];
                            ps->num_spills++;
                        }
                    }
                }
                for (a_i = 0; a_i < ic->argc; a_i++) {
                    JitType at = args[a_i].type;
                    if (at != JT_SV && at != JT_I64 && at != JT_F64 && at != JT_BOOL) {
                        return FALSE;
                    }
                    ps->arg_vals[a_i]  = args[a_i].val_id;
                    ps->arg_types[a_i] = (U8)at;
                    if (args[a_i].padix != 0) {
                        I32 av = fe_find_var(fe, args[a_i].padix);
                        if (av >= 0) {
                            if (fe->fn->vars[av].flags & JIT_VAR_LOOP_ITER) {
                                if (fe->fn->kind == JIT_LOOP_PATTERN_A) {
                                    ps->iter_arg_mask |= (U16)(1U << a_i);
                                }
                            }
                            else {
                                ps->arg_padix[a_i] = args[a_i].padix;
                            }
                        }
                    }
                    else if (fe->fn->kind == JIT_LOOP_PATTERN_A
                             && fe->fn->iter_is_defgv
                             && fe->iter_elem_var >= 0
                             && args[a_i].val_id == cur_vals[fe->iter_elem_var]) {
                        ps->iter_arg_mask |= (U16)(1U << a_i);
                    }
                }

                call_id = jit_ir_emit(fe->fn, bb_id, JIR_CALL_PERL,
                                      want_val ? JT_SV : JT_VOID,
                                      push_av_val, JIT_VAL_NONE);
                if (call_id < 0) return FALSE;
                fe->fn->insns[call_id].imm_u32 = site_idx;

                if (want_val) {
                    if (sp >= JIT_MAX_STACK_LIVE) return FALSE;
                    stk[sp].val_id      = call_id;
                    stk[sp].type        = JT_SV;
                    stk[sp].is_pad_lval = FALSE;
                    stk[sp].is_sv_lval  = FALSE;
                    stk[sp].padix       = 0;
                    sp++;
                }

                /* Build post-call snapshot at after_op with zero outer pad spills
                 * (pad memory is already authoritative after the Perl call). */
                {
                    I32 empty_cur[JIT_MAX_VARS];
                    I32 saved_oms = fe->open_mark_snap;
                    fe->open_mark_snap = -1;
                    for (v_i = 0; v_i < JIT_MAX_VARS; v_i++) {
                        empty_cur[v_i] = (v_i < fe->fn->num_vars
                                          && (fe->fn->vars[v_i].flags & JIT_VAR_LOOP_ITER))
                                         ? cur_vals[v_i] : JIT_VAL_NONE;
                    }
                    post_snap = fe_build_snap(fe, after_op, cur_cop, bdepth, FALSE,
                                              empty_cur, stk, sp, -1);
                    fe->open_mark_snap = saved_oms;
                    if (post_snap < 0) return FALSE;
                    /* Record live loop-locals so post-call deopt clears SVs_PADSTALE
                     * and registers save_clearsv for refcounted/aliased locals. */
                    for (v_i = 0; v_i < fe->fn->num_vars; v_i++) {
                        const JitVarInfo *vi = &fe->fn->vars[v_i];
                        if ((vi->flags & JIT_VAR_LOOP_LOCAL) && cur_vals[v_i] >= 0) {
                            JitSnapSpec *sp_s = &fe->fn->snaps[post_snap];
                            if (sp_s->num_alive_locals < JIT_MAX_VARS) {
                                sp_s->alive_local_padix[sp_s->num_alive_locals++] = vi->padix;
                            }
                        }
                    }
                    if (mark_sp == 1) {
                        fe->fn->snaps[post_snap].push_mark_at_base = 1;
                        fe->fn->snaps[post_snap].mark_base_slot    = (U8)marks[0].stk_base;
                    }
                }
                fe->fn->insns[call_id].snap_id = post_snap;

                /* Reload all unboxed non-LOOP_ITER vars from Perl SVs after the call. */
                for (v_i = 0; v_i < fe->fn->num_vars; v_i++) {
                    const JitVarInfo *vi = &fe->fn->vars[v_i];
                    if ((vi->loop_type == JT_I64 || vi->loop_type == JT_F64)
                        && !(vi->flags & JIT_VAR_LOOP_ITER)
                        && cur_vals[v_i] >= 0) {
                        JitIrOp rop = (vi->loop_type == JT_F64) ? JIR_RELOAD_NV : JIR_RELOAD_IV;
                        I32 rid = jit_ir_emit(fe->fn, bb_id, rop, vi->loop_type,
                                              JIT_VAL_NONE, JIT_VAL_NONE);
                        if (rid < 0) return FALSE;
                        fe->fn->insns[rid].imm_u32 = v_i;
                        fe->fn->insns[rid].snap_id = post_snap;
                        cur_vals[v_i] = rid;
                    }
                }

                fe->open_mark_snap = (mark_sp > 0) ? marks[0].snap_id : -1;
                op = after_op;
                break;
            }
            if (ic->plan.has_sv_mem_write && (mark_sp > 0 || fe_stk_has_container(stk, sp))) {
                return FALSE;
            }
            for (a_i = 0; a_i < ic->argc; a_i++) {
                args[a_i] = stk[sp - ic->argc + a_i];
            }
            sp -= ic->argc;
            if (ic->is_sub_jit) {
                JitRegion *sub_reg = ic->sub_reg;
                U16 site_idx;
                JitSubCallSite *site;
                I32 call_id;
                bool want_val = ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) ? TRUE : FALSE;
                if (!sub_reg || !sub_reg->sub_inner_fn
                    || fe->fn->num_sub_call_sites >= JIT_MAX_SUB_CALL_SITES
                    || ((sub_reg->sub_flags & JIT_SUB_HAS_MEM_WRITE)
                        && fe_stk_has_container(stk, sp))) {
                    return FALSE;
                }
                if (ic->is_method) {
                    I32 g_id;
                    if (ic->argc < 1 || args[0].type != JT_SV) return FALSE;
                    g_id = jit_ir_emit(fe->fn, bb_id, JIR_GUARD_OBJ_STASH, JT_VOID,
                                       args[0].val_id, JIT_VAL_NONE);
                    if (g_id < 0) return FALSE;
                    fe->fn->insns[g_id].imm_ptr = (void *)ic->expected_stash;
                    fe->fn->insns[g_id].snap_id = mf.snap_id;
                }
                site_idx = fe->fn->num_sub_call_sites++;
                site     = &fe->fn->sub_call_sites[site_idx];
                memset(site, 0, sizeof(*site));
                site->callee_reg  = sub_reg;
                site->actual_argc = ic->argc;
                site->want_val    = want_val ? 1 : 0;
                for (a_i = 0; a_i < ic->argc; a_i++) {
                    JitType pt = (JitType)sub_reg->sub_param_types[a_i];
                    JitType at = args[a_i].type;
                    if (pt == JT_I64 && at != JT_I64 && at != JT_SV) return FALSE;
                    if (pt == JT_F64 && at != JT_F64 && at != JT_I64 && at != JT_SV) return FALSE;
                    if (pt == JT_SV && at != JT_SV && at != JT_I64 && at != JT_F64 && at != JT_BOOL) {
                        return FALSE;
                    }
                    site->arg_vals[a_i]  = args[a_i].val_id;
                    site->arg_types[a_i] = (U8)at;
                }
                call_id = jit_ir_emit(fe->fn, bb_id, JIR_CALL_SUB_JIT,
                                      want_val ? (JitType)sub_reg->sub_ret_type : JT_VOID,
                                      JIT_VAL_NONE, JIT_VAL_NONE);
                if (call_id < 0) return FALSE;
                fe->fn->insns[call_id].imm_u32 = site_idx;
                fe->fn->insns[call_id].snap_id = mf.snap_id;
                has_res = want_val;
                if (want_val) {
                    call_res.val_id      = call_id;
                    call_res.type        = (JitType)sub_reg->sub_ret_type;
                    call_res.is_pad_lval = FALSE;
                    call_res.is_sv_lval  = FALSE;
                    call_res.padix       = 0;
                }
            }
            else if (!fe_lower_inline_callee(aTHX_ fe, &bb_id, ic, args, cur_vals, mf.snap_id,
                                             &call_res, &has_res)) {
                return FALSE;
            }
            fe->open_mark_snap = (mark_sp > 0) ? marks[0].snap_id : -1;
            if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                if (!has_res || sp >= JIT_MAX_STACK_LIVE) return FALSE;
                stk[sp++] = call_res;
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
            bool suppress_lval = (mark_sp > 0
                                  && (marks[mark_sp - 1].ic != NULL
                                      || marks[mark_sp - 1].anon_op != NULL))
                                 || (op->op_next != NULL
                                     && (op->op_next->op_type == OP_RV2AV
                                         || op->op_next->op_type == OP_RV2HV
                                         || op->op_next->op_type == OP_BLESSED
                                         || op->op_next->op_type == OP_REFTYPE
                                         || op->op_next->op_type == OP_POS));
            if (v_idx < 0 || sp >= JIT_MAX_STACK_LIVE || cur_vals[v_idx] < 0) {
                return FALSE;
            }
            stk[sp].val_id      = cur_vals[v_idx];
            stk[sp].type        = fe->fn->insns[cur_vals[v_idx]].type;
            stk[sp].is_pad_lval = (!suppress_lval && (op->op_flags & OPf_MOD)) ? TRUE : FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = op->op_targ;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_GVSV: {
            GV *gv = cGVOPx_gv(op);
            I32 paren = 0;
            if (sp >= JIT_MAX_STACK_LIVE) {
                return FALSE;
            }
            if (fe->fn->iter_is_defgv && fe->iter_elem_var >= 0 && gv == PL_defgv) {
                if (cur_vals[fe->iter_elem_var] < 0) {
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
            if (jit_classify_capture_gv(aTHX_ gv, &paren)) {
                I32 cid = jit_ir_emit(fe->fn, bb_id, JIR_RX_CAPTURE, JT_SV,
                                      JIT_VAL_NONE, JIT_VAL_NONE);
                if (cid < 0) return FALSE;
                fe->fn->insns[cid].imm_ptr = (void *)gv;
                fe->fn->insns[cid].imm_u32 = (U32)paren;
                stk[sp].val_id      = cid;
                stk[sp].type        = JT_SV;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
                op = op->op_next;
                break;
            }
            return FALSE;
        }

        case OP_POS: {
            if (op->op_flags & OPf_MOD) {
                OP *sass = op->op_next;
                I32 snap_id, sid;
                JitType rhs_t;
                if (mark_sp > 0 || sp < 2 || stk[sp - 1].type != JT_SV
                    || !sass || sass->op_type != OP_SASSIGN
                    || (sass->op_flags & OPf_WANT) != OPf_WANT_VOID
                    || fe_find_bmap(fe, sass) >= 0
                    || fe_stk_has_container(stk, sp - 2)) {
                    return FALSE;
                }
                rhs_t = stk[sp - 2].type;
                if (rhs_t != JT_SV && rhs_t != JT_I64) {
                    return FALSE;
                }
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                sid = jit_ir_emit(fe->fn, bb_id, JIR_SV_POS_SET, JT_VOID,
                                  stk[sp - 1].val_id, stk[sp - 2].val_id);
                if (sid < 0) return FALSE;
                fe->fn->insns[sid].imm_u8  = (rhs_t == JT_I64) ? 1 : 0;
                fe->fn->insns[sid].snap_id = snap_id;
                sp -= 2;
                op = sass->op_next;
                break;
            }
            else {
                I32 snap_id, pid;
                if (sp < 1 || stk[sp - 1].type != JT_SV) {
                    return FALSE;
                }
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                pid = jit_ir_emit(fe->fn, bb_id, JIR_SV_POS_GET, JT_SV,
                                  stk[sp - 1].val_id, JIT_VAL_NONE);
                if (pid < 0) return FALSE;
                fe->fn->insns[pid].imm_u32 = (U32)op->op_targ;
                fe->fn->insns[pid].snap_id = snap_id;
                stk[sp - 1].val_id      = pid;
                stk[sp - 1].type        = JT_SV;
                stk[sp - 1].is_pad_lval = FALSE;
                stk[sp - 1].is_sv_lval  = FALSE;
                stk[sp - 1].padix       = 0;
                op = op->op_next;
                break;
            }
        }

        case OP_PADSV_STORE: {
            I32 v_idx = fe_find_var(fe, op->op_targ);
            I32 rhs;
            JitType rhs_t;
            if (mark_sp > 0 || v_idx < 0 || sp < 1
                || fe_stk_has_container(stk, sp - 1)) {
                return FALSE;
            }
            rhs   = stk[sp - 1].val_id;
            rhs_t = stk[sp - 1].type;
            if (fe->fn->vars[v_idx].loop_type == JT_SV) {
                I32 dst_sv = (fe->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL)
                             ? fe->loop_local_sv[v_idx] : cur_vals[v_idx];
                I32 snap_id, st_id;
                JitIrOp st_op;
                if (dst_sv < 0
                    || (rhs_t != JT_SV && rhs_t != JT_I64 && rhs_t != JT_F64)) {
                    return FALSE;
                }
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                st_op = (rhs_t == JT_SV) ? JIR_SV_STORE_SV
                      : ((rhs_t == JT_F64) ? JIR_SV_STORE_NV : JIR_SV_STORE_IV);
                st_id = jit_ir_emit(fe->fn, bb_id, st_op, JT_VOID, dst_sv, rhs);
                if (st_id < 0) return FALSE;
                fe->fn->insns[st_id].snap_id = snap_id;
                if (st_op != JIR_SV_STORE_SV) {
                    fe->fn->insns[st_id].imm_u8 = 1;
                }
                cur_vals[v_idx] = dst_sv;
                rhs = dst_sv;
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
            if (mark_sp > 0 || sp < 2 || !stk[sp - 1].is_pad_lval
                || fe_stk_has_container(stk, sp - 2)) {
                return FALSE;
            }
            v_idx = fe_find_var(fe, stk[sp - 1].padix);
            if (v_idx < 0) return FALSE;
            rhs   = stk[sp - 2].val_id;
            rhs_t = stk[sp - 2].type;
            if (fe->fn->vars[v_idx].loop_type == JT_SV) {
                I32 dst_sv = (fe->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL)
                             ? fe->loop_local_sv[v_idx] : cur_vals[v_idx];
                I32 snap_id, st_id;
                JitIrOp st_op;
                if (dst_sv < 0
                    || (rhs_t != JT_SV && rhs_t != JT_I64 && rhs_t != JT_F64)) {
                    return FALSE;
                }
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                st_op = (rhs_t == JT_SV) ? JIR_SV_STORE_SV
                      : ((rhs_t == JT_F64) ? JIR_SV_STORE_NV : JIR_SV_STORE_IV);
                st_id = jit_ir_emit(fe->fn, bb_id, st_op, JT_VOID, dst_sv, rhs);
                if (st_id < 0) return FALSE;
                fe->fn->insns[st_id].snap_id = snap_id;
                if (st_op != JIR_SV_STORE_SV) {
                    fe->fn->insns[st_id].imm_u8 = 1;
                }
                cur_vals[v_idx] = dst_sv;
                rhs = dst_sv;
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
        case OP_RIGHT_SHIFT: {
            bool is_bit_op = (t == OP_BIT_AND || t == OP_BIT_OR || t == OP_BIT_XOR
                              || t == OP_NBIT_AND || t == OP_NBIT_OR || t == OP_NBIT_XOR
                              || t == OP_LEFT_SHIFT || t == OP_RIGHT_SHIFT);
            bool bit_use_int = (is_bit_op && (op->op_private & OPpUSEINT)) ? TRUE : FALSE;
            bool is_int_op = (is_bit_op || t == OP_MODULO || t == OP_I_ADD || t == OP_I_SUBTRACT
                              || t == OP_I_MULTIPLY || t == OP_I_DIVIDE || t == OP_I_MODULO);
            bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
            bool is_targ_my = (op->op_private & OPpTARGET_MY) ? TRUE : FALSE;
            bool is_sv_lval_stacked = (is_stacked && sp >= 2 && stk[sp - 2].is_sv_lval);
            OpStackEntry lhs, rhs;
            JitType res_t;
            JitIrOp ir_op;
            I32 snap_id = -1, orig_lval_sv = JIT_VAL_NONE;
            I32 res_id;

            if (sp < 2) return FALSE;
            if ((is_stacked || is_targ_my) && fe_stk_has_container(stk, sp - 2)) {
                return FALSE;
            }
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
                if (mark_sp > 0) return FALSE;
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
                    else if (direct_f64) fe->fn->insns[lhs.val_id].imm_u8 = 2;
                    lhs.type = ut;
                }
                if (rhs.type == JT_SV) {
                    rhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                             (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                             ut, rhs.val_id, JIT_VAL_NONE);
                    if (rhs.val_id < 0) return FALSE;
                    fe->fn->insns[rhs.val_id].snap_id = u_snap;
                    if (spec_f64) fe->fn->insns[rhs.val_id].imm_u8 = 1;
                    else if (direct_f64) fe->fn->insns[rhs.val_id].imm_u8 = 2;
                    rhs.type = ut;
                }
            }
            if (is_int_op) {
                if (lhs.type != JT_I64 || rhs.type != JT_I64) {
                    return FALSE;
                }
                res_t = JT_I64;
                if (t == OP_I_ADD)           ir_op = JIR_ADD_I64_WRAP;
                else if (t == OP_I_SUBTRACT) ir_op = JIR_SUB_I64_WRAP;
                else if (t == OP_I_MULTIPLY) ir_op = JIR_MUL_I64_WRAP;
                else if (t == OP_I_DIVIDE)   ir_op = JIR_DIV_I64_GUARDED;
                else if (t == OP_MODULO)     ir_op = JIR_MOD_PERL_I64;
                else if (t == OP_BIT_AND || t == OP_NBIT_AND) ir_op = JIR_BIT_AND_I64;
                else if (t == OP_BIT_OR  || t == OP_NBIT_OR)  ir_op = JIR_BIT_OR_I64;
                else if (t == OP_BIT_XOR || t == OP_NBIT_XOR) ir_op = JIR_BIT_XOR_I64;
                else if (t == OP_LEFT_SHIFT)  ir_op = JIR_SHL_I64;
                else if (t == OP_RIGHT_SHIFT) ir_op = JIR_SHR_I64;
                else                          ir_op = JIR_MOD_I64_GUARDED;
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
                || ir_op == JIR_MOD_I64_GUARDED || ir_op == JIR_MOD_PERL_I64
                || ir_op == JIR_DIV_F64_GUARDED
                || ir_op == JIR_SHL_I64 || ir_op == JIR_SHR_I64
                || ((ir_op == JIR_BIT_AND_I64 || ir_op == JIR_BIT_OR_I64
                     || ir_op == JIR_BIT_XOR_I64) && !bit_use_int)) {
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
            if (is_bit_op) {
                fe->fn->insns[res_id].imm_u8 = bit_use_int ? 1 : 0;
            }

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
                if (v_idx < 0 || fe->fn->vars[v_idx].loop_type == JT_SV) return FALSE;
                if (res_t == JT_F64 && fe->fn->vars[v_idx].loop_type != JT_F64) {
                    fe->fn->vars[v_idx].loop_type = JT_F64;
                }
                cur_vals[v_idx] = res_id;
            }
            else if (is_targ_my) {
                I32 v_idx = fe_find_var(fe, op->op_targ);
                if (v_idx < 0 || fe->fn->vars[v_idx].loop_type == JT_SV) return FALSE;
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

        case OP_COMPLEMENT:
        case OP_NCOMPLEMENT: {
            OpStackEntry x;
            I32 res_id;
            if (sp < 1 || !(op->op_private & OPpUSEINT)) return FALSE;
            x = stk[sp - 1];
            if (x.type == JT_SV) {
                I32 u_snap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                           cur_vals, stk, sp, -1);
                if (u_snap < 0) return FALSE;
                x.val_id = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV,
                                       JT_I64, x.val_id, JIT_VAL_NONE);
                if (x.val_id < 0) return FALSE;
                fe->fn->insns[x.val_id].snap_id = u_snap;
                x.type = JT_I64;
            }
            if (x.type != JT_I64) return FALSE;
            res_id = jit_ir_emit(fe->fn, bb_id, JIR_BIT_NOT_I64, JT_I64,
                                 x.val_id, JIT_VAL_NONE);
            if (res_id < 0) return FALSE;
            if ((op->op_flags & OPf_WANT) == OPf_WANT_VOID) {
                sp--;
            }
            else {
                stk[sp - 1].val_id      = res_id;
                stk[sp - 1].type        = JT_I64;
                stk[sp - 1].is_pad_lval = FALSE;
                stk[sp - 1].is_sv_lval  = FALSE;
                stk[sp - 1].padix       = 0;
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
                bool spec_f64 = (t != OP_I_NEGATE && fe_op_wants_f64(fe, op));
                JitType ut = spec_f64 ? JT_F64 : JT_I64;
                I32 u_snap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                           cur_vals, stk, sp, -1);
                if (u_snap < 0) return FALSE;
                x.val_id = jit_ir_emit(fe->fn, bb_id,
                                       (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                       ut, x.val_id, JIT_VAL_NONE);
                if (x.val_id < 0) return FALSE;
                fe->fn->insns[x.val_id].snap_id = u_snap;
                if (spec_f64) fe->fn->insns[x.val_id].imm_u8 = 1;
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
            bool is_post = (t == OP_POSTINC || t == OP_POSTDEC
                            || t == OP_I_POSTINC || t == OP_I_POSTDEC);
            OpStackEntry x;
            I32 v_idx = -1, one, res_id, snap_id = -1, orig_lval_sv = JIT_VAL_NONE;
            JitIrOp ir_op;
            bool is_sv_lv;
            if (sp < 1 || (!stk[sp - 1].is_pad_lval && !stk[sp - 1].is_sv_lval)
                || fe_stk_has_container(stk, sp - 1)) return FALSE;
            x = stk[sp - 1];
            is_sv_lv = x.is_sv_lval;
            if (is_sv_lv && mark_sp > 0) return FALSE;
            if (is_sv_lv) {
                orig_lval_sv = x.val_id;
                if (x.type == JT_SV) {
                    bool spec_f64 = (!is_int && fe_op_wants_f64(fe, op));
                    JitType ut = spec_f64 ? JT_F64 : JT_I64;
                    I32 u_snap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                               cur_vals, stk, sp, -1);
                    if (u_snap < 0) return FALSE;
                    x.val_id = jit_ir_emit(fe->fn, bb_id,
                                           (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                           ut, x.val_id, JIT_VAL_NONE);
                    if (x.val_id < 0) return FALSE;
                    fe->fn->insns[x.val_id].snap_id = u_snap;
                    if (spec_f64) fe->fn->insns[x.val_id].imm_u8 = 1;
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
                if (fe->open_mark_snap < 0) {
                    fe->fn->snaps[snap_id].deopt_reason = JIT_DEOPT_ARITH_OVF;
                }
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
            if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                stk[sp - 1].val_id      = is_post ? x.val_id : res_id;
                stk[sp - 1].type        = x.type;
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

        case OP_UNDEF: {
            I32 v_idx, snap_id, st_id;
            if (!(op->op_flags & OPf_KIDS) && !(op->op_private & OPpTARGET_MY)
                && !(op->op_flags & OPf_MOD)
                && (op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                I32 uid;
                if (sp >= JIT_MAX_STACK_LIVE) return FALSE;
                uid = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV,
                                  JIT_VAL_NONE, JIT_VAL_NONE);
                if (uid < 0) return FALSE;
                fe->fn->insns[uid].imm_ptr = (void *)&PL_sv_undef;
                stk[sp].val_id      = uid;
                stk[sp].type        = JT_SV;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
                op = op->op_next;
                break;
            }
            if (mark_sp > 0 || !(op->op_private & OPpTARGET_MY) || op->op_targ == 0
                || fe_stk_has_container(stk, sp)) {
                return FALSE;
            }
            v_idx = fe_find_var(fe, op->op_targ);
            if (v_idx < 0 || cur_vals[v_idx] < 0 || fe->fn->vars[v_idx].loop_type != JT_SV) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE, cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            st_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SET_UNDEF, JT_VOID,
                                cur_vals[v_idx], JIT_VAL_NONE);
            if (st_id < 0) return FALSE;
            fe->fn->insns[st_id].snap_id = snap_id;
            if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                if (sp >= JIT_MAX_STACK_LIVE) return FALSE;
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

        case OP_REGCOMP:
        case OP_MATCH: {
            bool is_dyn_qr = (t == OP_REGCOMP);
            OP *match_op = is_dyn_qr ? op->op_next : op;
            PMOP *pm;
            REGEXP *rx = NULL;
            U64 lo = 0, hi = 0;
            U8 cflags = 0;
            U8 want;
            I32 snap_id, target_val, re_val = JIT_VAL_NONE, res_id;
            bool is_stacked;
            bool use_cclass = FALSE;

            if (!match_op || match_op->op_type != OP_MATCH) {
                return FALSE;
            }
            if (is_dyn_qr && fe_find_bmap(fe, match_op) >= 0) {
                return FALSE;
            }
            pm = cPMOPx(match_op);
            want = (U8)(match_op->op_flags & OPf_WANT);
            is_stacked = (match_op->op_flags & OPf_STACKED) ? TRUE : FALSE;

            /* Snapshot BEFORE consuming stack args so deopt resumes at regcomp/match */
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;

            if (is_dyn_qr) {
                OP *re_op = (op->op_flags & OPf_KIDS) ? cUNOPx(op)->op_first : NULL;
                SV *re_sv = NULL;
                if (sp < 1 || stk[sp - 1].type != JT_SV) {
                    return FALSE;
                }
                if (re_op && re_op->op_type == OP_PADSV && re_op->op_targ != 0) {
                    re_sv = PL_curpad[re_op->op_targ];
                }
                else if (re_op && re_op->op_type == OP_GVSV) {
                    GV *gv = cGVOPx_gv(re_op);
                    if (gv && isGV(gv)) {
                        re_sv = GvSV(gv);
                    }
                }
                if (re_sv && SvROK(re_sv) && !SvGMAGICAL(re_sv)) {
                    REGEXP *cand = SvRX(re_sv);
                    if (cand && (SV *)cand == SvRV(re_sv)) {
                        rx = cand;
                    }
                }
                re_val = stk[--sp].val_id;
            }
            else {
                rx = PM_GETRE(pm);
                if (!rx) return FALSE;
            }

            if (is_stacked) {
                if (sp < 1 || stk[sp - 1].type != JT_SV) {
                    return FALSE;
                }
                target_val = stk[--sp].val_id;
            }
            else if (match_op->op_targ == 0) {
                if (!fe->fn->iter_is_defgv || fe->iter_elem_var < 0
                    || cur_vals[fe->iter_elem_var] < 0
                    || fe->fn->vars[fe->iter_elem_var].loop_type != JT_SV) {
                    return FALSE;
                }
                target_val = cur_vals[fe->iter_elem_var];
            }
            else {
                I32 v_idx = fe_find_var(fe, match_op->op_targ);
                if (v_idx < 0 || cur_vals[v_idx] < 0
                    || fe->fn->vars[v_idx].loop_type != JT_SV) {
                    return FALSE;
                }
                target_val = cur_vals[v_idx];
            }

            if (!fe->has_rx_capture
                && want == OPf_WANT_SCALAR
                && rx != NULL
                && !(pm->op_pmflags & (PMf_GLOBAL | PMf_KEEP | PMf_CONTINUE
                                       | RXf_PMf_KEEPCOPY | PMf_ONCE))
                && fe->fn->num_cclass_specs < JIT_MAX_CCLASS_SPECS
                && jit_analyze_cclass_rx(aTHX_ rx, &lo, &hi, &cflags)) {
                use_cclass = TRUE;
            }

            fe->fn->has_regex_match = TRUE;

            if (use_cclass) {
                U16 spec_idx = fe->fn->num_cclass_specs++;
                fe->fn->cclass_specs[spec_idx].lo_mask     = lo;
                fe->fn->cclass_specs[spec_idx].hi_mask     = hi;
                fe->fn->cclass_specs[spec_idx].flags       = (U8)(cflags | (is_dyn_qr ? JIT_CCLASS_IS_DYN_QR : 0));
                fe->fn->cclass_specs[spec_idx].pm_op       = pm;
                fe->fn->cclass_specs[spec_idx].expected_rx = is_dyn_qr ? rx : NULL;

                res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_MATCH_CCLASS, JT_BOOL,
                                     target_val, re_val);
                if (res_id < 0) return FALSE;
                fe->fn->insns[res_id].imm_u32 = spec_idx;
                fe->fn->insns[res_id].snap_id = snap_id;
            }
            else if (rx != NULL
                     && fe->fn->num_tok_rx_specs < JIT_MAX_TOK_RX_SPECS
                     && jit_analyze_tok_rx(aTHX_ pm, rx,
                                           &fe->fn->tok_rx_specs[fe->fn->num_tok_rx_specs])) {
                U16 tok_idx = fe->fn->num_tok_rx_specs++;
                fe->fn->tok_rx_specs[tok_idx].is_dyn_qr   = is_dyn_qr ? 1 : 0;
                fe->fn->tok_rx_specs[tok_idx].expected_rx = is_dyn_qr ? rx : NULL;
                fe->fn->tok_rx_specs[tok_idx].regcomp_op  = is_dyn_qr ? op : NULL;
                res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_MATCH_TOK,
                                     (want == OPf_WANT_SCALAR) ? JT_BOOL : JT_VOID,
                                     target_val, is_dyn_qr ? re_val : -1);
                if (res_id < 0) return FALSE;
                fe->fn->insns[res_id].imm_u32 = tok_idx;
                fe->fn->insns[res_id].snap_id = snap_id;
            }
            else {
                res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_MATCH_GENERAL,
                                     (want == OPf_WANT_SCALAR) ? JT_BOOL : JT_VOID,
                                     target_val, re_val);
                if (res_id < 0) return FALSE;
                fe->fn->insns[res_id].imm_ptr = (void *)pm;
                fe->fn->insns[res_id].imm_i64 = is_dyn_qr ? (I64)(intptr_t)op : 0;
                fe->fn->insns[res_id].imm_u8  = is_dyn_qr ? 1 : 0;
                fe->fn->insns[res_id].snap_id = snap_id;
            }

            if (want == OPf_WANT_SCALAR) {
                if (sp >= JIT_MAX_STACK_LIVE) return FALSE;
                stk[sp].val_id      = res_id;
                stk[sp].type        = JT_BOOL;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
            }
            op = match_op->op_next;
            break;
        }

        case OP_TRANS:
        case OP_TRANSR: {
            bool is_r       = (t == OP_TRANSR) ? TRUE : FALSE;
            bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
            bool is_mut;
            JitTransSpec spec;
            I32 snap_id, target_val, res_id;
            U16 spec_idx;
            JitType res_type;

            if (fe->fn->num_trans_specs >= JIT_MAX_TRANS_SPECS
                || !jit_analyze_trans_op(aTHX_ op, &spec)) {
                return FALSE;
            }
            is_mut = (!is_r && (!(spec.flags & JIT_TRANS_IDENTICAL)
                                || !(spec.flags & JIT_TRANS_SIMPLE_LUT))) ? TRUE : FALSE;
            if (is_mut && (mark_sp > 0 || fe_stk_has_container(stk, is_stacked ? (sp - 1) : sp))) {
                return FALSE;
            }

            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;

            if (is_stacked) {
                if (sp < 1 || stk[sp - 1].type != JT_SV) {
                    return FALSE;
                }
                target_val = stk[--sp].val_id;
            }
            else if (op->op_targ == 0) {
                if (!fe->fn->iter_is_defgv || fe->iter_elem_var < 0
                    || cur_vals[fe->iter_elem_var] < 0
                    || fe->fn->insns[cur_vals[fe->iter_elem_var]].type != JT_SV) {
                    return FALSE;
                }
                target_val = cur_vals[fe->iter_elem_var];
            }
            else {
                I32 v_idx = fe_find_var(fe, op->op_targ);
                if (v_idx < 0 || cur_vals[v_idx] < 0
                    || fe->fn->insns[cur_vals[v_idx]].type != JT_SV) {
                    return FALSE;
                }
                target_val = cur_vals[v_idx];
            }

            if (!is_r && (spec.flags & JIT_TRANS_WANT_COUNT)
                && mark_sp == 0 && op->op_next
                && (op->op_next->op_type == OP_UNSTACK
                    || op->op_next->op_type == OP_NEXTSTATE)) {
                spec.flags &= ~JIT_TRANS_WANT_COUNT;
            }
            spec_idx = fe->fn->num_trans_specs++;
            fe->fn->trans_specs[spec_idx] = spec;

            res_type = is_r ? JT_SV
                            : ((spec.flags & JIT_TRANS_WANT_COUNT) ? JT_I64 : JT_VOID);
            res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_TRANS, res_type,
                                 target_val, JIT_VAL_NONE);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].imm_u32 = spec_idx;
            fe->fn->insns[res_id].snap_id = snap_id;

            if (res_type != JT_VOID) {
                if (sp >= JIT_MAX_STACK_LIVE) return FALSE;
                stk[sp].val_id      = res_id;
                stk[sp].type        = res_type;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
            }
            op = op->op_next;
            break;
        }

        case OP_SUBST: {
            bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
            bool is_mut;
            JitSubstSpec spec;
            I32 snap_id, target_val, repl_val, res_id;
            U16 spec_idx;
            JitType res_type;

            if (fe->fn->num_subst_specs >= JIT_MAX_SUBST_SPECS
                || !jit_analyze_subst_op(aTHX_ op, &spec)) {
                return FALSE;
            }
            is_mut = !(spec.flags & JIT_SUBST_NONDESTRUCT);
            if (is_mut && (mark_sp > 0 || fe_stk_has_container(stk, is_stacked ? (sp - 2) : (sp - 1)))) {
                return FALSE;
            }

            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;

            if (sp < 1 || stk[sp - 1].type != JT_SV) {
                return FALSE;
            }
            repl_val = stk[--sp].val_id;

            if (is_stacked) {
                if (sp < 1 || stk[sp - 1].type != JT_SV) {
                    return FALSE;
                }
                target_val = stk[--sp].val_id;
            }
            else if (op->op_targ == 0) {
                if (!fe->fn->iter_is_defgv || fe->iter_elem_var < 0
                    || cur_vals[fe->iter_elem_var] < 0
                    || fe->fn->insns[cur_vals[fe->iter_elem_var]].type != JT_SV) {
                    return FALSE;
                }
                target_val = cur_vals[fe->iter_elem_var];
            }
            else {
                I32 v_idx = fe_find_var(fe, op->op_targ);
                if (v_idx < 0 || cur_vals[v_idx] < 0
                    || fe->fn->insns[cur_vals[v_idx]].type != JT_SV) {
                    return FALSE;
                }
                target_val = cur_vals[v_idx];
            }

            spec_idx = fe->fn->num_subst_specs++;
            fe->fn->subst_specs[spec_idx] = spec;
            fe->fn->has_regex_match       = TRUE;

            if (spec.ret_mode == JIT_SUBST_RET_VOID) {
                res_type = JT_VOID;
            }
            else if (spec.ret_mode == JIT_SUBST_RET_BOOL) {
                res_type = JT_BOOL;
            }
            else {
                res_type = JT_SV;
            }

            res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SUBST, res_type,
                                 target_val, repl_val);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].imm_u32 = spec_idx;
            fe->fn->insns[res_id].snap_id = snap_id;

            if (res_type != JT_VOID) {
                if (sp >= JIT_MAX_STACK_LIVE) return FALSE;
                stk[sp].val_id      = res_id;
                stk[sp].type        = res_type;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
            }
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
                U8 unbox_nv_mode = 0;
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
                    if (lhs.type == JT_F64 || rhs.type == JT_F64) {
                        ut = JT_F64;
                        unbox_nv_mode = 0; /* guard |iv| <= 2^53 against exact NV */
                    }
                    else if (small_const) {
                        ut = JT_F64;
                        unbox_nv_mode = 2; /* any IV vs |c|<=2^50 is exact in double */
                    }
                }
                if (lhs.type == JT_SV) {
                    lhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                             (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                             ut, lhs.val_id, JIT_VAL_NONE);
                    if (lhs.val_id < 0) return FALSE;
                    fe->fn->insns[lhs.val_id].snap_id = u_snap;
                    if (ut == JT_F64) fe->fn->insns[lhs.val_id].imm_u8 = unbox_nv_mode;
                    lhs.type = ut;
                }
                if (rhs.type == JT_SV) {
                    rhs.val_id = jit_ir_emit(fe->fn, bb_id,
                                             (ut == JT_F64) ? JIR_UNBOX_NV : JIR_UNBOX_IV,
                                             ut, rhs.val_id, JIT_VAL_NONE);
                    if (rhs.val_id < 0) return FALSE;
                    fe->fn->insns[rhs.val_id].snap_id = u_snap;
                    if (ut == JT_F64) fe->fn->insns[rhs.val_id].imm_u8 = unbox_nv_mode;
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
            if (t == OP_LENGTH && (op->op_private & OPpTRUEBOOL)) {
                I32 z = jit_ir_emit_const_i64(fe->fn, bb_id, 0);
                if (z < 0) return FALSE;
                res_id = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, JCMP_NE, res_id, z);
                if (res_id < 0) return FALSE;
                stk[sp - 1].val_id = res_id;
                stk[sp - 1].type   = JT_BOOL;
            }
            else {
                stk[sp - 1].val_id = res_id;
                stk[sp - 1].type   = JT_I64;
            }
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_INDEX: {
            int argc = fe_listop_argc(op);
            I32 snap_id, res_id, off_id = JIT_VAL_NONE;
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
            if (op->op_private & OPpTRUEBOOL) {
                I32 z = jit_ir_emit_const_i64(fe->fn, bb_id, 0);
                JitCmpOp cmp = (op->op_private & OPpINDEX_BOOLNEG) ? JCMP_LT : JCMP_GE;
                if (z < 0) return FALSE;
                res_id = jit_ir_emit_cmp(fe->fn, bb_id, JIR_CMP_I64, cmp, res_id, z);
                if (res_id < 0) return FALSE;
                stk[sp].val_id = res_id;
                stk[sp].type   = JT_BOOL;
            }
            else {
                stk[sp].val_id = res_id;
                stk[sp].type   = JT_I64;
            }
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
            if (mark_sp > 0 || sp < 2 || stk[sp - 1].type != JT_SV
                || fe_stk_has_container(stk, sp - 2)) return FALSE;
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
            U8 nargs, a;
            bool is_targmy  = (op->op_private & OPpTARGET_MY) ? TRUE : FALSE;
            bool is_stacked = (op->op_flags & OPf_STACKED) ? TRUE : FALSE;
            bool is_append  = (op->op_private & OPpMULTICONCAT_APPEND) ? TRUE : FALSE;
            bool is_padtmp  = FALSE;
            int arg_base, npop;
            I32 v_idx = -1, dst_val = JIT_VAL_NONE, snap_id, mc_id;
            if (!aux) return FALSE;
            nargs = (U8)aux[PERL_MULTICONCAT_IX_NARGS].ssize;
            npop  = (int)nargs + (is_stacked ? 1 : 0);
            if (nargs > JIT_MC_MAX_ARGS || sp < npop) {
                return FALSE;
            }
            arg_base = sp - npop;
            if (is_targmy || is_stacked) {
                if (mark_sp > 0 || fe_stk_has_container(stk, sp - npop)) return FALSE;
            }
            if (is_targmy) {
                v_idx = fe_find_var(fe, op->op_targ);
                if (v_idx < 0 || fe->fn->vars[v_idx].loop_type != JT_SV) {
                    return FALSE;
                }
                if (fe->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL) {
                    if (is_append) {
                        if (cur_vals[v_idx] < 0) return FALSE;
                        dst_val = cur_vals[v_idx];
                    }
                    else {
                        if (fe->loop_local_sv[v_idx] < 0) return FALSE;
                        dst_val = fe->loop_local_sv[v_idx];
                    }
                }
                else {
                    if (cur_vals[v_idx] < 0) return FALSE;
                    dst_val = cur_vals[v_idx];
                }
            }
            else if (is_stacked) {
                /* For stacked OP_MULTICONCAT: APPEND pushes dst FIRST (stk[sp - npop]),
                 * while plain assign pushes args first and dst LAST (stk[sp - 1]) (P1-4). */
                int dst_idx = is_append ? (sp - npop) : (sp - 1);
                if (!stk[dst_idx].is_sv_lval || stk[dst_idx].type != JT_SV) {
                    return FALSE;
                }
                dst_val = stk[dst_idx].val_id;
                if (is_append) {
                    arg_base = sp - npop + 1;
                }
            }
            else {
                if (op->op_targ == 0) return FALSE;
                is_padtmp = TRUE;
            }
            for (a = 0; a < nargs; a++) {
                JitType at = stk[arg_base + a].type;
                if (at != JT_SV && at != JT_I64) return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            if (!is_padtmp && nargs == 1
                && stk[arg_base].type == JT_SV
                && is_append
                && aux[PERL_MULTICONCAT_IX_LENGTHS].ssize <= 0
                && aux[PERL_MULTICONCAT_IX_LENGTHS + 1].ssize <= 0) {
                mc_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_APPEND_SV, JT_VOID,
                                    dst_val, stk[arg_base].val_id);
                if (mc_id < 0) return FALSE;
            }
            else {
                U16 site_idx;
                JitMcSite *ms;
                if (fe->fn->num_mc_sites >= JIT_MAX_MC_SITES) {
                    return FALSE;
                }
                site_idx = fe->fn->num_mc_sites++;
                ms = &fe->fn->mc_sites[site_idx];
                memset(ms, 0, sizeof(*ms));
                ms->nargs      = nargs;
                ms->is_padtmp  = is_padtmp ? 1 : 0;
                ms->targ_padix = is_padtmp ? op->op_targ : 0;
                for (a = 0; a < nargs; a++) {
                    ms->arg_vals[a]  = stk[arg_base + a].val_id;
                    ms->arg_types[a] = (U8)stk[arg_base + a].type;
                }
                mc_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_MULTICONCAT,
                                    is_padtmp ? JT_SV : JT_VOID,
                                    dst_val, JIT_VAL_NONE);
                if (mc_id < 0) return FALSE;
                fe->fn->insns[mc_id].imm_ptr = (void *)op;
                fe->fn->insns[mc_id].imm_u32 = site_idx;
                fe->fn->insns[mc_id].imm_u8  = nargs;
            }
            fe->fn->insns[mc_id].snap_id = snap_id;
            sp -= npop;
            if (is_targmy && (fe->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL)) {
                cur_vals[v_idx] = dst_val;
            }
            if ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                stk[sp].val_id      = is_padtmp ? mc_id : dst_val;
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
            if ((op->op_flags & OPf_REF)
                || (op->op_flags & OPf_WANT) == OPf_WANT_LIST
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

        case OP_PADHV: {
            I32 c_v = fe_find_var(fe, op->op_targ);
            if (sp >= JIT_MAX_STACK_LIVE || c_v < 0 || cur_vals[c_v] < 0) {
                return FALSE;
            }
            stk[sp].val_id      = cur_vals[c_v];
            stk[sp].type        = JT_HV;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_POP:
        case OP_SHIFT: {
            bool want_val = ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) ? TRUE : FALSE;
            I32 snap_id, ps_id;
            if (mark_sp > 0 || sp < 1 || stk[sp - 1].type != JT_AV
                || fe_stk_has_container(stk, sp - 1)) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            ps_id = jit_ir_emit(fe->fn, bb_id,
                                (t == OP_SHIFT) ? JIR_AV_SHIFT : JIR_AV_POP,
                                want_val ? JT_SV : JT_VOID,
                                stk[sp - 1].val_id, JIT_VAL_NONE);
            if (ps_id < 0) return FALSE;
            fe->fn->insns[ps_id].imm_u8  = want_val ? 1 : 0;
            fe->fn->insns[ps_id].snap_id = snap_id;
            if (want_val) {
                stk[sp - 1].val_id      = ps_id;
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

        case OP_UC:
        case OP_LC: {
            I32 snap_id, res_id;
            if (sp < 1 || stk[sp - 1].type != JT_SV || op->op_targ == 0) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            res_id = jit_ir_emit(fe->fn, bb_id,
                                 (t == OP_UC) ? JIR_SV_UC : JIR_SV_LC,
                                 JT_SV, stk[sp - 1].val_id, JIT_VAL_NONE);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].imm_u32 = (U32)op->op_targ;
            fe->fn->insns[res_id].snap_id = snap_id;
            stk[sp - 1].val_id      = res_id;
            stk[sp - 1].type        = JT_SV;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_SUBSTR:
        case OP_SUBSTR_LEFT: {
            int argc = fe_listop_argc(op);
            I32 snap_id, off_id, len_id = JIT_VAL_NONE, res_id;
            if (t == OP_SUBSTR_LEFT) {
                if (argc != 2 || sp < 2 || stk[sp - 2].type != JT_SV || op->op_targ == 0) {
                    return FALSE;
                }
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                off_id = jit_ir_emit_const_i64(fe->fn, bb_id, 0);
                if (off_id < 0) return FALSE;
                if (stk[sp - 1].type == JT_I64) {
                    len_id = stk[sp - 1].val_id;
                }
                else if (stk[sp - 1].type == JT_SV) {
                    len_id = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV, JT_I64,
                                         stk[sp - 1].val_id, JIT_VAL_NONE);
                    if (len_id < 0) return FALSE;
                    fe->fn->insns[len_id].snap_id = snap_id;
                }
                else {
                    return FALSE;
                }
            }
            else {
                if ((argc != 2 && argc != 3) || sp < argc
                    || stk[sp - argc].type != JT_SV || op->op_targ == 0) {
                    return FALSE;
                }
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                if (stk[sp - argc + 1].type == JT_I64) {
                    off_id = stk[sp - argc + 1].val_id;
                }
                else if (stk[sp - argc + 1].type == JT_SV) {
                    off_id = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV, JT_I64,
                                         stk[sp - argc + 1].val_id, JIT_VAL_NONE);
                    if (off_id < 0) return FALSE;
                    fe->fn->insns[off_id].snap_id = snap_id;
                }
                else {
                    return FALSE;
                }
                if (argc == 3) {
                    if (stk[sp - 1].type == JT_I64) {
                        len_id = stk[sp - 1].val_id;
                    }
                    else if (stk[sp - 1].type == JT_SV) {
                        len_id = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV, JT_I64,
                                             stk[sp - 1].val_id, JIT_VAL_NONE);
                        if (len_id < 0) return FALSE;
                        fe->fn->insns[len_id].snap_id = snap_id;
                    }
                    else {
                        return FALSE;
                    }
                }
            }
            /* Fuse `$dst = substr($src, $off, $len)` directly into $dst when safe */
            if (mark_sp == 0 && !fe_stk_has_container(stk, sp - argc)
                && op->op_next && op->op_next->op_type == OP_PADSV_STORE
                && !(op->op_next->op_private & OPpLVAL_INTRO)
                && fe_find_bmap(fe, op->op_next) < 0) {
                OP *st_op = op->op_next;
                I32 v_idx = fe_find_var(fe, st_op->op_targ);
                if (v_idx >= 0 && fe->fn->vars[v_idx].loop_type == JT_SV
                    && !(fe->fn->vars[v_idx].flags & JIT_VAR_LOOP_LOCAL)
                    && cur_vals[v_idx] >= 0) {
                    res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SUBSTR, JT_SV,
                                         stk[sp - argc].val_id, off_id);
                    if (res_id < 0) return FALSE;
                    fe->fn->insns[res_id].op3     = len_id;
                    fe->fn->insns[res_id].imm_u8  = 2;
                    fe->fn->insns[res_id].imm_ptr = (fe->fn->vars[v_idx].flags & JIT_VAR_EXTERNAL_SV)
                                                    ? (void *)fe->fn->vars[v_idx].ext_sv : NULL;
                    fe->fn->insns[res_id].imm_u32 = (fe->fn->vars[v_idx].flags & JIT_VAR_EXTERNAL_SV)
                                                    ? 0 : (U32)fe->fn->vars[v_idx].padix;
                    fe->fn->insns[res_id].snap_id = snap_id;
                    sp -= argc;
                    if ((st_op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) {
                        stk[sp].val_id      = cur_vals[v_idx];
                        stk[sp].type        = JT_SV;
                        stk[sp].is_pad_lval = FALSE;
                        stk[sp].is_sv_lval  = FALSE;
                        stk[sp].padix       = 0;
                        sp++;
                    }
                    op = st_op->op_next;
                    break;
                }
            }
            res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SUBSTR, JT_SV,
                                 stk[sp - argc].val_id, off_id);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].op3     = len_id;
            fe->fn->insns[res_id].imm_u32 = (U32)op->op_targ;
            fe->fn->insns[res_id].snap_id = snap_id;
            sp -= argc;
            stk[sp].val_id      = res_id;
            stk[sp].type        = JT_SV;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_RV2AV: {
            I32 snap_id, av_id, len_id;
            bool is_push_av = (mark_sp > 0 && marks[mark_sp - 1].push_rv2av_op == op);
            bool is_ref = (is_push_av || (op->op_flags & OPf_REF)
                           || (op->op_flags & OPf_WANT) == OPf_WANT_LIST) ? TRUE : FALSE;
            if (sp < 1 || stk[sp - 1].type != JT_SV) return FALSE;
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            av_id = jit_ir_emit(fe->fn, bb_id, JIR_RV_TO_AV, JT_AV,
                                stk[sp - 1].val_id, JIT_VAL_NONE);
            if (av_id < 0) return FALSE;
            fe->fn->insns[av_id].snap_id = snap_id;
            if (is_ref) {
                if (is_push_av || (op->op_flags & OPf_MOD)) {
                    fe->fn->insns[av_id].imm_u8 = 2;
                }
                stk[sp - 1].val_id      = av_id;
                stk[sp - 1].type        = JT_AV;
                stk[sp - 1].is_pad_lval = FALSE;
                stk[sp - 1].is_sv_lval  = FALSE;
                stk[sp - 1].padix       = 0;
                op = op->op_next;
                break;
            }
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

        case OP_RV2HV: {
            I32 snap_id, hv_id;
            if (sp < 1 || stk[sp - 1].type != JT_SV) return FALSE;
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            hv_id = jit_ir_emit(fe->fn, bb_id, JIR_RV_TO_HV, JT_HV,
                                stk[sp - 1].val_id, JIT_VAL_NONE);
            if (hv_id < 0) return FALSE;
            fe->fn->insns[hv_id].snap_id = snap_id;
            stk[sp - 1].val_id      = hv_id;
            stk[sp - 1].type        = JT_HV;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_AELEM: {
            I32 snap_id, idx_id, res_id;
            if (sp < 2 || stk[sp - 2].type != JT_AV) return FALSE;
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            if (stk[sp - 1].type == JT_I64) {
                idx_id = stk[sp - 1].val_id;
            }
            else if (stk[sp - 1].type == JT_SV) {
                idx_id = jit_ir_emit(fe->fn, bb_id, JIR_UNBOX_IV, JT_I64,
                                     stk[sp - 1].val_id, JIT_VAL_NONE);
                if (idx_id < 0) return FALSE;
                fe->fn->insns[idx_id].snap_id = snap_id;
            }
            else {
                return FALSE;
            }
            res_id = jit_ir_emit(fe->fn, bb_id, JIR_AV_FETCH, JT_SV,
                                 stk[sp - 2].val_id, idx_id);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].snap_id = snap_id;
            sp--;
            stk[sp - 1].val_id      = res_id;
            stk[sp - 1].type        = JT_SV;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_HELEM: {
            I32 snap_id, res_id;
            if (sp < 2 || stk[sp - 2].type != JT_HV || stk[sp - 1].type != JT_SV) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            res_id = jit_ir_emit(fe->fn, bb_id, JIR_HV_FETCH_DYN, JT_SV,
                                 stk[sp - 2].val_id, stk[sp - 1].val_id);
            if (res_id < 0) return FALSE;
            fe->fn->insns[res_id].imm_u32 = JIT_DYN_KEY_RUNTIME;
            fe->fn->insns[res_id].snap_id = snap_id;
            sp--;
            stk[sp - 1].val_id      = res_id;
            stk[sp - 1].type        = JT_SV;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_EXISTS: {
            I32 snap_id, ex_id;
            if (sp < 2 || stk[sp - 2].type != JT_HV || stk[sp - 1].type != JT_SV) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            ex_id = jit_ir_emit(fe->fn, bb_id, JIR_HV_EXISTS_DYN, JT_BOOL,
                                stk[sp - 2].val_id, stk[sp - 1].val_id);
            if (ex_id < 0) return FALSE;
            fe->fn->insns[ex_id].imm_u32 = JIT_DYN_KEY_RUNTIME;
            fe->fn->insns[ex_id].snap_id = snap_id;
            sp--;
            stk[sp - 1].val_id      = ex_id;
            stk[sp - 1].type        = JT_BOOL;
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
            bool is_bool = (op->op_private & OPpTRUEBOOL) ? TRUE : FALSE;
            if (sp < 1) return FALSE;
            if (is_bool) {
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
                stk[sp - 1].val_id = res_id;
                stk[sp - 1].type   = JT_BOOL;
            }
            else {
                if (op->op_targ == 0) return FALSE;
                if (stk[sp - 1].type == JT_SV) {
                    I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                                cur_vals, stk, sp, -1);
                    if (snap_id < 0) return FALSE;
                    res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_REF_STR, JT_SV,
                                         stk[sp - 1].val_id, JIT_VAL_NONE);
                    if (res_id < 0) return FALSE;
                    fe->fn->insns[res_id].imm_u32 = (U32)op->op_targ;
                    fe->fn->insns[res_id].snap_id = snap_id;
                }
                else {
                    res_id = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV,
                                         JIT_VAL_NONE, JIT_VAL_NONE);
                    if (res_id < 0) return FALSE;
                    fe->fn->insns[res_id].imm_ptr = (void *)&PL_sv_no;
                }
                stk[sp - 1].val_id = res_id;
                stk[sp - 1].type   = JT_SV;
            }
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_ISA: {
            I32 res_id;
            if (sp < 2) return FALSE;
            if (stk[sp - 2].type != JT_SV) {
                res_id = jit_ir_emit_const_bool(fe->fn, bb_id, FALSE);
                if (res_id < 0) return FALSE;
            }
            else {
                I32 snap_id;
                bool is_const_cls = FALSE;
                if (stk[sp - 1].type != JT_SV) return FALSE;
                snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                        cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                if (stk[sp - 1].val_id >= 0
                    && fe->fn->insns[stk[sp - 1].val_id].op == JIR_CONST_SV) {
                    SV *csv = (SV *)fe->fn->insns[stk[sp - 1].val_id].imm_ptr;
                    if (csv && SvPOK(csv) && !SvGMAGICAL(csv)) {
                        is_const_cls = TRUE;
                    }
                }
                res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_ISA, JT_BOOL,
                                     stk[sp - 2].val_id, stk[sp - 1].val_id);
                if (res_id < 0) return FALSE;
                fe->fn->insns[res_id].imm_u8  = is_const_cls ? 1 : 0;
                fe->fn->insns[res_id].snap_id = snap_id;
            }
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

        case OP_BLESSED:
        case OP_REFTYPE: {
            I32 res_id;
            JitIrOp jop;
            if (sp < 1) return FALSE;
            /* M22: fuse defined(blessed($x)) -> JIR_SV_IS_BLESSED (0 allocs, 0 C calls) */
            if (t == OP_BLESSED && op->op_next && op->op_next->op_type == OP_DEFINED
                && fe_find_bmap(fe, op->op_next) < 0) {
                if (stk[sp - 1].type == JT_SV) {
                    I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                                cur_vals, stk, sp, -1);
                    if (snap_id < 0) return FALSE;
                    res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_IS_BLESSED, JT_BOOL,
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
                op = op->op_next->op_next;
                break;
            }
            /* M22: fuse reftype($x) eq/ne 'HASH'|'ARRAY'|... -> JIR_SV_REFTYPE_EQ */
            if (t == OP_REFTYPE && stk[sp - 1].type == JT_SV
                && op->op_next && op->op_next->op_type == OP_CONST
                && op->op_next->op_next
                && (op->op_next->op_next->op_type == OP_SEQ
                    || op->op_next->op_next->op_type == OP_SNE)
                && fe_find_bmap(fe, op->op_next) < 0
                && fe_find_bmap(fe, op->op_next->op_next) < 0) {
                U32 target_svt = 0;
                if (jit_classify_reftype_const(aTHX_ cSVOPx_sv(op->op_next), &target_svt)) {
                    OP *cmp_op = op->op_next->op_next;
                    I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                                cur_vals, stk, sp, -1);
                    if (snap_id < 0) return FALSE;
                    res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_REFTYPE_EQ, JT_BOOL,
                                         stk[sp - 1].val_id, JIT_VAL_NONE);
                    if (res_id < 0) return FALSE;
                    fe->fn->insns[res_id].imm_u32 = target_svt;
                    fe->fn->insns[res_id].imm_u8  = (cmp_op->op_type == OP_SNE) ? 1 : 0;
                    fe->fn->insns[res_id].imm_ptr = (void *)cur_cop;
                    fe->fn->insns[res_id].snap_id = snap_id;
                    stk[sp - 1].val_id      = res_id;
                    stk[sp - 1].type        = JT_BOOL;
                    stk[sp - 1].is_pad_lval = FALSE;
                    stk[sp - 1].is_sv_lval  = FALSE;
                    stk[sp - 1].padix       = 0;
                    op = cmp_op->op_next;
                    break;
                }
            }
            jop = (t == OP_BLESSED) ? JIR_SV_BLESSED : JIR_SV_REFTYPE;
            if (stk[sp - 1].type == JT_SV) {
                I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                            cur_vals, stk, sp, -1);
                if (snap_id < 0) return FALSE;
                res_id = jit_ir_emit(fe->fn, bb_id, jop, JT_SV,
                                     stk[sp - 1].val_id, JIT_VAL_NONE);
                if (res_id < 0) return FALSE;
                fe->fn->insns[res_id].imm_u32 = (t == OP_REFTYPE) ? (U32)op->op_targ : 0;
                fe->fn->insns[res_id].snap_id = snap_id;
            }
            else {
                res_id = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV,
                                     JIT_VAL_NONE, JIT_VAL_NONE);
                if (res_id < 0) return FALSE;
                fe->fn->insns[res_id].imm_ptr = (void *)&PL_sv_undef;
            }
            stk[sp - 1].val_id      = res_id;
            stk[sp - 1].type        = JT_SV;
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_DOR: {
            OP *rhs = cLOGOPx(op)->op_other;
            if (sp < 1 || !rhs || rhs->op_next != op->op_next) {
                return FALSE;
            }
            if (stk[sp - 1].type == JT_SV) {
                I32 snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                            cur_vals, stk, sp, -1);
                I32 res_id = JIT_VAL_NONE;
                JitType res_t = JT_SV;
                if (snap_id < 0) return FALSE;
                if (rhs->op_type == OP_CONST) {
                    SV *csv = cSVOPx_sv(rhs);
                    I32 csv_id;
                    if (!csv) return FALSE;
                    csv_id = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV,
                                         JIT_VAL_NONE, JIT_VAL_NONE);
                    if (csv_id < 0) return FALSE;
                    fe->fn->insns[csv_id].imm_ptr = (void *)csv;
                    res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SELECT_DEFINED, JT_SV,
                                         stk[sp - 1].val_id, csv_id);
                    res_t = JT_SV;
                }
                else if (rhs->op_type == OP_GVSV) {
                    GV *gv = cGVOPx_gv(rhs);
                    I32 paren = 0;
                    if (fe->fn->iter_is_defgv && fe->iter_elem_var >= 0 && gv == PL_defgv) {
                        if (cur_vals[fe->iter_elem_var] < 0) return FALSE;
                        res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SELECT_DEFINED, JT_SV,
                                             stk[sp - 1].val_id, cur_vals[fe->iter_elem_var]);
                        res_t = JT_SV;
                    }
                    else if (jit_classify_capture_gv(aTHX_ gv, &paren)) {
                        I32 cid = jit_ir_emit(fe->fn, bb_id, JIR_RX_CAPTURE, JT_SV,
                                              JIT_VAL_NONE, JIT_VAL_NONE);
                        if (cid < 0) return FALSE;
                        fe->fn->insns[cid].imm_ptr = (void *)gv;
                        fe->fn->insns[cid].imm_u32 = (U32)paren;
                        res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SELECT_DEFINED, JT_SV,
                                             stk[sp - 1].val_id, cid);
                        res_t = JT_SV;
                    }
                    else {
                        return FALSE;
                    }
                }
                else if (rhs->op_type == OP_PADSV) {
                    I32 rv = fe_find_var(fe, rhs->op_targ);
                    JitType rt;
                    if (rv < 0 || cur_vals[rv] < 0) return FALSE;
                    rt = fe->fn->insns[cur_vals[rv]].type;
                    if (rt == JT_SV) {
                        res_id = jit_ir_emit(fe->fn, bb_id, JIR_SV_SELECT_DEFINED, JT_SV,
                                             stk[sp - 1].val_id, cur_vals[rv]);
                        res_t = JT_SV;
                    }
                    else if (rt == JT_I64) {
                        res_id = jit_ir_emit(fe->fn, bb_id, JIR_SELECT_DEFINED_IV, JT_I64,
                                             stk[sp - 1].val_id, cur_vals[rv]);
                        res_t = JT_I64;
                    }
                    else if (rt == JT_F64) {
                        res_id = jit_ir_emit(fe->fn, bb_id, JIR_SELECT_DEFINED_NV, JT_F64,
                                             stk[sp - 1].val_id, cur_vals[rv]);
                        res_t = JT_F64;
                    }
                    else {
                        return FALSE;
                    }
                }
                else {
                    return FALSE;
                }
                if (res_id < 0) return FALSE;
                fe->fn->insns[res_id].snap_id = snap_id;
                stk[sp - 1].val_id = res_id;
                stk[sp - 1].type   = res_t;
            }
            stk[sp - 1].is_pad_lval = FALSE;
            stk[sp - 1].is_sv_lval  = FALSE;
            stk[sp - 1].padix       = 0;
            op = op->op_next;
            break;
        }

        case OP_PADRANGE: {
            FeInlineCall *ic = fe_find_inline_call_by_pushmark(fe, op);
            U8 cnt = (U8)(op->op_private & OPpPADRANGE_COUNTMASK);
            I32 psnap;
            if (mark_sp >= JIT_MAX_MARK_DEPTH) {
                return FALSE;
            }
            if (ic) {
                U8 k;
                if (sp + (int)cnt > JIT_MAX_STACK_LIVE) {
                    return FALSE;
                }
                psnap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                      cur_vals, stk, sp, -1);
                if (psnap < 0) return FALSE;
                marks[mark_sp].snap_id       = psnap;
                marks[mark_sp].stk_base      = sp;
                marks[mark_sp].ic            = ic;
                marks[mark_sp].push_op       = NULL;
                marks[mark_sp].push_rv2av_op = NULL;
                marks[mark_sp].return_op     = NULL;
                marks[mark_sp].anon_op       = NULL;
                mark_sp++;
                fe->open_mark_snap = marks[0].snap_id;
                for (k = 0; k < cnt; k++) {
                    I32 vk = fe_find_var(fe, op->op_targ + k);
                    if (vk < 0 || cur_vals[vk] < 0) {
                        return FALSE;
                    }
                    stk[sp].val_id      = cur_vals[vk];
                    stk[sp].type        = fe->fn->insns[cur_vals[vk]].type;
                    stk[sp].is_pad_lval = FALSE;
                    stk[sp].is_sv_lval  = FALSE;
                    stk[sp].padix       = op->op_targ + k;
                    sp++;
                }
                op = op->op_next;
                break;
            }
            {
                I32 v0 = fe_find_var(fe, op->op_targ);
                I32 v1 = fe_find_var(fe, op->op_targ + 1);
                if (sp + 2 > JIT_MAX_STACK_LIVE || v0 < 0 || v1 < 0
                    || cur_vals[v0] < 0 || cur_vals[v1] < 0) {
                    return FALSE;
                }
                psnap = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                      cur_vals, stk, sp, -1);
                if (psnap < 0) return FALSE;
                marks[mark_sp].snap_id       = psnap;
                marks[mark_sp].stk_base      = sp;
                marks[mark_sp].ic            = NULL;
                marks[mark_sp].push_op       = op->op_next;
                marks[mark_sp].push_rv2av_op = NULL;
                marks[mark_sp].return_op     = NULL;
                marks[mark_sp].anon_op       = NULL;
                mark_sp++;
                fe->open_mark_snap = marks[0].snap_id;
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
        }

        case OP_ANONHASH:
        case OP_ANONLIST:
        case OP_JOIN:
        case OP_SPRINTF: {
            FeMarkFrame mf;
            int nitems, k;
            U16 site_idx;
            JitAnonSite *as;
            I32 aid;
            JitIrOp emit_op;
            if (mark_sp <= 0 || marks[mark_sp - 1].anon_op != op
                || fe->fn->num_anon_sites >= JIT_MAX_ANON_SITES) {
                return FALSE;
            }
            mf = marks[--mark_sp];
            nitems = sp - mf.stk_base;
            if (nitems < 0 || nitems > JIT_ANON_MAX_ITEMS
                || (t == OP_ANONHASH && (nitems & 1))
                || ((t == OP_JOIN || t == OP_SPRINTF) && nitems < 1)) {
                return FALSE;
            }
            site_idx = fe->fn->num_anon_sites++;
            as = &fe->fn->anon_sites[site_idx];
            memset(as, 0, sizeof(*as));
            as->is_hash = (t == OP_ANONHASH) ? 1
                        : ((t == OP_JOIN) ? 2 : ((t == OP_SPRINTF) ? 3 : 0));
            as->nitems     = (U8)nitems;
            as->targ_padix = (t == OP_JOIN || t == OP_SPRINTF) ? op->op_targ : 0;
            for (k = 0; k < nitems; k++) {
                OpStackEntry e = stk[mf.stk_base + k];
                if (t == OP_JOIN && k > 0 && e.type == JT_AV) {
                    as->item_vals[k]  = e.val_id;
                    as->item_types[k] = (U8)JT_AV;
                    continue;
                }
                if (e.type != JT_I64 && e.type != JT_F64
                    && e.type != JT_BOOL && e.type != JT_SV) {
                    return FALSE;
                }
                as->item_vals[k]  = e.val_id;
                as->item_types[k] = (U8)e.type;
                if (t == OP_ANONHASH && (k & 1) == 0
                    && e.type == JT_SV && e.val_id >= 0
                    && fe->fn->insns[e.val_id].op == JIR_CONST_SV) {
                    SV *ksv = (SV *)fe->fn->insns[e.val_id].imm_ptr;
                    if (ksv && SvPOK(ksv) && !SvGMAGICAL(ksv)) {
                        as->const_keys[k / 2] = ksv;
                        as->item_vals[k]      = JIT_VAL_NONE;
                    }
                }
            }
            sp = mf.stk_base;
            emit_op = (t == OP_ANONHASH) ? JIR_ANONHASH
                    : ((t == OP_ANONLIST) ? JIR_ANONLIST
                       : ((t == OP_JOIN) ? JIR_SV_JOIN : JIR_SV_SPRINTF));
            aid = jit_ir_emit(fe->fn, bb_id, emit_op, JT_SV,
                              JIT_VAL_NONE, JIT_VAL_NONE);
            if (aid < 0) return FALSE;
            fe->fn->insns[aid].imm_u32 = site_idx;
            fe->fn->insns[aid].snap_id = (mark_sp > 0) ? marks[0].snap_id : mf.snap_id;
            if (fe->fn->insns[aid].snap_id < 0) return FALSE;
            fe->open_mark_snap = (mark_sp > 0) ? marks[0].snap_id : -1;
            if (sp >= JIT_MAX_STACK_LIVE) return FALSE;
            stk[sp].val_id      = aid;
            stk[sp].type        = JT_SV;
            stk[sp].is_pad_lval = FALSE;
            stk[sp].is_sv_lval  = FALSE;
            stk[sp].padix       = 0;
            sp++;
            op = op->op_next;
            break;
        }

        case OP_BLESS: {
            I32 snap_id, bid;
            HV *hint_stash = NULL;
            if (sp < 2 || stk[sp - 2].type != JT_SV || stk[sp - 1].type != JT_SV
                || fe_stk_has_container(stk, sp - 2)) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE,
                                    cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            if (stk[sp - 1].val_id >= 0
                && fe->fn->insns[stk[sp - 1].val_id].op == JIR_CONST_SV) {
                SV *csv = (SV *)fe->fn->insns[stk[sp - 1].val_id].imm_ptr;
                if (csv && SvPOK(csv)) {
                    hint_stash = gv_stashsv(csv, 0);
                }
            }
            bid = jit_ir_emit(fe->fn, bb_id, JIR_BLESS, JT_SV,
                              stk[sp - 2].val_id, stk[sp - 1].val_id);
            if (bid < 0) return FALSE;
            fe->fn->insns[bid].snap_id = snap_id;
            fe->fn->insns[bid].imm_ptr = (void *)hint_stash;
            sp -= 2;
            if ((op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
                stk[sp].val_id      = bid;
                stk[sp].type        = JT_SV;
                stk[sp].is_pad_lval = FALSE;
                stk[sp].is_sv_lval  = FALSE;
                stk[sp].padix       = 0;
                sp++;
            }
            op = op->op_next;
            break;
        }

        case OP_PUSH: {
            FeMarkFrame mf;
            I32 push_id;
            JitType vt;
            JitIrOp pop_ir;
            if (mark_sp != 1) return FALSE;
            mf = marks[--mark_sp];
            fe->open_mark_snap = -1;
            if (mf.push_op != op || mf.snap_id < 0 || sp != mf.stk_base + 2
                || stk[sp - 2].type != JT_AV
                || fe_stk_has_container(stk, sp - 2)) {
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
            JitIrOp st_op;
            if (mark_sp > 0 || sp < 1 || c_v < 0 || cur_vals[c_v] < 0
                || fe_stk_has_container(stk, sp - 1)) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE, cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            rhs   = stk[sp - 1].val_id;
            rhs_t = stk[sp - 1].type;
            if (rhs_t == JT_I64)      st_op = JIR_AV_STORE_IV;
            else if (rhs_t == JT_F64) st_op = JIR_AV_STORE_NV;
            else if (rhs_t == JT_SV)  st_op = JIR_AV_STORE_SV;
            else return FALSE;
            idx_val = jit_ir_emit_const_i64(fe->fn, bb_id, (I64)(I8)op->op_private);
            if (idx_val < 0) return FALSE;
            st_id = jit_ir_emit(fe->fn, bb_id, st_op, JT_VOID, cur_vals[c_v], idx_val);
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
            if (!fe_decode_multideref(aTHX_ op, &plan)) {
                return FALSE;
            }
            if ((plan.is_mod || plan.is_delete) && fe_stk_has_container(stk, sp)) {
                return FALSE;
            }
            if (!(plan.is_delete && (op->op_flags & OPf_WANT) == OPf_WANT_VOID)
                && sp >= JIT_MAX_STACK_LIVE) {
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
            if ((is_direct_store || plan.is_delete) && mark_sp > 0) {
                return FALSE;
            }
            snap_id = fe_build_snap(fe, op, cur_cop, bdepth, FALSE, cur_vals, stk, sp, -1);
            if (snap_id < 0) return FALSE;
            fetch_steps = (is_direct_store || plan.is_exists || plan.is_delete)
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
                        if (kv < 0 || cur_vals[kv] < 0
                            || fe->fn->insns[cur_vals[kv]].type != JT_SV) return FALSE;
                        if (fe->fn->vars[kv].flags & (JIT_VAR_LOOP_ITER | JIT_VAR_LOOP_LOCAL | JIT_VAR_WRITTEN)) {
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
                    if (kv < 0 || cur_vals[kv] < 0
                        || fe->fn->insns[cur_vals[kv]].type != JT_SV) return FALSE;
                    if (fe->fn->vars[kv].flags & (JIT_VAR_LOOP_ITER | JIT_VAR_LOOP_LOCAL | JIT_VAR_WRITTEN)) {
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
            if (plan.is_delete) {
                const MderefStep *st = &plan.steps[plan.num_steps - 1];
                I32 container_val = JIT_VAL_NONE;
                bool want_val = ((op->op_flags & OPf_WANT) == OPf_WANT_SCALAR) ? TRUE : FALSE;
                I32 del_id;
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
                    del_id = jit_ir_emit(fe->fn, bb_id, JIR_HV_DELETE_CONST,
                                         want_val ? JT_SV : JT_VOID,
                                         container_val, JIT_VAL_NONE);
                    if (del_id < 0) return FALSE;
                    fe->fn->insns[del_id].imm_ptr = (void *)st->key_sv;
                }
                else {
                    I32 kv = fe_find_var(fe, st->idx_padix);
                    U32 dk_u32;
                    if (kv < 0 || cur_vals[kv] < 0
                        || fe->fn->insns[cur_vals[kv]].type != JT_SV) return FALSE;
                    if (fe->fn->vars[kv].flags & (JIT_VAR_LOOP_ITER | JIT_VAR_LOOP_LOCAL | JIT_VAR_WRITTEN)) {
                        dk_u32 = JIT_DYN_KEY_RUNTIME;
                    }
                    else {
                        I32 dk_slot = fe_add_dyn_key_var(fe, (U16)kv);
                        if (dk_slot < 0) return FALSE;
                        dk_u32 = (U32)dk_slot;
                    }
                    del_id = jit_ir_emit(fe->fn, bb_id, JIR_HV_DELETE_DYN,
                                         want_val ? JT_SV : JT_VOID,
                                         container_val, cur_vals[kv]);
                    if (del_id < 0) return FALSE;
                    fe->fn->insns[del_id].imm_u32 = dk_u32;
                }
                fe->fn->insns[del_id].imm_u8  = want_val ? 1 : 0;
                fe->fn->insns[del_id].snap_id = snap_id;
                if (want_val) {
                    stk[sp].val_id      = del_id;
                    stk[sp].type        = JT_SV;
                    stk[sp].is_pad_lval = FALSE;
                    stk[sp].is_sv_lval  = FALSE;
                    stk[sp].padix       = 0;
                    sp++;
                }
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
                if (rhs_t != JT_I64 && rhs_t != JT_F64 && rhs_t != JT_SV) {
                    return FALSE;
                }
                if (is_hv) {
                    if (st->is_const_idx) {
                        JitIrOp st_op = (rhs_t == JT_F64) ? JIR_HV_STORE_CONST_NV
                                      : ((rhs_t == JT_SV) ? JIR_HV_STORE_CONST_SV
                                                          : JIR_HV_STORE_CONST_IV);
                        st_id = jit_ir_emit(fe->fn, bb_id, st_op, JT_VOID, container_val, rhs);
                        if (st_id < 0) return FALSE;
                        fe->fn->insns[st_id].imm_ptr = (void *)st->key_sv;
                    }
                    else {
                        I32 kv = fe_find_var(fe, st->idx_padix);
                        U32 dk_u32;
                        JitIrOp st_op = (rhs_t == JT_F64) ? JIR_HV_STORE_DYN_NV
                                      : ((rhs_t == JT_SV) ? JIR_HV_STORE_DYN_SV
                                                          : JIR_HV_STORE_DYN_IV);
                        if (kv < 0 || cur_vals[kv] < 0
                            || fe->fn->insns[cur_vals[kv]].type != JT_SV) return FALSE;
                        if (fe->fn->vars[kv].flags & (JIT_VAR_LOOP_ITER | JIT_VAR_LOOP_LOCAL | JIT_VAR_WRITTEN)) {
                            dk_u32 = JIT_DYN_KEY_RUNTIME;
                        }
                        else {
                            I32 dk_slot = fe_add_dyn_key_var(fe, (U16)kv);
                            if (dk_slot < 0) return FALSE;
                            dk_u32 = (U32)dk_slot;
                        }
                        st_id = jit_ir_emit(fe->fn, bb_id, st_op, JT_VOID,
                                            container_val, cur_vals[kv]);
                        if (st_id < 0) return FALSE;
                        fe->fn->insns[st_id].op3     = rhs;
                        fe->fn->insns[st_id].imm_u32 = dk_u32;
                    }
                }
                else {
                    I32 idx_val = JIT_VAL_NONE;
                    JitIrOp st_op = (rhs_t == JT_F64) ? JIR_AV_STORE_NV
                                  : ((rhs_t == JT_SV) ? JIR_AV_STORE_SV
                                                      : JIR_AV_STORE_IV);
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
                    st_id = jit_ir_emit(fe->fn, bb_id, st_op, JT_VOID, container_val, idx_val);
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
            OP *leaf_join = NULL;
            I32 b_oth = fe_find_bmap(fe, oth);
            I32 b_nxt = fe_find_bmap(fe, nxt);
            bool oth_cold = (b_oth < 0 && fe_is_cold_exit(fe, oth));
            bool nxt_cold = (b_nxt < 0 && fe_is_cold_exit(fe, nxt));
            U16 oth_bb, nxt_bb, t_bb, f_bb;

            /* Inline leaf-select ternary (e.g. inside call args or push): cond ? a : b */
            if (t == OP_COND_EXPR && b_oth < 0 && !oth_cold
                && fe_is_leaf_select_cond(fe, op, &leaf_join)) {
                OP *arms[2];
                I32 avals[2];
                JitType atypes[2];
                int a;
                JitType rt;
                JitIrOp sop;
                I32 sel_id;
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
                arms[0] = oth;
                arms[1] = nxt;
                for (a = 0; a < 2; a++) {
                    if (arms[a]->op_type == OP_CONST) {
                        I64 iv = 0;
                        double nv = 0.0;
                        if (!fe_const_type(aTHX_ arms[a], &atypes[a], &iv, &nv)) return FALSE;
                        if (atypes[a] == JT_I64)      avals[a] = jit_ir_emit_const_i64(fe->fn, bb_id, iv);
                        else if (atypes[a] == JT_F64) avals[a] = jit_ir_emit_const_f64(fe->fn, bb_id, nv);
                        else {
                            avals[a] = jit_ir_emit(fe->fn, bb_id, JIR_CONST_SV, JT_SV,
                                                   JIT_VAL_NONE, JIT_VAL_NONE);
                            if (avals[a] >= 0) fe->fn->insns[avals[a]].imm_ptr = (void *)cSVOPx_sv(arms[a]);
                        }
                        if (avals[a] < 0) return FALSE;
                    }
                    else if (arms[a]->op_type == OP_PADSV) {
                        I32 vi = fe_find_var(fe, arms[a]->op_targ);
                        if (vi < 0 || cur_vals[vi] < 0) return FALSE;
                        avals[a]  = cur_vals[vi];
                        atypes[a] = fe->fn->insns[cur_vals[vi]].type;
                    }
                    else if (arms[a]->op_type == OP_GVSV) {
                        if (fe->iter_elem_var < 0 || cur_vals[fe->iter_elem_var] < 0) return FALSE;
                        avals[a]  = cur_vals[fe->iter_elem_var];
                        atypes[a] = fe->fn->insns[cur_vals[fe->iter_elem_var]].type;
                    }
                    else {
                        return FALSE;
                    }
                }
                if (atypes[0] == JT_I64 && atypes[1] == JT_I64) {
                    rt = JT_I64; sop = JIR_SELECT_I64;
                }
                else if ((atypes[0] == JT_F64 || atypes[1] == JT_F64)
                         && (atypes[0] == JT_I64 || atypes[0] == JT_F64)
                         && (atypes[1] == JT_I64 || atypes[1] == JT_F64)) {
                    avals[0] = fe_ensure_f64(fe, bb_id, avals[0], &atypes[0]);
                    avals[1] = fe_ensure_f64(fe, bb_id, avals[1], &atypes[1]);
                    rt = JT_F64; sop = JIR_SELECT_F64;
                }
                else if (atypes[0] == JT_SV && atypes[1] == JT_SV) {
                    rt = JT_SV; sop = JIR_SELECT_SV;
                }
                else {
                    return FALSE;
                }
                sel_id = jit_ir_emit(fe->fn, bb_id, sop, rt, bval, avals[0]);
                if (sel_id < 0) return FALSE;
                fe->fn->insns[sel_id].op3 = avals[1];
                stk[sp - 1].val_id      = sel_id;
                stk[sp - 1].type        = rt;
                stk[sp - 1].is_pad_lval = FALSE;
                stk[sp - 1].is_sv_lval  = FALSE;
                stk[sp - 1].padix       = 0;
                op = leaf_join;
                break;
            }

            if (sp != 1 || (!oth_cold && b_oth < 0)) return FALSE;
            if ((oth_cold || nxt_cold) && mark_sp > 0) return FALSE;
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

            if (oth_cold) {
                I32 cbb = jit_ir_new_block(fe->fn, FALSE);
                I32 csnap = fe_build_snap(fe, oth, cur_cop, bdepth, FALSE,
                                          cur_vals, NULL, 0, -1);
                if (cbb < 0 || csnap < 0) return FALSE;
                fe->fn->snaps[csnap].deopt_reason = JIT_DEOPT_COLD_BRANCH;
                if (!jit_ir_emit_deopt_cold(fe->fn, (U16)cbb, csnap)) return FALSE;
                oth_bb = (U16)cbb;
            }
            else {
                oth_bb = fe->bmap[b_oth].bb_id;
            }

            if (nxt_cold) {
                I32 cbb = jit_ir_new_block(fe->fn, FALSE);
                I32 csnap = fe_build_snap(fe, nxt, cur_cop, bdepth, FALSE,
                                          cur_vals, NULL, 0, -1);
                if (cbb < 0 || csnap < 0) return FALSE;
                fe->fn->snaps[csnap].deopt_reason = JIT_DEOPT_COLD_BRANCH;
                if (!jit_ir_emit_deopt_cold(fe->fn, (U16)cbb, csnap)) return FALSE;
                nxt_bb = (U16)cbb;
            }
            else {
                nxt_bb = (b_nxt >= 0) ? fe->bmap[b_nxt].bb_id : fe->exit_bb;
            }

            if (t == OP_AND || t == OP_COND_EXPR) {
                t_bb = oth_bb;
                f_bb = nxt_bb;
            }
            else {
                t_bb = nxt_bb;
                f_bb = oth_bb;
            }

            if (!oth_cold && oth_bb != fe->exit_bb) {
                fe->in_cop[oth_bb]    = cur_cop;
                fe->in_bdepth[oth_bb] = bdepth;
            }
            if (!nxt_cold && nxt_bb != fe->exit_bb) {
                fe->in_cop[nxt_bb]    = cur_cop;
                fe->in_bdepth[nxt_bb] = bdepth;
                if ((t == OP_AND || t == OP_OR) && nxt
                    && (nxt->op_type == OP_AND || nxt->op_type == OP_OR
                        || nxt->op_type == OP_COND_EXPR || nxt->op_type == OP_NOT)) {
                    fe->has_in_stack_bool[nxt_bb] = TRUE;
                    fe->out_stack_bool[bb_id]     = (t == OP_OR)
                                                    ? fe->const_true_val : fe->const_false_val;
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
            if (fe->fn->has_regex_match && bdepth > 0) {
                I32 cp = jit_ir_emit(fe->fn, bb_id, JIR_CURPM_POP, JT_VOID,
                                     JIT_VAL_NONE, JIT_VAL_NONE);
                if (cp < 0) return FALSE;
                fe->fn->insns[cp].imm_u8 = 0;
            }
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

        case OP_RETURN: {
            FeMarkFrame mf;
            U16 site_idx, vi;
            JitType rt;
            if (mark_sp != 1 || marks[0].return_op != op
                || sp != marks[0].stk_base + 1 || marks[0].stk_base != 0
                || fe->fn->num_ret_sites >= JIT_MAX_RET_SITES) {
                return FALSE;
            }
            mf = marks[--mark_sp];
            fe->open_mark_snap = -1;
            (void)mf;
            rt = stk[sp - 1].type;
            if (rt != JT_I64 && rt != JT_F64 && rt != JT_SV) {
                return FALSE;
            }
            site_idx = fe->fn->num_ret_sites++;
            for (vi = 0; vi < JIT_MAX_VARS; vi++) {
                fe->fn->ret_sites[site_idx].var_vals[vi] = cur_vals[vi];
            }
            if (!jit_ir_emit_ret_sub(fe->fn, bb_id, rt, stk[sp - 1].val_id, site_idx)) {
                return FALSE;
            }
            sp--;
            terminated = TRUE;
            break;
        }

        default:
            return FALSE;
        }
    }

    fe->open_mark_snap = -1;
    if (!terminated || mark_sp != 0) {
        return FALSE;
    }

    for (v = 0; v < JIT_MAX_VARS; v++) {
        fe->out_vals[bb_id][v] = cur_vals[v];
        if (orig_bb_id != bb_id) {
            fe->out_vals[orig_bb_id][v] = cur_vals[v];
        }
    }
    fe->block_done[orig_bb_id] = TRUE;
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
        if (op == fe->leaveloop || op == fe->exit_op
            || op->op_type == OP_LAST || op->op_type == OP_RETURN) {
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
        if (op->op_type == OP_COND_EXPR) {
            OP *join = NULL;
            if (!fe_has_op(fe, cLOGOPx(op)->op_other)
                && fe_is_leaf_select_cond(fe, op, &join)) {
                op = join;
                continue;
            }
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
        fe.in_stack_bool[i]  = JIT_VAL_NONE;
        fe.out_stack_bool[i] = JIT_VAL_NONE;
        fe.in_stack_val[i]   = JIT_VAL_NONE;
        fe.out_stack_val[i]  = JIT_VAL_NONE;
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
        if (op->op_type == OP_COND_EXPR
            && !fe_has_op(&fe, cLOGOPx(op)->op_other)
            && fe_is_leaf_select_cond(&fe, op, NULL)) {
            continue;
        }
        if (op->op_type == OP_AND || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
            OP *oth = cLOGOPx(op)->op_other;
            OP *nxt = op->op_next;
            if (oth && oth != fe.leaveloop && oth != fe.exit_op && !fe_is_cold_exit(&fe, oth)) {
                if (fe_add_leader(&fe, oth, FALSE) < 0) return FALSE;
            }
            if (nxt && nxt != fe.leaveloop && nxt != fe.exit_op && !fe_is_cold_exit(&fe, nxt)) {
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
                OP *join = NULL;
                if (op->op_type == OP_COND_EXPR
                    && !fe_has_op(&fe, cLOGOPx(op)->op_other)
                    && fe_is_leaf_select_cond(&fe, op, &join)) {
                    t1 = join;
                }
                else {
                    t1 = op->op_next;
                    if (op->op_type == OP_AND || op->op_type == OP_OR || op->op_type == OP_COND_EXPR) {
                        t2 = cLOGOPx(op)->op_other;
                    }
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

    /* Compute RPO order of body blocks before type inference */
    memset(vis, 0, sizeof(vis));
    if (!fe_dfs_rpo(&fe, fe.header_bb, vis, rpo_rev, &rpo_cnt)) {
        return FALSE;
    }
    if (!fe_infer_types(aTHX_ &fe, rpo_rev, rpo_cnt)) {
        return fe_reject(&fe, "infer", "infer_failed", fe.entry_op);
    }
    for (i = 0; i < fe.num_inline_calls; i++) {
        if (fe.inline_calls[i].is_perl_call) {
            fe.has_perl_call = TRUE;
            break;
        }
    }
    for (i = 0; i < fe.num_ops; i++) {
        if (fe.ops[i]->op_type == OP_MATCH || fe.ops[i]->op_type == OP_REGCOMP
            || fe.ops[i]->op_type == OP_SUBST) {
            fn->has_regex_match = TRUE;
        }
        else if (fe.ops[i]->op_type == OP_GVSV
                 && jit_classify_capture_gv(aTHX_ cGVOPx_gv(fe.ops[i]), NULL)) {
            fe.has_rx_capture = TRUE;
        }
        else if (fe.ops[i]->op_type == OP_DOR) {
            OP *rhs = cLOGOPx(fe.ops[i])->op_other;
            if (rhs && rhs->op_type == OP_GVSV
                && jit_classify_capture_gv(aTHX_ cGVOPx_gv(rhs), NULL)) {
                fe.has_rx_capture = TRUE;
            }
        }
    }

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
    for (v = 0; v < JIT_MAX_VARS; v++) {
        fe.loop_local_sv[v] = JIT_VAL_NONE;
    }
    for (v = 0; v < fn->num_vars; v++) {
        JitVarInfo *vi = &fn->vars[v];
        if (vi->flags & JIT_VAR_LOOP_LOCAL) {
            if (vi->loop_type == JT_SV) {
                I32 ev = jit_ir_emit(fn, fe.preheader_bb, JIR_ENTRY_VAR, JT_SV,
                                     JIT_VAL_NONE, JIT_VAL_NONE);
                if (ev < 0) return FALSE;
                fn->insns[ev].imm_i64 = (I64)v;
                fe.loop_local_sv[v]   = ev;
            }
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
                if (op == fe.leaveloop || op == fe.exit_op
                    || op->op_type == OP_LAST || op->op_type == OP_RETURN) {
                    break;
                }
                if (op->op_type == OP_NEXT) {
                    if (fe.continue_op == fe.cond_start) n_back++;
                    break;
                }
                if (op->op_type == OP_ITER) {
                    break;
                }
                if (op->op_type == OP_COND_EXPR) {
                    OP *join = NULL;
                    if (!fe_has_op(&fe, cLOGOPx(op)->op_other)
                        && fe_is_leaf_select_cond(&fe, op, &join)) {
                        op = join;
                        continue;
                    }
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
            if ((vi->flags & (JIT_VAR_WRITTEN | JIT_VAR_LOOP_ITER))
                || (fe.has_perl_call && (vi->loop_type == JT_I64 || vi->loop_type == JT_F64))) {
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
                    if (bb->num_preds == 1) {
                        I32 sb = fe.out_stack_bool[bb->preds[0]];
                        if (sb < 0) return FALSE;
                        fe.in_stack_bool[bb_id] = sb;
                    }
                    else {
                        I32 sb_phi = jit_ir_emit_phi(fn, bb_id, JT_BOOL, bb->num_preds);
                        U16 p;
                        if (sb_phi < 0) return FALSE;
                        for (p = 0; p < bb->num_preds; p++) {
                            I32 sb = fe.out_stack_bool[bb->preds[p]];
                            if (sb < 0) return FALSE;
                            jit_ir_phi_set_arg(fn, sb_phi, p, bb->preds[p], sb);
                        }
                        fe.in_stack_bool[bb_id] = sb_phi;
                    }
                }
                else if (fe.has_in_stack_val[bb_id]) {
                    JitType vt = (JitType)fe.out_stack_val_type[bb->preds[0]];
                    if (vt == JT_VOID) return FALSE;
                    if (bb->num_preds == 1) {
                        I32 sv = fe.out_stack_val[bb->preds[0]];
                        if (sv < 0) return FALSE;
                        fe.in_stack_val[bb_id]      = sv;
                        fe.in_stack_val_type[bb_id] = (U8)vt;
                    }
                    else {
                        I32 sv_phi;
                        U16 p;
                        for (p = 0; p < bb->num_preds; p++) {
                            if (fe.out_stack_val[bb->preds[p]] < 0
                                || (JitType)fe.out_stack_val_type[bb->preds[p]] != vt) {
                                return FALSE;
                            }
                        }
                        sv_phi = jit_ir_emit_phi(fn, bb_id, vt, bb->num_preds);
                        if (sv_phi < 0) return FALSE;
                        for (p = 0; p < bb->num_preds; p++) {
                            jit_ir_phi_set_arg(fn, sv_phi, p, bb->preds[p],
                                               fe.out_stack_val[bb->preds[p]]);
                        }
                        fe.in_stack_val[bb_id]      = sv_phi;
                        fe.in_stack_val_type[bb_id] = (U8)vt;
                    }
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
