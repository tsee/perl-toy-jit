#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "jit_ir.h"

void
jit_ir_init(JitFunc *fn)
{
    U16 i;
    memset(fn, 0, sizeof(*fn));
    fn->cap_insns    = 64;
    fn->insns        = (JitIns *)calloc(fn->cap_insns, sizeof(JitIns));
    fn->cap_phi_args = 64;
    fn->phi_args     = (JitPhiArg *)calloc(fn->cap_phi_args, sizeof(JitPhiArg));
    fn->cap_snaps    = 16;
    fn->snaps        = (JitSnapSpec *)calloc(fn->cap_snaps, sizeof(JitSnapSpec));
    for (i = 0; i < JIT_MAX_VARS; i++) {
        fn->exit_vals[i] = JIT_VAL_NONE;
    }
}

void
jit_ir_free(JitFunc *fn)
{
    if (!fn) {
        return;
    }
    free(fn->insns);
    free(fn->phi_args);
    free(fn->snaps);
    memset(fn, 0, sizeof(*fn));
}

I32
jit_ir_new_block(JitFunc *fn, bool is_loop_header)
{
    JitBlock *bb;
    if (!fn || fn->num_blocks >= JIT_MAX_BLOCKS) {
        return -1;
    }
    bb = &fn->blocks[fn->num_blocks];
    memset(bb, 0, sizeof(*bb));
    bb->id             = fn->num_blocks;
    bb->is_loop_header = is_loop_header ? 1 : 0;
    bb->first_ins      = -1;
    bb->last_ins       = -1;
    fn->num_blocks++;
    return (I32)bb->id;
}

bool
jit_ir_add_pred(JitFunc *fn, U16 bb_id, U16 pred_bb)
{
    JitBlock *bb;
    U16 i;
    if (!fn || bb_id >= fn->num_blocks || pred_bb >= fn->num_blocks) {
        return FALSE;
    }
    bb = &fn->blocks[bb_id];
    for (i = 0; i < bb->num_preds; i++) {
        if (bb->preds[i] == pred_bb) {
            return TRUE;
        }
    }
    if (bb->num_preds >= JIT_MAX_PREDS) {
        return FALSE;
    }
    bb->preds[bb->num_preds++] = pred_bb;
    return TRUE;
}

static bool
jit_ir_ensure_insn_cap(JitFunc *fn)
{
    JitIns *new_buf;
    U32 new_cap;
    if (!fn->insns) {
        return FALSE;
    }
    if (fn->num_insns >= JIT_MAX_INSNS) {
        return FALSE;
    }
    if (fn->num_insns < fn->cap_insns) {
        return TRUE;
    }
    new_cap = fn->cap_insns * 2;
    if (new_cap > JIT_MAX_INSNS) {
        new_cap = JIT_MAX_INSNS;
    }
    new_buf = (JitIns *)realloc(fn->insns, (size_t)new_cap * sizeof(JitIns));
    if (!new_buf) {
        return FALSE;
    }
    fn->insns     = new_buf;
    fn->cap_insns = new_cap;
    return TRUE;
}

I32
jit_ir_emit(JitFunc *fn, U16 bb_id, JitIrOp op, JitType type, I32 op1, I32 op2)
{
    JitBlock *bb;
    JitIns *ins;
    I32 id;

    if (!fn || bb_id >= fn->num_blocks || !jit_ir_ensure_insn_cap(fn)) {
        return -1;
    }
    id  = (I32)fn->num_insns++;
    ins = &fn->insns[id];
    memset(ins, 0, sizeof(*ins));
    ins->id            = (U16)id;
    ins->bb_id         = bb_id;
    ins->op            = op;
    ins->type          = type;
    ins->op1           = op1;
    ins->op2           = op2;
    ins->op3           = JIT_VAL_NONE;
    ins->snap_id       = -1;
    ins->next_in_block = -1;

    bb = &fn->blocks[bb_id];
    if (bb->last_ins >= 0) {
        fn->insns[bb->last_ins].next_in_block = id;
    } else {
        bb->first_ins = id;
    }
    bb->last_ins = id;
    return id;
}

I32
jit_ir_emit_const_i64(JitFunc *fn, U16 bb_id, I64 val)
{
    I32 id = jit_ir_emit(fn, bb_id, JIR_CONST_I64, JT_I64, JIT_VAL_NONE, JIT_VAL_NONE);
    if (id >= 0) {
        fn->insns[id].imm_i64 = val;
    }
    return id;
}

I32
jit_ir_emit_const_f64(JitFunc *fn, U16 bb_id, double val)
{
    I32 id = jit_ir_emit(fn, bb_id, JIR_CONST_F64, JT_F64, JIT_VAL_NONE, JIT_VAL_NONE);
    if (id >= 0) {
        fn->insns[id].imm_f64 = val;
    }
    return id;
}

I32
jit_ir_emit_const_bool(JitFunc *fn, U16 bb_id, bool val)
{
    I32 id = jit_ir_emit(fn, bb_id, JIR_CONST_BOOL, JT_BOOL, JIT_VAL_NONE, JIT_VAL_NONE);
    if (id >= 0) {
        fn->insns[id].imm_i64 = val ? 1 : 0;
    }
    return id;
}

I32
jit_ir_emit_cmp(JitFunc *fn, U16 bb_id, JitIrOp op, JitCmpOp cmp, I32 op1, I32 op2)
{
    I32 id = jit_ir_emit(fn, bb_id, op, JT_BOOL, op1, op2);
    if (id >= 0) {
        fn->insns[id].cmp_op = cmp;
    }
    return id;
}

I32
jit_ir_emit_phi(JitFunc *fn, U16 bb_id, JitType type, U16 num_preds)
{
    U32 start;
    U32 i;
    I32 id;

    if (!fn || !fn->phi_args) {
        return -1;
    }
    while (fn->num_phi_args + num_preds > fn->cap_phi_args) {
        U32 new_cap = fn->cap_phi_args * 2;
        JitPhiArg *new_buf = (JitPhiArg *)realloc(fn->phi_args, (size_t)new_cap * sizeof(JitPhiArg));
        if (!new_buf) {
            return -1;
        }
        fn->phi_args     = new_buf;
        fn->cap_phi_args = new_cap;
    }

    start = fn->num_phi_args;
    for (i = 0; i < num_preds; i++) {
        fn->phi_args[start + i].pred_bb = 0;
        fn->phi_args[start + i].val_id  = JIT_VAL_NONE;
    }
    fn->num_phi_args += num_preds;

    id = jit_ir_emit(fn, bb_id, JIR_PHI, type, JIT_VAL_NONE, JIT_VAL_NONE);
    if (id < 0) {
        return -1;
    }
    fn->insns[id].phi_start = start;
    fn->insns[id].phi_count = num_preds;
    return id;
}

bool
jit_ir_phi_set_arg(JitFunc *fn, I32 phi_id, U16 arg_idx, U16 pred_bb, I32 val_id)
{
    JitIns *ins;
    if (!fn || phi_id < 0 || (U32)phi_id >= fn->num_insns) {
        return FALSE;
    }
    ins = &fn->insns[phi_id];
    if (ins->op != JIR_PHI || arg_idx >= ins->phi_count) {
        return FALSE;
    }
    fn->phi_args[ins->phi_start + arg_idx].pred_bb = pred_bb;
    fn->phi_args[ins->phi_start + arg_idx].val_id  = val_id;
    return TRUE;
}

bool
jit_ir_emit_jmp(JitFunc *fn, U16 bb_id, U16 target_bb)
{
    JitBlock *bb;
    I32 id;
    if (!fn || bb_id >= fn->num_blocks || target_bb >= fn->num_blocks) {
        return FALSE;
    }
    id = jit_ir_emit(fn, bb_id, JIR_JMP, JT_VOID, JIT_VAL_NONE, JIT_VAL_NONE);
    if (id < 0) {
        return FALSE;
    }
    bb = &fn->blocks[bb_id];
    bb->num_succs = 1;
    bb->succ[0]   = target_bb;
    return jit_ir_add_pred(fn, target_bb, bb_id);
}

bool
jit_ir_emit_br(JitFunc *fn, U16 bb_id, I32 cond_id, U16 true_bb, U16 false_bb)
{
    JitBlock *bb;
    I32 id;
    if (!fn || bb_id >= fn->num_blocks || true_bb >= fn->num_blocks || false_bb >= fn->num_blocks) {
        return FALSE;
    }
    id = jit_ir_emit(fn, bb_id, JIR_BR, JT_VOID, cond_id, JIT_VAL_NONE);
    if (id < 0) {
        return FALSE;
    }
    bb = &fn->blocks[bb_id];
    bb->num_succs = 2;
    bb->succ[0]   = true_bb;
    bb->succ[1]   = false_bb;
    return jit_ir_add_pred(fn, true_bb, bb_id)
        && jit_ir_add_pred(fn, false_bb, bb_id);
}

bool
jit_ir_emit_ret_exit(JitFunc *fn, U16 bb_id)
{
    JitBlock *bb;
    I32 id;
    if (!fn || bb_id >= fn->num_blocks) {
        return FALSE;
    }
    id = jit_ir_emit(fn, bb_id, JIR_RET_EXIT, JT_VOID, JIT_VAL_NONE, JIT_VAL_NONE);
    if (id < 0) {
        return FALSE;
    }
    bb = &fn->blocks[bb_id];
    bb->num_succs = 0;
    return TRUE;
}

bool
jit_ir_emit_ret_sub(JitFunc *fn, U16 bb_id, JitType type, I32 val_id, U16 site_idx)
{
    JitBlock *bb;
    I32 id;
    if (!fn || bb_id >= fn->num_blocks || site_idx >= fn->num_ret_sites) {
        return FALSE;
    }
    id = jit_ir_emit(fn, bb_id, JIR_RET_SUB, type, val_id, JIT_VAL_NONE);
    if (id < 0) {
        return FALSE;
    }
    fn->insns[id].imm_u32 = site_idx;
    bb = &fn->blocks[bb_id];
    bb->num_succs = 0;
    return TRUE;
}

bool
jit_ir_emit_deopt_cold(JitFunc *fn, U16 bb_id, I32 snap_id)
{
    JitBlock *bb;
    I32 id;
    if (!fn || bb_id >= fn->num_blocks || snap_id < 0 || snap_id >= fn->num_snaps) {
        return FALSE;
    }
    id = jit_ir_emit(fn, bb_id, JIR_DEOPT_COLD, JT_VOID, JIT_VAL_NONE, JIT_VAL_NONE);
    if (id < 0) {
        return FALSE;
    }
    fn->insns[id].snap_id = snap_id;
    bb = &fn->blocks[bb_id];
    bb->num_succs = 0;
    return TRUE;
}

I32
jit_ir_add_snap(JitFunc *fn, const JitSnapSpec *spec)
{
    U16 id;
    if (!fn || !spec || !fn->snaps || fn->num_snaps >= JIT_MAX_SNAPS) {
        return -1;
    }
    if (fn->num_snaps >= fn->cap_snaps) {
        U16 new_cap = (U16)(fn->cap_snaps * 2);
        JitSnapSpec *new_buf;
        if (new_cap > JIT_MAX_SNAPS) {
            new_cap = JIT_MAX_SNAPS;
        }
        new_buf = (JitSnapSpec *)realloc(fn->snaps, (size_t)new_cap * sizeof(JitSnapSpec));
        if (!new_buf) {
            return -1;
        }
        fn->snaps     = new_buf;
        fn->cap_snaps = new_cap;
    }
    id = fn->num_snaps++;
    fn->snaps[id] = *spec;
    return (I32)id;
}

static bool
jit_ir_valid_val(const JitFunc *fn, I32 val_id, JitType expect)
{
    if (val_id < 0 || (U32)val_id >= fn->num_insns) {
        return FALSE;
    }
    if (expect != JT_VOID && fn->insns[val_id].type != expect) {
        return FALSE;
    }
    return TRUE;
}

bool
jit_ir_verify(const JitFunc *fn)
{
    U16 b_idx;
    if (!fn || fn->num_blocks == 0 || !fn->insns || !fn->snaps) {
        return FALSE;
    }
    for (b_idx = 0; b_idx < fn->num_blocks; b_idx++) {
        const JitBlock *bb = &fn->blocks[b_idx];
        I32 cur = bb->first_ins;
        I32 last_seen = -1;
        while (cur >= 0) {
            const JitIns *ins;
            if ((U32)cur >= fn->num_insns) {
                return FALSE;
            }
            ins = &fn->insns[cur];
            if (ins->bb_id != b_idx) {
                return FALSE;
            }
            switch (ins->op) {
            case JIR_NOP:
                break;
            case JIR_PHI: {
                U16 p;
                if (ins->phi_count != bb->num_preds) {
                    return FALSE;
                }
                for (p = 0; p < ins->phi_count; p++) {
                    const JitPhiArg *a = &fn->phi_args[ins->phi_start + p];
                    if (!jit_ir_valid_val(fn, a->val_id, ins->type)) {
                        return FALSE;
                    }
                }
                break;
            }
            case JIR_ADD_I64_OVF:
            case JIR_SUB_I64_OVF:
            case JIR_MUL_I64_OVF:
            case JIR_DIV_I64_GUARDED:
            case JIR_MOD_I64_GUARDED:
            case JIR_MOD_PERL_I64:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps) {
                    return FALSE;
                }
                /* fallthrough */
            case JIR_ADD_I64_WRAP:
            case JIR_SUB_I64_WRAP:
            case JIR_MUL_I64_WRAP:
                if (!jit_ir_valid_val(fn, ins->op1, JT_I64)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_BIT_AND_I64:
            case JIR_BIT_OR_I64:
            case JIR_BIT_XOR_I64:
                if (ins->imm_u8 == 0 && (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps)) {
                    return FALSE;
                }
                if (!jit_ir_valid_val(fn, ins->op1, JT_I64)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_SHL_I64:
            case JIR_SHR_I64:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_I64)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_SELECT_I64:
            case JIR_SELECT_F64:
            case JIR_SELECT_SV: {
                JitType st = (ins->op == JIR_SELECT_I64) ? JT_I64
                           : ((ins->op == JIR_SELECT_F64) ? JT_F64 : JT_SV);
                if (ins->type != st
                    || !jit_ir_valid_val(fn, ins->op1, JT_BOOL)
                    || !jit_ir_valid_val(fn, ins->op2, st)
                    || !jit_ir_valid_val(fn, ins->op3, st)) {
                    return FALSE;
                }
                break;
            }
            case JIR_ANONHASH:
            case JIR_ANONLIST:
            case JIR_SV_JOIN:
            case JIR_SV_SPRINTF: {
                const JitAnonSite *as;
                U8 ai;
                if (ins->type != JT_SV || ins->snap_id < 0
                    || ins->snap_id >= fn->num_snaps
                    || ins->imm_u32 >= fn->num_anon_sites) {
                    return FALSE;
                }
                as = &fn->anon_sites[ins->imm_u32];
                if (as->nitems > JIT_ANON_MAX_ITEMS) {
                    return FALSE;
                }
                if (ins->op == JIR_ANONHASH && (as->nitems & 1)) {
                    return FALSE;
                }
                if ((ins->op == JIR_SV_JOIN || ins->op == JIR_SV_SPRINTF)
                    && as->nitems < 1) {
                    return FALSE;
                }
                for (ai = 0; ai < as->nitems; ai++) {
                    if (ins->op == JIR_ANONHASH && ((ai & 1) == 0)
                        && as->const_keys[ai / 2] != NULL) {
                        continue;
                    }
                    if (ins->op == JIR_SV_JOIN && ai > 0
                        && (JitType)as->item_types[ai] == JT_AV) {
                        if (!jit_ir_valid_val(fn, as->item_vals[ai], JT_AV)) {
                            return FALSE;
                        }
                        continue;
                    }
                    if (!jit_ir_valid_val(fn, as->item_vals[ai], (JitType)as->item_types[ai])) {
                        return FALSE;
                    }
                }
                break;
            }
            case JIR_SV_MATCH_TOK:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || ins->imm_u32 >= fn->num_tok_rx_specs
                    || (ins->type != JT_BOOL && ins->type != JT_VOID)
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_MATCH_GENERAL:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !ins->imm_ptr
                    || (ins->type != JT_BOOL && ins->type != JT_VOID)
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                if ((ins->imm_u8 & 1)
                    && (!ins->imm_i64 || !jit_ir_valid_val(fn, ins->op2, JT_SV))) {
                    return FALSE;
                }
                break;
            case JIR_SV_POS_GET:
                if (ins->type != JT_SV || ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_POS_SET:
                if (ins->type != JT_VOID || ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, ins->imm_u8 ? JT_I64 : JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_RX_CAPTURE:
                if (ins->type != JT_SV || !ins->imm_ptr) {
                    return FALSE;
                }
                break;
            case JIR_BLESS:
                if (ins->type != JT_SV || ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_NEG_I64_OVF:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps) {
                    return FALSE;
                }
                /* fallthrough */
            case JIR_NEG_I64_WRAP:
            case JIR_BIT_NOT_I64:
            case JIR_I64_TO_F64:
                if (!jit_ir_valid_val(fn, ins->op1, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_DIV_F64_GUARDED:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps) {
                    return FALSE;
                }
                /* fallthrough */
            case JIR_ADD_F64:
            case JIR_SUB_F64:
            case JIR_MUL_F64:
                if (!jit_ir_valid_val(fn, ins->op1, JT_F64)
                    || !jit_ir_valid_val(fn, ins->op2, JT_F64)) {
                    return FALSE;
                }
                break;
            case JIR_NEG_F64:
                if (!jit_ir_valid_val(fn, ins->op1, JT_F64)) {
                    return FALSE;
                }
                break;
            case JIR_CMP_I64:
                if (!jit_ir_valid_val(fn, ins->op1, JT_I64)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_CMP_F64:
                if (!jit_ir_valid_val(fn, ins->op1, JT_F64)
                    || !jit_ir_valid_val(fn, ins->op2, JT_F64)) {
                    return FALSE;
                }
                break;
            case JIR_NOT_BOOL:
                if (!jit_ir_valid_val(fn, ins->op1, JT_BOOL)) {
                    return FALSE;
                }
                break;
            case JIR_CHECK_SIG:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps) {
                    return FALSE;
                }
                break;
            case JIR_ARY_AV:
            case JIR_ARY_BASE:
            case JIR_ARY_FILL:
            case JIR_LIST_BASE:
            case JIR_LIST_COUNT:
                break;
            case JIR_LOAD_ITER_ELEM:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_LOAD_LIST_ELEM:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_AV_LEN:
            case JIR_AV_FILL:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_AV)) {
                    return FALSE;
                }
                break;
            case JIR_HV_EXISTS_CONST:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !ins->imm_ptr
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)) {
                    return FALSE;
                }
                break;
            case JIR_HV_EXISTS_DYN:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_IS_REF:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_AV_PUSH_IV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_AV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_AV_PUSH_NV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_AV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_F64)) {
                    return FALSE;
                }
                break;
            case JIR_AV_PUSH_SV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_AV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_AV_STORE_SV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_AV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)
                    || !jit_ir_valid_val(fn, ins->op3, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_HV_STORE_CONST_SV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !ins->imm_ptr
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_HV_STORE_DYN_SV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op3, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_HV_DELETE_CONST:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !ins->imm_ptr
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)) {
                    return FALSE;
                }
                break;
            case JIR_HV_DELETE_DYN:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_RV_TO_HV:
            case JIR_RV_TO_AV:
            case JIR_UNBOX_IV:
            case JIR_UNBOX_NV:
            case JIR_SV_TRUTHY:
            case JIR_SV_DEFINED:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_HV_FETCH_CONST:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !ins->imm_ptr
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)) {
                    return FALSE;
                }
                break;
            case JIR_HV_FETCH_DYN:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_AV_FETCH:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_AV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_SV_STORE_IV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_SV_STORE_NV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_F64)) {
                    return FALSE;
                }
                break;
            case JIR_AV_STORE_IV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_AV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)
                    || !jit_ir_valid_val(fn, ins->op3, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_AV_STORE_NV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_AV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)
                    || !jit_ir_valid_val(fn, ins->op3, JT_F64)) {
                    return FALSE;
                }
                break;
            case JIR_HV_STORE_CONST_IV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !ins->imm_ptr
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_HV_STORE_CONST_NV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !ins->imm_ptr
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_F64)) {
                    return FALSE;
                }
                break;
            case JIR_HV_STORE_DYN_IV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op3, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_HV_STORE_DYN_NV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_HV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op3, JT_F64)) {
                    return FALSE;
                }
                break;
            case JIR_GUARD_OBJ_STASH:
            case JIR_OBJ_FIELD:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_CONST_SV:
                if (!ins->imm_ptr) {
                    return FALSE;
                }
                break;
            case JIR_SV_LENGTH:
            case JIR_SV_ORD:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_CMP_STR:
            case JIR_SV_STORE_SV:
            case JIR_SV_APPEND_SV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_INDEX:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                if (ins->op3 != JIT_VAL_NONE && !jit_ir_valid_val(fn, ins->op3, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_SV_MULTICONCAT: {
                U8 a;
                const JitMcSite *ms;
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !ins->imm_ptr || ins->imm_u32 >= fn->num_mc_sites) {
                    return FALSE;
                }
                ms = &fn->mc_sites[ins->imm_u32];
                if (ms->nargs > JIT_MC_MAX_ARGS) {
                    return FALSE;
                }
                if (!ms->is_padtmp && !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                if (ms->is_padtmp && ms->targ_padix == 0) {
                    return FALSE;
                }
                for (a = 0; a < ms->nargs; a++) {
                    JitType at = (JitType)ms->arg_types[a];
                    if ((at != JT_SV && at != JT_I64)
                        || !jit_ir_valid_val(fn, ms->arg_vals[a], at)) {
                        return FALSE;
                    }
                }
                break;
            }
            case JIR_SV_REF_STR:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || ins->imm_u32 == 0
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_ISA:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_BLESSED:
            case JIR_SV_REFTYPE:
            case JIR_SV_IS_BLESSED:
            case JIR_SV_REFTYPE_EQ:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_SELECT_DEFINED:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SELECT_DEFINED_IV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_SELECT_DEFINED_NV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_F64)) {
                    return FALSE;
                }
                break;
            case JIR_SV_UC:
            case JIR_SV_LC:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || ins->imm_u32 == 0
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_SUBSTR:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || (ins->imm_u32 == 0 && !ins->imm_ptr)
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_I64)) {
                    return FALSE;
                }
                if (ins->op3 != JIT_VAL_NONE && !jit_ir_valid_val(fn, ins->op3, JT_I64)) {
                    return FALSE;
                }
                break;
            case JIR_AV_POP:
            case JIR_AV_SHIFT:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_AV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_SET_UNDEF:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_MATCH_CCLASS:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || ins->imm_u32 >= fn->num_cclass_specs
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                if ((fn->cclass_specs[ins->imm_u32].flags & JIT_CCLASS_IS_DYN_QR)
                    && !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_TRANS:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || ins->imm_u32 >= fn->num_trans_specs
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_SV_SUBST:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || ins->imm_u32 >= fn->num_subst_specs
                    || !jit_ir_valid_val(fn, ins->op1, JT_SV)
                    || !jit_ir_valid_val(fn, ins->op2, JT_SV)) {
                    return FALSE;
                }
                break;
            case JIR_CALL_SUB_JIT: {
                const JitSubCallSite *sc;
                U8 ai;
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || ins->imm_u32 >= fn->num_sub_call_sites) {
                    return FALSE;
                }
                sc = &fn->sub_call_sites[ins->imm_u32];
                if (!sc->callee_reg || !sc->callee_reg->sub_inner_fn
                    || sc->actual_argc > JIT_SUB_CALL_MAX_ARGS) {
                    return FALSE;
                }
                for (ai = 0; ai < sc->actual_argc; ai++) {
                    if (!jit_ir_valid_val(fn, sc->arg_vals[ai], (JitType)sc->arg_types[ai])) {
                        return FALSE;
                    }
                }
                break;
            }
            case JIR_CALL_PERL: {
                const JitPerlCallSpec *pc;
                U8 ai;
                U16 si;
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || ins->imm_u32 >= fn->num_perl_call_sites) {
                    return FALSE;
                }
                pc = &fn->perl_call_sites[ins->imm_u32];
                if (!pc->dispatch_sv || pc->argc > JIT_PERL_CALL_MAX_ARGS) {
                    return FALSE;
                }
                if (pc->want_val == 2) {
                    if (ins->type != JT_VOID || !jit_ir_valid_val(fn, ins->op1, JT_AV)) {
                        return FALSE;
                    }
                }
                else if (ins->op1 != JIT_VAL_NONE) {
                    return FALSE;
                }
                for (ai = 0; ai < pc->argc; ai++) {
                    if (!jit_ir_valid_val(fn, pc->arg_vals[ai], (JitType)pc->arg_types[ai])) {
                        return FALSE;
                    }
                }
                for (si = 0; si < pc->num_spills; si++) {
                    U16 v = pc->spill_vars[si];
                    if (v >= fn->num_vars
                        || !jit_ir_valid_val(fn, pc->spill_vals[si], fn->vars[v].loop_type)) {
                        return FALSE;
                    }
                }
                break;
            }
            case JIR_RELOAD_IV:
            case JIR_RELOAD_NV:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || ins->imm_u32 >= fn->num_vars) {
                    return FALSE;
                }
                break;
            case JIR_CURPM_PUSH:
            case JIR_CURPM_POP:
                if (ins->imm_u8 >= 8) {
                    return FALSE;
                }
                break;
            case JIR_RET_SUB:
                if (ins->next_in_block >= 0
                    || ins->imm_u32 >= fn->num_ret_sites
                    || (ins->type != JT_I64 && ins->type != JT_F64 && ins->type != JT_SV)
                    || !jit_ir_valid_val(fn, ins->op1, ins->type)) {
                    return FALSE;
                }
                break;
            case JIR_DEOPT_COLD:
                if (ins->snap_id < 0 || ins->snap_id >= fn->num_snaps
                    || ins->next_in_block >= 0) {
                    return FALSE;
                }
                break;
            case JIR_BR:
                if (!jit_ir_valid_val(fn, ins->op1, JT_BOOL)) {
                    return FALSE;
                }
                /* fallthrough */
            case JIR_JMP:
            case JIR_RET_EXIT:
                if (ins->next_in_block >= 0) {
                    return FALSE;
                }
                break;
            default:
                break;
            }
            last_seen = cur;
            cur = ins->next_in_block;
        }
        if (last_seen < 0) {
            return FALSE;
        }
        {
            JitIrOp term = fn->insns[last_seen].op;
            if (term != JIR_JMP && term != JIR_BR
                && term != JIR_RET_EXIT && term != JIR_RET_SUB
                && term != JIR_DEOPT_COLD) {
                return FALSE;
            }
        }
    }
    return TRUE;
}

U8
jit_ir_op_effects(JitIrOp op)
{
    switch (op) {
    case JIR_DIV_I64_GUARDED:
    case JIR_MOD_I64_GUARDED:
    case JIR_DIV_F64_GUARDED:
    case JIR_ANONHASH:
    case JIR_ANONLIST:
        return JIT_EFF_MAY_CROAK;

    case JIR_BLESS:
        return JIT_EFF_MAY_CROAK | JIT_EFF_MAY_MUTATE_SV | JIT_EFF_MAY_MUTATE_CONT;

    case JIR_SV_STORE_IV:
    case JIR_SV_STORE_NV:
    case JIR_SV_STORE_SV:
    case JIR_SV_SET_UNDEF:
    case JIR_SV_APPEND_SV:
    case JIR_SV_MULTICONCAT:
    case JIR_SV_UC:
    case JIR_SV_LC:
    case JIR_SV_SUBSTR:
    case JIR_SV_REF_STR:
    case JIR_SV_MATCH_GENERAL:
    case JIR_SV_MATCH_TOK:
    case JIR_SV_POS_SET:
        return JIT_EFF_MAY_MUTATE_SV;

    case JIR_SV_ISA:
    case JIR_SV_IS_BLESSED:
    case JIR_SV_REFTYPE_EQ:
    case JIR_SV_BLESSED:
    case JIR_SV_REFTYPE:
    case JIR_SV_POS_GET:
    case JIR_RX_CAPTURE:
    case JIR_SV_JOIN:
    case JIR_SV_SPRINTF:
        return JIT_EFF_NONE;

    case JIR_SV_TRANS:
    case JIR_SV_SUBST:
        return JIT_EFF_MAY_CROAK | JIT_EFF_MAY_MUTATE_SV;

    case JIR_AV_STORE_IV:
    case JIR_AV_STORE_NV:
    case JIR_AV_STORE_SV:
    case JIR_HV_STORE_CONST_IV:
    case JIR_HV_STORE_CONST_NV:
    case JIR_HV_STORE_CONST_SV:
    case JIR_HV_STORE_DYN_IV:
    case JIR_HV_STORE_DYN_NV:
    case JIR_HV_STORE_DYN_SV:
        return JIT_EFF_MAY_MUTATE_SV | JIT_EFF_MAY_MUTATE_CONT;

    case JIR_HV_DELETE_CONST:
    case JIR_HV_DELETE_DYN:
    case JIR_AV_POP:
    case JIR_AV_SHIFT:
        return JIT_EFF_MAY_CROAK | JIT_EFF_MAY_MUTATE_SV | JIT_EFF_MAY_MUTATE_CONT;

    case JIR_CALL_PERL:
    case JIR_CALL_SUB_JIT:
        return JIT_EFF_MAY_REENTER;

    case JIR_LOAD_ITER_ELEM:
    case JIR_LOAD_LIST_ELEM:
    case JIR_HV_FETCH_CONST:
    case JIR_HV_FETCH_DYN:
    case JIR_AV_FETCH:
    case JIR_OBJ_FIELD:
        return JIT_EFF_PRODUCE_ALIAS_SV;

    default:
        return JIT_EFF_NONE;
    }
}

static const char *
jit_ir_op_name(JitIrOp op)
{
    switch (op) {
    case JIR_NOP:             return "nop";
    case JIR_CONST_I64:       return "const.i64";
    case JIR_CONST_F64:       return "const.f64";
    case JIR_CONST_BOOL:      return "const.bool";
    case JIR_ENTRY_VAR:       return "entry_var";
    case JIR_BOUND_LO:        return "bound_lo";
    case JIR_BOUND_HI:        return "bound_hi";
    case JIR_PHI:             return "phi";
    case JIR_ADD_I64_OVF:     return "add.i64.ovf";
    case JIR_SUB_I64_OVF:     return "sub.i64.ovf";
    case JIR_MUL_I64_OVF:     return "mul.i64.ovf";
    case JIR_NEG_I64_OVF:     return "neg.i64.ovf";
    case JIR_ADD_I64_WRAP:    return "add.i64.wrap";
    case JIR_SUB_I64_WRAP:    return "sub.i64.wrap";
    case JIR_MUL_I64_WRAP:    return "mul.i64.wrap";
    case JIR_NEG_I64_WRAP:    return "neg.i64.wrap";
    case JIR_DIV_I64_GUARDED: return "div.i64.guard";
    case JIR_MOD_I64_GUARDED: return "mod.i64.guard";
    case JIR_BIT_AND_I64:     return "bit_and.i64";
    case JIR_BIT_OR_I64:      return "bit_or.i64";
    case JIR_BIT_XOR_I64:     return "bit_xor.i64";
    case JIR_SHL_I64:         return "shl.i64";
    case JIR_SHR_I64:         return "shr.i64";
    case JIR_BIT_NOT_I64:     return "bit_not.i64";
    case JIR_ADD_F64:         return "add.f64";
    case JIR_SUB_F64:         return "sub.f64";
    case JIR_MUL_F64:         return "mul.f64";
    case JIR_DIV_F64_GUARDED: return "div.f64.guard";
    case JIR_NEG_F64:         return "neg.f64";
    case JIR_I64_TO_F64:      return "i64_to_f64";
    case JIR_CMP_I64:         return "cmp.i64";
    case JIR_CMP_F64:         return "cmp.f64";
    case JIR_NOT_BOOL:        return "not.bool";
    case JIR_CHECK_SIG:       return "check_sig";
    case JIR_ARY_AV:          return "ary_av";
    case JIR_ARY_BASE:        return "ary_base";
    case JIR_ARY_FILL:        return "ary_fill";
    case JIR_LOAD_ITER_ELEM:  return "load_iter_elem";
    case JIR_RV_TO_HV:        return "rv_to_hv";
    case JIR_RV_TO_AV:        return "rv_to_av";
    case JIR_HV_FETCH_CONST:  return "hv_fetch_const";
    case JIR_HV_FETCH_DYN:    return "hv_fetch_dyn";
    case JIR_AV_FETCH:        return "av_fetch";
    case JIR_UNBOX_IV:        return "unbox_iv";
    case JIR_UNBOX_NV:        return "unbox_nv";
    case JIR_SV_TRUTHY:       return "sv_truthy";
    case JIR_SV_DEFINED:         return "sv_defined";
    case JIR_SV_STORE_IV:        return "sv_store_iv";
    case JIR_SV_STORE_NV:        return "sv_store_nv";
    case JIR_AV_STORE_IV:        return "av_store_iv";
    case JIR_AV_STORE_NV:        return "av_store_nv";
    case JIR_HV_STORE_CONST_IV:  return "hv_store_const_iv";
    case JIR_HV_STORE_CONST_NV:  return "hv_store_const_nv";
    case JIR_HV_STORE_DYN_IV:    return "hv_store_dyn_iv";
    case JIR_HV_STORE_DYN_NV:    return "hv_store_dyn_nv";
    case JIR_GUARD_OBJ_STASH:    return "guard_obj_stash";
    case JIR_OBJ_FIELD:          return "obj_field";
    case JIR_CONST_SV:           return "const.sv";
    case JIR_SV_LENGTH:          return "sv_length";
    case JIR_CMP_STR:            return "cmp.str";
    case JIR_SV_ORD:             return "sv_ord";
    case JIR_SV_INDEX:           return "sv_index";
    case JIR_SV_STORE_SV:        return "sv_store_sv";
    case JIR_SV_APPEND_SV:       return "sv_append_sv";
    case JIR_SV_MULTICONCAT:     return "sv_multiconcat";
    case JIR_LIST_BASE:          return "list_base";
    case JIR_LIST_COUNT:         return "list_count";
    case JIR_LOAD_LIST_ELEM:     return "load_list_elem";
    case JIR_AV_LEN:             return "av_len";
    case JIR_AV_FILL:            return "av_fill";
    case JIR_HV_EXISTS_CONST:    return "hv_exists_const";
    case JIR_HV_EXISTS_DYN:      return "hv_exists_dyn";
    case JIR_SV_IS_REF:          return "sv_is_ref";
    case JIR_AV_PUSH_IV:         return "av_push_iv";
    case JIR_AV_PUSH_NV:         return "av_push_nv";
    case JIR_AV_PUSH_SV:         return "av_push_sv";
    case JIR_AV_STORE_SV:        return "av_store_sv";
    case JIR_HV_STORE_CONST_SV:  return "hv_store_const_sv";
    case JIR_HV_STORE_DYN_SV:    return "hv_store_dyn_sv";
    case JIR_HV_DELETE_CONST:    return "hv_delete_const";
    case JIR_HV_DELETE_DYN:      return "hv_delete_dyn";
    case JIR_SV_REF_STR:         return "sv_ref_str";
    case JIR_SV_ISA:             return "sv_isa";
    case JIR_SV_IS_BLESSED:      return "sv_is_blessed";
    case JIR_SV_REFTYPE_EQ:      return "sv_reftype_eq";
    case JIR_SV_BLESSED:         return "sv_blessed";
    case JIR_SV_REFTYPE:         return "sv_reftype";
    case JIR_SV_MATCH_GENERAL:   return "sv_match_general";
    case JIR_SV_MATCH_TOK:       return "sv_match_tok";
    case JIR_SV_POS_GET:         return "sv_pos_get";
    case JIR_SV_POS_SET:         return "sv_pos_set";
    case JIR_RX_CAPTURE:         return "rx_capture";
    case JIR_SV_JOIN:            return "sv_join";
    case JIR_SV_SPRINTF:         return "sv_sprintf";
    case JIR_SV_SELECT_DEFINED:  return "sv_select_defined";
    case JIR_SELECT_DEFINED_IV:  return "select_defined_iv";
    case JIR_SELECT_DEFINED_NV:  return "select_defined_nv";
    case JIR_SV_UC:              return "sv_uc";
    case JIR_SV_LC:              return "sv_lc";
    case JIR_SV_SUBSTR:          return "sv_substr";
    case JIR_AV_POP:             return "av_pop";
    case JIR_AV_SHIFT:           return "av_shift";
    case JIR_SV_SET_UNDEF:       return "sv_set_undef";
    case JIR_SV_MATCH_CCLASS:    return "sv_match_cclass";
    case JIR_SV_TRANS:           return "sv_trans";
    case JIR_SV_SUBST:           return "sv_subst";
    case JIR_CALL_SUB_JIT:       return "call_sub_jit";
    case JIR_CALL_PERL:          return "call_perl";
    case JIR_RELOAD_IV:          return "reload_iv";
    case JIR_RELOAD_NV:          return "reload_nv";
    case JIR_MOD_PERL_I64:       return "mod_perl_i64";
    case JIR_SELECT_I64:         return "select_i64";
    case JIR_SELECT_F64:         return "select_f64";
    case JIR_SELECT_SV:          return "select_sv";
    case JIR_ANONHASH:           return "anonhash";
    case JIR_ANONLIST:           return "anonlist";
    case JIR_BLESS:              return "bless";
    case JIR_CURPM_PUSH:         return "curpm_push";
    case JIR_CURPM_POP:          return "curpm_pop";
    case JIR_JMP:             return "jmp";
    case JIR_BR:              return "br";
    case JIR_RET_EXIT:        return "ret_exit";
    case JIR_RET_SUB:         return "ret_sub";
    case JIR_DEOPT_COLD:      return "deopt_cold";
    default:                  return "?";
    }
}

static void
jit_ir_rpo_dfs(const JitFunc *fn, U16 bb_id, U8 *vis, U16 *rpo_rev, U16 *cnt)
{
    const JitBlock *bb = &fn->blocks[bb_id];
    U8 s;
    if (vis[bb_id]) {
        return;
    }
    vis[bb_id] = 1;
    for (s = 0; s < bb->num_succs; s++) {
        jit_ir_rpo_dfs(fn, bb->succ[s], vis, rpo_rev, cnt);
    }
    rpo_rev[(*cnt)++] = bb_id;
}

static bool
jit_ir_is_gvn_op(JitIrOp op)
{
    switch (op) {
    case JIR_RV_TO_HV:
    case JIR_RV_TO_AV:
    case JIR_HV_FETCH_CONST:
    case JIR_HV_FETCH_DYN:
    case JIR_AV_FETCH:
    case JIR_UNBOX_IV:
    case JIR_UNBOX_NV:
    case JIR_SV_DEFINED:
    case JIR_SV_TRUTHY:
    case JIR_I64_TO_F64:
    case JIR_GUARD_OBJ_STASH:
    case JIR_OBJ_FIELD:
    case JIR_SV_LENGTH:
    case JIR_CMP_STR:
    case JIR_SV_ORD:
    case JIR_SV_INDEX:
    case JIR_HV_EXISTS_CONST:
    case JIR_HV_EXISTS_DYN:
    case JIR_SV_IS_REF:
    case JIR_SV_IS_BLESSED:
    case JIR_SV_REFTYPE_EQ:
        return TRUE;
    default:
        return FALSE;
    }
}

static I32
jit_ir_resolve_repl(const I32 *repl, I32 v)
{
    if (v < 0) {
        return v;
    }
    return repl[v];
}

void
jit_ir_gvn(JitFunc *fn)
{
    U8 vis[JIT_MAX_BLOCKS];
    U16 rpo_rev[JIT_MAX_BLOCKS];
    U16 rpo_cnt = 0;
    uint64_t dom[JIT_MAX_BLOCKS];
    uint64_t all_reach = 0;
    I32 repl[JIT_MAX_INSNS];
    I32 canon[JIT_MAX_INSNS];
    U32 n_canon = 0;
    U16 i;
    U32 u;
    I32 r_i;
    bool changed = TRUE;
    bool has_sv_mut = FALSE;
    bool has_av_mut = FALSE;
    bool has_hv_mut = FALSE;

    if (!fn || fn->num_blocks == 0 || fn->num_blocks > 64) {
        return;
    }
    for (u = 0; u < fn->num_insns; u++) {
        JitIrOp op = fn->insns[u].op;
        if (op == JIR_SV_STORE_IV || op == JIR_SV_STORE_NV || op == JIR_SV_STORE_SV
            || op == JIR_SV_APPEND_SV || op == JIR_SV_MULTICONCAT
            || op == JIR_SV_SET_UNDEF || op == JIR_BLESS
            || (op == JIR_SV_SUBSTR && fn->insns[u].imm_u8 == 2)) {
            has_sv_mut = TRUE;
        }
        else if (op == JIR_SV_TRANS) {
            U8 tf = fn->trans_specs[fn->insns[u].imm_u32].flags;
            if (!(tf & JIT_TRANS_IS_R)
                && (!(tf & JIT_TRANS_IDENTICAL) || !(tf & JIT_TRANS_SIMPLE_LUT))) {
                has_sv_mut = TRUE;
            }
        }
        else if (op == JIR_SV_SUBST) {
            if (!(fn->subst_specs[fn->insns[u].imm_u32].flags & JIT_SUBST_NONDESTRUCT)) {
                has_sv_mut = TRUE;
            }
        }
        else if (op == JIR_CALL_SUB_JIT) {
            const JitRegion *cr = fn->sub_call_sites[fn->insns[u].imm_u32].callee_reg;
            if (cr && (cr->sub_flags & JIT_SUB_HAS_MEM_WRITE)) {
                has_hv_mut = TRUE;
                has_av_mut = TRUE;
                has_sv_mut = TRUE;
            }
        }
        else if (op == JIR_CALL_PERL) {
            has_hv_mut = TRUE;
            has_av_mut = TRUE;
            has_sv_mut = TRUE;
        }
        else if (op == JIR_AV_STORE_IV || op == JIR_AV_STORE_NV || op == JIR_AV_STORE_SV) {
            has_av_mut = TRUE;
            has_sv_mut = TRUE;
        }
        else if (op == JIR_AV_PUSH_IV || op == JIR_AV_PUSH_NV || op == JIR_AV_PUSH_SV) {
            has_av_mut = TRUE;
        }
        else if (op == JIR_AV_POP || op == JIR_AV_SHIFT) {
            has_av_mut = TRUE;
            has_sv_mut = TRUE;
        }
        else if ((op >= JIR_HV_STORE_CONST_IV && op <= JIR_HV_STORE_DYN_NV)
                 || op == JIR_HV_STORE_CONST_SV || op == JIR_HV_STORE_DYN_SV
                 || op == JIR_HV_DELETE_CONST || op == JIR_HV_DELETE_DYN) {
            has_hv_mut = TRUE;
            has_sv_mut = TRUE;
        }
    }

    memset(vis, 0, sizeof(vis));
    jit_ir_rpo_dfs(fn, fn->entry_bb, vis, rpo_rev, &rpo_cnt);
    for (i = 0; i < fn->num_blocks; i++) {
        if (vis[i]) {
            all_reach |= ((uint64_t)1 << i);
        }
        dom[i] = 0;
    }
    dom[fn->entry_bb] = ((uint64_t)1 << fn->entry_bb);
    for (i = 0; i < fn->num_blocks; i++) {
        if (vis[i] && i != fn->entry_bb) {
            dom[i] = all_reach;
        }
    }

    while (changed) {
        changed = FALSE;
        for (r_i = (I32)rpo_cnt - 1; r_i >= 0; r_i--) {
            U16 b = rpo_rev[r_i];
            const JitBlock *bb = &fn->blocks[b];
            uint64_t nd = all_reach;
            U16 p;
            if (b == fn->entry_bb) {
                continue;
            }
            for (p = 0; p < bb->num_preds; p++) {
                U16 pid = bb->preds[p];
                if (vis[pid]) {
                    nd &= dom[pid];
                }
            }
            nd |= ((uint64_t)1 << b);
            if (nd != dom[b]) {
                dom[b] = nd;
                changed = TRUE;
            }
        }
    }

    for (u = 0; u < fn->num_insns; u++) {
        repl[u] = (I32)u;
    }

    for (r_i = (I32)rpo_cnt - 1; r_i >= 0; r_i--) {
        U16 b = rpo_rev[r_i];
        I32 cur = fn->blocks[b].first_ins;
        while (cur >= 0) {
            JitIns *ins = &fn->insns[cur];
            bool allow_gvn = jit_ir_is_gvn_op(ins->op);
            if (allow_gvn && ins->op != JIR_I64_TO_F64) {
                if (has_sv_mut) {
                    allow_gvn = FALSE;
                }
                else if (has_av_mut && (ins->op == JIR_AV_FETCH
                                        || ins->op == JIR_AV_LEN
                                        || ins->op == JIR_AV_FILL)) {
                    allow_gvn = FALSE;
                }
                else if (has_hv_mut && (ins->op == JIR_HV_FETCH_CONST
                                        || ins->op == JIR_HV_FETCH_DYN
                                        || ins->op == JIR_HV_EXISTS_CONST
                                        || ins->op == JIR_HV_EXISTS_DYN)) {
                    allow_gvn = FALSE;
                }
            }
            ins->op1 = jit_ir_resolve_repl(repl, ins->op1);
            ins->op2 = jit_ir_resolve_repl(repl, ins->op2);
            ins->op3 = jit_ir_resolve_repl(repl, ins->op3);
            if (allow_gvn) {
                U32 c;
                bool hit = FALSE;
                for (c = 0; c < n_canon; c++) {
                    const JitIns *prev = &fn->insns[canon[c]];
                    bool ptr_eq = (prev->imm_ptr == ins->imm_ptr);
                    if (!ptr_eq && ins->op == JIR_HV_FETCH_CONST
                        && prev->op == JIR_HV_FETCH_CONST
                        && prev->imm_ptr && ins->imm_ptr) {
                        SV *psv = (SV *)prev->imm_ptr;
                        SV *isv = (SV *)ins->imm_ptr;
                        if (SvIsCOW_shared_hash(psv) && SvIsCOW_shared_hash(isv)
                            && SvSHARED_HEK_FROM_PV(SvPVX_const(psv))
                               == SvSHARED_HEK_FROM_PV(SvPVX_const(isv))) {
                            ptr_eq = TRUE;
                        }
                    }
                    if ((dom[b] & ((uint64_t)1 << prev->bb_id)) != 0
                        && prev->op == ins->op
                        && prev->type == ins->type
                        && prev->cmp_op == ins->cmp_op
                        && prev->op1 == ins->op1
                        && prev->op2 == ins->op2
                        && prev->op3 == ins->op3
                        && ptr_eq
                        && prev->imm_u32 == ins->imm_u32
                        && prev->imm_u8 == ins->imm_u8) {
                        repl[cur] = canon[c];
                        ins->op      = JIR_NOP;
                        ins->type    = JT_VOID;
                        ins->op1     = JIT_VAL_NONE;
                        ins->op2     = JIT_VAL_NONE;
                        ins->snap_id = -1;
                        hit = TRUE;
                        break;
                    }
                }
                if (!hit) {
                    canon[n_canon++] = cur;
                }
            }
            cur = ins->next_in_block;
        }
    }

    for (u = 0; u < fn->num_insns; u++) {
        if (fn->insns[u].op == JIR_PHI) {
            U16 p;
            for (p = 0; p < fn->insns[u].phi_count; p++) {
                JitPhiArg *arg = &fn->phi_args[fn->insns[u].phi_start + p];
                arg->val_id = jit_ir_resolve_repl(repl, arg->val_id);
            }
        }
        else if (fn->insns[u].op == JIR_SV_MULTICONCAT
                 && fn->insns[u].imm_u32 < fn->num_mc_sites) {
            JitMcSite *ms = &fn->mc_sites[fn->insns[u].imm_u32];
            U8 a;
            for (a = 0; a < ms->nargs; a++) {
                ms->arg_vals[a] = jit_ir_resolve_repl(repl, ms->arg_vals[a]);
            }
        }
        else if (fn->insns[u].op == JIR_CALL_SUB_JIT
                 && fn->insns[u].imm_u32 < fn->num_sub_call_sites) {
            JitSubCallSite *sc = &fn->sub_call_sites[fn->insns[u].imm_u32];
            U8 a;
            for (a = 0; a < sc->actual_argc; a++) {
                sc->arg_vals[a] = jit_ir_resolve_repl(repl, sc->arg_vals[a]);
            }
        }
        else if (fn->insns[u].op == JIR_CALL_PERL
                 && fn->insns[u].imm_u32 < fn->num_perl_call_sites) {
            JitPerlCallSpec *pc = &fn->perl_call_sites[fn->insns[u].imm_u32];
            U8 a;
            U16 si;
            for (a = 0; a < pc->argc; a++) {
                pc->arg_vals[a] = jit_ir_resolve_repl(repl, pc->arg_vals[a]);
            }
            for (si = 0; si < pc->num_spills; si++) {
                pc->spill_vals[si] = jit_ir_resolve_repl(repl, pc->spill_vals[si]);
            }
        }
        else if ((fn->insns[u].op == JIR_ANONHASH || fn->insns[u].op == JIR_ANONLIST
                  || fn->insns[u].op == JIR_SV_JOIN || fn->insns[u].op == JIR_SV_SPRINTF)
                 && fn->insns[u].imm_u32 < fn->num_anon_sites) {
            JitAnonSite *as = &fn->anon_sites[fn->insns[u].imm_u32];
            U8 a;
            for (a = 0; a < as->nitems; a++) {
                if (as->item_vals[a] >= 0) {
                    as->item_vals[a] = jit_ir_resolve_repl(repl, as->item_vals[a]);
                }
            }
        }
    }

    for (i = 0; i < fn->num_vars; i++) {
        fn->exit_vals[i] = jit_ir_resolve_repl(repl, fn->exit_vals[i]);
    }
    for (i = 0; i < fn->num_ret_sites; i++) {
        U16 v;
        for (v = 0; v < fn->num_vars; v++) {
            fn->ret_sites[i].var_vals[v] = jit_ir_resolve_repl(repl, fn->ret_sites[i].var_vals[v]);
        }
    }

    for (i = 0; i < fn->num_snaps; i++) {
        JitSnapSpec *sp = &fn->snaps[i];
        U16 k;
        for (k = 0; k < sp->num_pad_slots; k++) {
            sp->pad_val_id[k] = jit_ir_resolve_repl(repl, sp->pad_val_id[k]);
        }
        for (k = 0; k < sp->num_stack_slots; k++) {
            sp->stack_val_id[k] = jit_ir_resolve_repl(repl, sp->stack_val_id[k]);
        }
        sp->loop_cur_val_id  = jit_ir_resolve_repl(repl, sp->loop_cur_val_id);
        sp->loop_end_val_id  = jit_ir_resolve_repl(repl, sp->loop_end_val_id);
        sp->loop_ary_val_id  = jit_ir_resolve_repl(repl, sp->loop_ary_val_id);
        sp->loop_elem_val_id = jit_ir_resolve_repl(repl, sp->loop_elem_val_id);
    }
}

void
jit_ir_dump(const JitFunc *fn, char *buf, size_t buf_len)
{
    size_t pos = 0;
    U16 b_idx;

    if (!fn || !buf || buf_len == 0) {
        return;
    }
    buf[0] = '\0';
    for (b_idx = 0; b_idx < fn->num_blocks && pos < buf_len; b_idx++) {
        const JitBlock *bb = &fn->blocks[b_idx];
        I32 cur = bb->first_ins;
        pos += (size_t)snprintf(buf + pos, buf_len - pos, "bb%u%s:\n",
                                (unsigned)b_idx, bb->is_loop_header ? " (hdr)" : "");
        while (cur >= 0 && pos < buf_len) {
            const JitIns *ins = &fn->insns[cur];
            pos += (size_t)snprintf(buf + pos, buf_len - pos, "  v%d = %s (%d, %d)\n",
                                    (int)cur, jit_ir_op_name(ins->op),
                                    (int)ins->op1, (int)ins->op2);
            cur = ins->next_in_block;
        }
    }
}
