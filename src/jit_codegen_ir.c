#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <stdlib.h>
#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_runtime.h"
#include "jit_ir.h"
#include "jit_frontend.h"
#include "jit_codegen_ir.h"
#include "jit_sub.h"

#include "ir.h"
#include "ir_builder.h"

#define JIT_ARENA_CHUNK_SIZE ((size_t)1024 * 1024)
#define JIT_MAX_ARENA_CHUNKS 64

typedef struct {
    void  *base;
    size_t size;
} JitArenaChunk;

static JitArenaChunk  g_chunks[JIT_MAX_ARENA_CHUNKS];
static size_t         g_num_chunks   = 0;
static ir_code_buffer g_code_buf     = { NULL, NULL, NULL };
static size_t         g_cur_chunk_sz = 0;
static JitKernel0AFn  g_kernel_0a    = NULL;
static uint32_t       g_cpu_mflags   = 0;
static bool           g_cpu_inited   = FALSE;

#define JIT_IR_FLAGS \
    (IR_FUNCTION | IR_USE_FRAME_POINTER | IR_OPT_FOLDING | IR_OPT_CFG | IR_OPT_CODEGEN)

#ifdef MULTIPLICITY
#  define JIT_PL_ADDR(thx, field) \
       ir_ADD_OFFSET((thx), (intptr_t)JIT_PL_FIELD_OFFSET(field))
#else
#  define JIT_PL_ADDR(thx, field) \
       ir_CONST_ADDR(&PL_##field)
#endif

static bool
jit_arena_ensure_chunk(size_t min_free)
{
    size_t avail;
    void *mem;
    UV mapped_so_far = 0;
    size_t i;

    if (g_code_buf.start && g_code_buf.pos && g_code_buf.end) {
        avail = (size_t)((char *)g_code_buf.end - (char *)g_code_buf.pos);
        if (avail >= min_free) {
            return TRUE;
        }
    }

    if (g_num_chunks >= JIT_MAX_ARENA_CHUNKS) {
        return FALSE;
    }
    for (i = 0; i < g_num_chunks; i++) {
        mapped_so_far += (UV)g_chunks[i].size;
    }
    if (mapped_so_far + (UV)JIT_ARENA_CHUNK_SIZE > jit_runtime_max_code_bytes()) {
        return FALSE;
    }

    mem = ir_mem_mmap(JIT_ARENA_CHUNK_SIZE);
    if (!mem) {
        return FALSE;
    }
    ir_mem_protect(mem, JIT_ARENA_CHUNK_SIZE);

    g_chunks[g_num_chunks].base = mem;
    g_chunks[g_num_chunks].size = JIT_ARENA_CHUNK_SIZE;
    g_num_chunks++;

    g_code_buf.start = mem;
    g_code_buf.pos   = mem;
    g_code_buf.end   = (char *)mem + JIT_ARENA_CHUNK_SIZE;
    g_cur_chunk_sz   = JIT_ARENA_CHUNK_SIZE;

    jit_runtime_record_arena_alloc(JIT_ARENA_CHUNK_SIZE, 0);
    return TRUE;
}

static void *
jit_ir_compile_and_emit(ir_ctx *ctx)
{
    size_t code_size = 0;
    void *entry = NULL;

    if (!ir_check(ctx)) {
        return NULL;
    }

    ctx->flags |= IR_OPT_CFG | IR_OPT_CODEGEN;
    ir_build_def_use_lists(ctx);

    if (!ir_sccp(ctx)
        || !ir_build_cfg(ctx)
        || !ir_build_dominators_tree(ctx)
        || !ir_find_loops(ctx)
        || !ir_gcm(ctx)
        || !ir_schedule(ctx)
        || !ir_match(ctx)
        || !ir_assign_virtual_registers(ctx)
        || !ir_compute_live_ranges(ctx)
        || !ir_coalesce(ctx)
        || !ir_reg_alloc(ctx)
        || !ir_schedule_blocks(ctx)) {
        return NULL;
    }

    if (!jit_arena_ensure_chunk(32768)) {
        return NULL;
    }

    ctx->code_buffer = &g_code_buf;

    /* Rule W-1: zero Perl API or MAY_THROW calls inside unprotect..protect */
    ir_mem_unprotect(g_code_buf.start, g_cur_chunk_sz);
    entry = ir_emit_code(ctx, &code_size);
    if (entry && code_size > 0) {
        ir_mem_flush(entry, code_size);
    }
    ir_mem_protect(g_code_buf.start, g_cur_chunk_sz);

    if (!entry) {
        if (!jit_arena_ensure_chunk(JIT_ARENA_CHUNK_SIZE / 2)) {
            return NULL;
        }
        ctx->code_buffer = &g_code_buf;
        ir_mem_unprotect(g_code_buf.start, g_cur_chunk_sz);
        entry = ir_emit_code(ctx, &code_size);
        if (entry && code_size > 0) {
            ir_mem_flush(entry, code_size);
        }
        ir_mem_protect(g_code_buf.start, g_cur_chunk_sz);
    }

    if (entry && code_size > 0) {
        jit_runtime_record_arena_alloc(0, code_size);
    }
    return entry;
}

void *
jit_codegen_emit_ir(struct _ir_ctx *ctx)
{
    return jit_ir_compile_and_emit(ctx);
}

uint32_t
jit_codegen_cpu_mflags(void)
{
    if (!g_cpu_inited) {
        g_cpu_mflags = ir_cpuinfo();
        g_cpu_inited = TRUE;
    }
    return g_cpu_mflags;
}

void
jit_codegen_atexit(void)
{
    size_t i;
    if (jit_runtime_disabled_threads()) {
        return;
    }
    for (i = 0; i < g_num_chunks; i++) {
        if (g_chunks[i].base) {
            ir_mem_unmap(g_chunks[i].base, g_chunks[i].size);
            g_chunks[i].base = NULL;
        }
    }
    g_num_chunks   = 0;
    g_code_buf.start = NULL;
    g_code_buf.pos   = NULL;
    g_code_buf.end   = NULL;
    g_cur_chunk_sz   = 0;
    g_kernel_0a      = NULL;
}

JitKernel0AFn
jit_get_kernel_0a(void)
{
    ir_ctx ctx_s;
    ir_ctx *ctx = &ctx_s;
    ir_ref sv_ref, val_ref, msg_ref, any_ptr, iv_ptr;
#ifdef MULTIPLICITY
    ir_ref thx_ref;
    int p_idx = 1;
#else
    int p_idx = 1;
#endif
    void *fn;

    if (g_kernel_0a) {
        return g_kernel_0a;
    }

    if (!g_cpu_inited) {
        g_cpu_mflags = ir_cpuinfo();
        g_cpu_inited = TRUE;
    }

    ir_init(ctx, JIT_IR_FLAGS, 32, 128);
    ctx->mflags   = g_cpu_mflags;
    ctx->ret_type = IR_VOID;

    ir_START();
#ifdef MULTIPLICITY
    thx_ref = ir_PARAM(IR_ADDR, "thx", p_idx++);
#endif
    sv_ref  = ir_PARAM(IR_ADDR, "sv", p_idx++);
    val_ref = ir_PARAM(IR_I64,  "new_val", p_idx++);
    msg_ref = ir_PARAM(IR_ADDR, "msg", p_idx++);

    any_ptr = ir_LOAD_A(ir_ADD_OFFSET(sv_ref, (intptr_t)JIT_OFF_SV_ANY));
    iv_ptr  = ir_ADD_OFFSET(any_ptr, (intptr_t)JIT_OFF_XPVIV_IV);
    ir_STORE(iv_ptr, val_ref);

#ifdef MULTIPLICITY
    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_helper_croak), thx_ref, msg_ref);
#else
    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_helper_croak), msg_ref);
#endif
    ir_RETURN(IR_UNUSED);

    fn = jit_ir_compile_and_emit(ctx);
    ir_free(ctx);

    if (fn) {
        g_kernel_0a = (JitKernel0AFn)fn;
    }
    return g_kernel_0a;
}

static ir_ref
jit_emit_mark_offset_bytes(ir_ctx *ctx, ir_ref mptr)
{
    ir_ref mark_raw;
    if (sizeof(Stack_off_t) == 4) {
        mark_raw = ir_SEXT_A(ir_LOAD_I32(mptr));
    }
    else {
        mark_raw = ir_LOAD_A(mptr);
    }
    return ir_SHL_A(mark_raw, ir_CONST_ADDR(3));
}

static ir_type
jit_ir_to_dstogov_type(JitType t)
{
    switch (t) {
    case JT_I64:  return IR_I64;
    case JT_F64:  return IR_DOUBLE;
    case JT_BOOL: return IR_BOOL;
    case JT_SV:
    case JT_AV:
    case JT_HV:   return IR_ADDR;
    default:      return IR_VOID;
    }
}

static ir_ref
jit_emit_cmp(ir_ctx *ctx, JitCmpOp cmp, ir_ref a, ir_ref b)
{
    switch (cmp) {
    case JCMP_LT: return ir_LT(a, b);
    case JCMP_LE: return ir_LE(a, b);
    case JCMP_GT: return ir_GT(a, b);
    case JCMP_GE: return ir_GE(a, b);
    case JCMP_EQ: return ir_EQ(a, b);
    case JCMP_NE: return ir_NE(a, b);
    default:      return ir_EQ(a, b);
    }
}

static void
jit_emit_deopt_call_ex(ir_ctx *ctx, ir_ref thx_ref, JitRegion *reg, U16 snap_idx,
                       const JitSnapSpec *sp, ir_ref live_buf, const ir_ref *val_map,
                       ir_ref mut_iter_sv)
{
    U16 idx = 0;
    U16 i;
    ir_ref args[4];
    ir_ref ret;

    for (i = 0; i < sp->num_pad_slots; i++) {
        ir_ref v = val_map[sp->pad_val_id[i]];
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v);
        idx++;
    }
    for (i = 0; i < sp->num_stack_slots; i++) {
        if (sp->stack_kind[i] != DEOPT_DEST_STACK_PAD_SV) {
            ir_ref v = val_map[sp->stack_val_id[i]];
            ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v);
        }
        idx++;
    }
    if (sp->rebuild_loop_cx == JIT_REBUILD_LAZYIV
        || sp->rebuild_loop_cx == JIT_REBUILD_LAZYIV_BLOCK) {
        ir_ref v_cur = val_map[sp->loop_cur_val_id];
        ir_ref v_end = val_map[sp->loop_end_val_id];
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v_cur);
        idx++;
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v_end);
        idx++;
    }
    else if (sp->rebuild_loop_cx == JIT_REBUILD_ARY
             || sp->rebuild_loop_cx == JIT_REBUILD_ARY_BLOCK) {
        ir_ref v_ary  = val_map[sp->loop_ary_val_id];
        ir_ref v_cur  = val_map[sp->loop_cur_val_id];
        ir_ref v_elem = val_map[sp->loop_elem_val_id];
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v_ary);
        idx++;
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v_cur);
        idx++;
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v_elem);
        idx++;
    }
    else if (sp->rebuild_loop_cx == JIT_REBUILD_ARY_ITER) {
        ir_ref v_ary = val_map[sp->loop_ary_val_id];
        ir_ref v_cur = val_map[sp->loop_cur_val_id];
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v_ary);
        idx++;
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v_cur);
        idx++;
    }
    else if (sp->rebuild_loop_cx == JIT_REBUILD_LIST
             || sp->rebuild_loop_cx == JIT_REBUILD_LIST_BLOCK) {
        ir_ref v_cur  = val_map[sp->loop_cur_val_id];
        ir_ref v_elem = val_map[sp->loop_elem_val_id];
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v_cur);
        idx++;
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v_elem);
        idx++;
    }
    else if (sp->rebuild_loop_cx == JIT_REBUILD_LIST_ITER) {
        ir_ref v_cur = val_map[sp->loop_cur_val_id];
        ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(idx * sizeof(JitValue))), v_cur);
        idx++;
    }

    if (mut_iter_sv != IR_UNUSED) {
#ifdef MULTIPLICITY
        args[0] = thx_ref;
        args[1] = ir_CONST_ADDR(&reg->snapshots[snap_idx]);
        args[2] = live_buf;
        args[3] = mut_iter_sv;
        ret = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_deopt_materialize_iter_sv), 4, args);
#else
        (void)thx_ref;
        args[0] = ir_CONST_ADDR(&reg->snapshots[snap_idx]);
        args[1] = live_buf;
        args[2] = mut_iter_sv;
        ret = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_deopt_materialize_iter_sv), 3, args);
#endif
    }
    else {
#ifdef MULTIPLICITY
        args[0] = thx_ref;
        args[1] = ir_CONST_ADDR(&reg->snapshots[snap_idx]);
        args[2] = live_buf;
        ret = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_deopt_materialize), 3, args);
#else
        (void)thx_ref;
        args[0] = ir_CONST_ADDR(&reg->snapshots[snap_idx]);
        args[1] = live_buf;
        ret = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_deopt_materialize), 2, args);
#endif
    }
    ir_RETURN(ret);
}

static void
jit_emit_deopt_call_idx(ir_ctx *ctx, ir_ref thx_ref, JitRegion *reg, U16 snap_idx,
                        const JitSnapSpec *sp, ir_ref live_buf, const ir_ref *val_map)
{
    jit_emit_deopt_call_ex(ctx, thx_ref, reg, snap_idx, sp, live_buf, val_map, IR_UNUSED);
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

typedef struct {
    ir_ref out_end;
    ir_ref loop_begin;
    ir_ref out_branch_end[2];
} CgBlockInfo;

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

static void
jit_emit_sv_store(ir_ctx *ctx, ir_ref thx_ref, JitRegion *reg, U16 snap_idx,
                  const JitSnapSpec *snap, bool is_nv, ir_ref sv, ir_ref val,
                  ir_ref live_buf, const ir_ref *val_map)
{
    ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref expect = ir_CONST_U32(is_nv ? JIT_SV_WRITE_NV_EXPECT : JIT_SV_WRITE_IV_EXPECT);
    ir_ref if_fast = ir_IF(ir_EQ(f, expect));
    ir_ref end_fast, end_slow;

    ir_IF_TRUE(if_fast);
    {
        ir_ref any_p = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY));
        ir_ref dst_p = ir_ADD_OFFSET(any_p, (intptr_t)(is_nv ? JIT_OFF_XPVNV_NV : JIT_OFF_XPVIV_IV));
        ir_STORE(dst_p, val);
        end_fast = ir_END();
    }
    ir_IF_FALSE_cold(if_fast);
    {
        void *helper = is_nv ? (void *)jit_sv_store_nv_safe : (void *)jit_sv_store_iv_safe;
        ir_ref ok, if_fail;
#ifdef MULTIPLICITY
        ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(helper), thx_ref, sv, val);
#else
        ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(helper), sv, val);
#endif
        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
        ir_IF_TRUE_cold(if_fail);
        jit_emit_deopt_call_idx(ctx, thx_ref, reg, snap_idx, snap, live_buf, val_map);
        ir_IF_FALSE(if_fail);
        end_slow = ir_END();
    }
    ir_MERGE_2(end_fast, end_slow);
}

static ir_ref
jit_emit_hv_fetch(ir_ctx *ctx, ir_ref thx_ref, JitRegion *reg,
                  const JitIns *ins, const JitSnapSpec *snap,
                  ir_ref hv, ir_ref key_sv, ir_ref target_hek, ir_ref hash_u32,
                  bool is_dyn, ir_ref live_buf, ir_ref scratch_sv_slot,
                  const ir_ref *val_map)
{
    bool is_defer = (ins->imm_u8 & 1) ? TRUE : FALSE;
    ir_ref ok_ends[12];
    ir_ref ok_vals[12];
    uint32_t n_ok = 0;
    ir_ref hv_arr, if_no_arr, hv_max, b_idx, he, step;

    hv_arr = ir_LOAD_A(ir_ADD_OFFSET(hv, (intptr_t)JIT_OFF_HV_ARRAY));
    if_no_arr = ir_IF(ir_EQ(hv_arr, ir_CONST_ADDR(NULL)));
    ir_IF_TRUE_cold(if_no_arr);
    if (is_defer) {
        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id, snap, live_buf, val_map);
    }
    else {
        ok_ends[n_ok] = ir_END();
        ok_vals[n_ok] = JIT_PL_ADDR(thx_ref, sv_undef);
        n_ok++;
    }
    ir_IF_FALSE(if_no_arr);

    hv_max = ir_LOAD_A(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(hv, (intptr_t)JIT_OFF_SV_ANY)),
                                     (intptr_t)JIT_OFF_XPVHV_MAX));
    b_idx  = ir_AND_A(ir_ZEXT_A(hash_u32), hv_max);
    he     = ir_LOAD_A(ir_ADD_A(hv_arr, ir_SHL_A(b_idx, ir_CONST_ADDR(3))));

    for (step = 0; step < 4; step++) {
        ir_ref if_null, he_hek, cond_hit, if_hit, val;
        if_null = ir_IF(ir_EQ(he, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE(if_null);
        if (is_defer) {
            jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id, snap, live_buf, val_map);
        }
        else if (step == 0) {
            ok_ends[n_ok] = ir_END();
            ok_vals[n_ok] = JIT_PL_ADDR(thx_ref, sv_undef);
            n_ok++;
        }
        else {
            ir_ref ok, if_fail, fb;
#ifdef MULTIPLICITY
            ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                           thx_ref, hv, key_sv, hash_u32, scratch_sv_slot);
#else
            ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                           hv, key_sv, hash_u32, scratch_sv_slot);
#endif
            if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
            ir_IF_TRUE_cold(if_fail);
            jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id, snap, live_buf, val_map);
            ir_IF_FALSE(if_fail);
            fb = ir_LOAD_A(scratch_sv_slot);
            ok_ends[n_ok] = ir_END();
            ok_vals[n_ok] = fb;
            n_ok++;
        }
        ir_IF_FALSE(if_null);

        he_hek = ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_HEK));
        if (is_dyn) {
            cond_hit = ir_AND_B(ir_NE(target_hek, ir_CONST_ADDR(NULL)),
                                ir_EQ(he_hek, target_hek));
        }
        else {
            cond_hit = ir_EQ(he_hek, target_hek);
        }
        if_hit = ir_IF(cond_hit);
        ir_IF_TRUE(if_hit);
        val = ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_VAL));
        if (is_defer) {
            ir_ref bad = ir_OR_B(ir_EQ(val, ir_CONST_ADDR(NULL)),
                                 ir_EQ(val, JIT_PL_ADDR(thx_ref, sv_undef)));
            ir_ref if_bad = ir_IF(bad);
            ir_IF_TRUE_cold(if_bad);
            jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id, snap, live_buf, val_map);
            ir_IF_FALSE(if_bad);
        }
        ok_ends[n_ok] = ir_END();
        ok_vals[n_ok] = val;
        n_ok++;

        ir_IF_FALSE(if_hit);
        he = ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_NEXT));
    }

    if (is_defer) {
        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id, snap, live_buf, val_map);
    }
    else {
        ir_ref ok, if_fail, fb;
#ifdef MULTIPLICITY
        ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                       thx_ref, hv, key_sv, hash_u32, scratch_sv_slot);
#else
        ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                       hv, key_sv, hash_u32, scratch_sv_slot);
#endif
        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
        ir_IF_TRUE_cold(if_fail);
        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id, snap, live_buf, val_map);
        ir_IF_FALSE(if_fail);
        fb = ir_LOAD_A(scratch_sv_slot);
        ok_ends[n_ok] = ir_END();
        ok_vals[n_ok] = fb;
        n_ok++;
    }

    if (n_ok == 1) {
        ir_BEGIN(ok_ends[0]);
        return ok_vals[0];
    }
    ir_MERGE_N(n_ok, ok_ends);
    return ir_PHI_N(IR_ADDR, n_ok, ok_vals);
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
    ir_ref mut_iter_slot = IR_UNUSED;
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
    if (entry->entry_op->op_type == OP_MULTIPARAM
        || entry->entry_op->op_type == OP_PADRANGE
        || entry->entry_op->op_type == OP_SHIFT
        || entry->entry_op->op_type == OP_MULTIDEREF
        || entry->entry_op->op_type == OP_GV
        || entry->entry_op->op_type == OP_AELEMFAST) {
        return jit_compile_sub_entry(aTHX_ entry);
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
            dst_pc->is_method     = src_pc->is_method;
            dst_pc->want_val      = src_pc->want_val;
            dst_pc->argc          = src_pc->argc;
            dst_pc->iter_arg_mask = src_pc->iter_arg_mask;
            memcpy(dst_pc->arg_types, src_pc->arg_types, sizeof(dst_pc->arg_types));
            memcpy(dst_pc->arg_padix, src_pc->arg_padix, sizeof(dst_pc->arg_padix));
        }
        reg->num_perl_call_sites = fn.num_perl_call_sites;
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
                U16 pc_i;
                for (pc_i = 0; pc_i < fn.num_perl_call_sites; pc_i++) {
                    SV *dsv = fn.perl_call_sites[pc_i].dispatch_sv;
                    if (dsv) {
                        SvREFCNT_inc_simple_void_NN(dsv);
                        reg->pinned_svs[pi++] = dsv;
                    }
                }
            }
            reg->num_pinned_svs = pi;
        }
    }

    if (!g_cpu_inited) {
        g_cpu_mflags = ir_cpuinfo();
        g_cpu_inited = TRUE;
    }

    memset(var_svs, 0, sizeof(var_svs));
    memset(var_entry_vals, 0, sizeof(var_entry_vals));
    memset(val_map, 0, sizeof(val_map));
    memset(bb_info, 0, sizeof(bb_info));

    ir_init(ctx, JIT_IR_FLAGS, 256, 1024);
    ctx->mflags   = g_cpu_mflags;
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
        mut_iter_slot = ir_ALLOCA(ir_CONST_I32((int32_t)sizeof(SV *)));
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
                }
            }
            if (op == JIR_CALL_PERL) {
                fn_has_mem_store = TRUE;
                fn_has_mortals   = TRUE;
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
    }

    /* 2c. Preheader direct-sub and method-generation invalidation guards MUST run
     * BEFORE loading/dereferencing any JIT_VAR_EXTERNAL_SV captured from a callee (P0-3). */
    if (fn.num_call_guards > 0) {
        U16 cg_i;
        for (cg_i = 0; cg_i < fn.num_call_guards; cg_i++) {
            const JitCallGuard *cg = &reg->call_guards[cg_i];
            ir_ref ok_cg, if_cg;
            if (cg->kind == JIT_CGUARD_DIRECT) {
#ifdef MULTIPLICITY
                ok_cg = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_check_direct_cv),
                                  thx_ref, ir_CONST_ADDR(cg));
#else
                ok_cg = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_check_direct_cv),
                                  ir_CONST_ADDR(cg));
#endif
            }
            else {
#ifdef MULTIPLICITY
                ok_cg = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_check_method_gen),
                                  thx_ref, ir_CONST_ADDR(cg));
#else
                ok_cg = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_check_method_gen),
                                  ir_CONST_ADDR(cg));
#endif
            }
            if_cg = ir_IF(ir_EQ(ok_cg, ir_CONST_BOOL(0)));
            ir_IF_TRUE_cold(if_cg);
            ir_END_list(bail_list);
            ir_IF_FALSE(if_cg);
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
                       ? JIT_SV_READ_NV_MASK : JIT_SV_READ_IV_MASK;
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
#ifdef MULTIPLICITY
        entry_tmps_ix_ref = ir_CALL_1(IR_I64, ir_CONST_ADDR(jit_get_tmps_ix), thx_ref);
#else
        entry_tmps_ix_ref = ir_CALL(IR_I64, ir_CONST_ADDR(jit_get_tmps_ix));
#endif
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
                                            val_map[fn.phi_args[ins->phi_start].val_id],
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
                            if (fn.phi_args[ins->phi_start + k].pred_bb == pred_bb) {
                                pvals[p] = val_map[fn.phi_args[ins->phi_start + k].val_id];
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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

            case JIR_DIV_I64_GUARDED:
            case JIR_MOD_I64_GUARDED: {
                ir_ref a = val_map[ins->op1];
                ir_ref b = val_map[ins->op2];
                ir_ref if_z = ir_IF(ir_EQ(b, ir_CONST_I64(0)));
                ir_ref if_min, both_min;
                ir_IF_TRUE_cold(if_z);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_z);
                both_min = ir_AND_B(ir_EQ(a, ir_CONST_I64(IV_MIN)),
                                    ir_EQ(b, ir_CONST_I64(-1)));
                if_min = ir_IF(both_min);
                ir_IF_TRUE_cold(if_min);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_null);
                if (ins->op == JIR_LOAD_ITER_ELEM && fn.num_perl_call_sites > 0) {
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_rok);

                rv  = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
                rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
                if_type = ir_IF(ir_NE(ir_AND_U32(rvf, ir_CONST_U32(pmask)), ir_CONST_U32(pexpt)));
                ir_IF_TRUE_cold(if_type);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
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
                    ctx, thx_ref, reg, ins, &fn.snaps[ins->snap_id],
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    {
                        ir_ref res_sv = ir_LOAD_A(scratch_sv_slot);
                        if (ins->imm_u8) {
                            ir_ref if_undef = ir_IF(ir_EQ(res_sv, JIT_PL_ADDR(thx_ref, sv_undef)));
                            ir_IF_TRUE_cold(if_undef);
                            jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                    &fn.snaps[ins->snap_id], live_buf, val_map);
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
                        ctx, thx_ref, reg, ins, &fn.snaps[ins->snap_id],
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
                }
                else {
                    ir_ref if_neg = ir_IF(ir_LT(idx, ir_CONST_I64(0)));
                    ir_IF_TRUE_cold(if_neg);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                                ir_IF_FALSE(if_big);
                            }
                            ok_ends[1] = ir_END();
                            ok_vals[1] = ir_INT2D(iv);
                        }
                        ir_IF_FALSE(if_iv);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
                    }
                    ir_MERGE_2(ok_ends[0], ok_ends[1]);
                    val_map[cur] = ir_PHI_2(IR_DOUBLE, ok_vals[0], ok_vals[1]);
                }
                break;
            }

            case JIR_SV_DEFINED: {
                ir_ref sv = val_map[ins->op1];
                ir_ref if_undef = ir_IF(ir_EQ(sv, JIT_PL_ADDR(thx_ref, sv_undef)));
                ir_ref ok_ends[2], ok_vals[2];
                ir_IF_TRUE(if_undef);
                ok_ends[0] = ir_END();
                ok_vals[0] = ir_CONST_BOOL(0);
                ir_IF_FALSE(if_undef);
                {
                    ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref bad = ir_OR_B(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)),
                                         ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK)), ir_CONST_U32(SVt_PVCV)));
                    ir_ref if_bad = ir_IF(bad);
                    ir_IF_TRUE_cold(if_bad);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_bad);
                    ok_ends[1] = ir_END();
                    ok_vals[1] = ir_NE(ir_AND_U32(f, ir_CONST_U32(SVf_OK)), ir_CONST_U32(0));
                }
                ir_MERGE_2(ok_ends[0], ok_ends[1]);
                val_map[cur] = ir_PHI_2(IR_BOOL, ok_vals[0], ok_vals[1]);
                break;
            }

            case JIR_SV_TRUTHY: {
                ir_ref sv = val_map[ins->op1];
                ir_ref ok_ends[9], ok_vals[9];
                ir_ref if_imm_f, if_yes, f, if_iv, if_nv, if_pok, if_cur_z, if_c0, if_null, if_rok;
                ir_ref pv_cur, pvx, b0;

                if_imm_f = ir_IF(ir_OR_B(ir_EQ(sv, JIT_PL_ADDR(thx_ref, sv_undef)),
                                         ir_EQ(sv, JIT_PL_ADDR(thx_ref, sv_no))));
                ir_IF_TRUE(if_imm_f);
                ok_ends[0] = ir_END();
                ok_vals[0] = ir_CONST_BOOL(0);
                ir_IF_FALSE(if_imm_f);

                if_yes = ir_IF(ir_EQ(sv, JIT_PL_ADDR(thx_ref, sv_yes)));
                ir_IF_TRUE(if_yes);
                ok_ends[1] = ir_END();
                ok_vals[1] = ir_CONST_BOOL(1);
                ir_IF_FALSE(if_yes);

                f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                /* Check SVf_POK-free IV first, then SVf_POK-free NV (dualvars use PV). */
                if_iv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK | SVf_POK)),
                                    ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
                ir_IF_TRUE(if_iv);
                {
                    ir_ref iv = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                                                           (intptr_t)JIT_OFF_XPVIV_IV));
                    ok_ends[2] = ir_END();
                    ok_vals[2] = ir_NE(iv, ir_CONST_I64(0));
                }
                ir_IF_FALSE(if_iv);

                if_nv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_NV_MASK | SVf_POK)),
                                    ir_CONST_U32(JIT_SV_READ_NV_EXPECT)));
                ir_IF_TRUE(if_nv);
                {
                    ir_ref dv = ir_LOAD_D(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                                                         (intptr_t)JIT_OFF_XPVNV_NV));
                    ok_ends[3] = ir_END();
                    ok_vals[3] = ir_NE(dv, ir_CONST_DOUBLE(0.0));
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
                ok_ends[4] = ir_END();
                ok_vals[4] = ir_CONST_BOOL(0);
                ir_IF_FALSE(if_cur_z);
                if_c0 = ir_IF(ir_EQ(pv_cur, ir_CONST_U64(1)));
                ir_IF_TRUE(if_c0);
                pvx = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_PVX));
                b0 = ir_LOAD_U8(pvx);
                ok_ends[5] = ir_END();
                ok_vals[5] = ir_NE(b0, ir_CONST_U8('0'));
                ir_IF_FALSE(if_c0);
                ok_ends[6] = ir_END();
                ok_vals[6] = ir_CONST_BOOL(1);
                ir_IF_FALSE(if_pok);

                if_null = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK | SVs_GMG)),
                                      ir_CONST_U32(SVt_NULL)));
                ir_IF_TRUE(if_null);
                ok_ends[7] = ir_END();
                ok_vals[7] = ir_CONST_BOOL(0);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_obj);
                    ok_ends[8] = ir_END();
                    ok_vals[8] = ir_CONST_BOOL(1);
                }
                ir_IF_FALSE(if_rok);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);

                ir_MERGE_N(9, ok_ends);
                val_map[cur] = ir_PHI_N(IR_BOOL, 9, ok_vals);
                break;
            }

            case JIR_SV_STORE_IV:
            case JIR_SV_STORE_NV:
                jit_emit_sv_store(ctx, thx_ref, reg, (U16)ins->snap_id,
                                  &fn.snaps[ins->snap_id],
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
                                      &fn.snaps[ins->snap_id], is_nv, elem, val,
                                      live_buf, val_map);
                    end_hit = ir_END();
                    ir_IF_FALSE_cold(if_elem);
                    {
                        void *helper = is_nv ? (void *)jit_av_store_nv : (void *)jit_av_store_iv;
                        ir_ref iav = (fn.kind == JIT_LOOP_PATTERN_B) ? iter_av : ir_CONST_ADDR(NULL);
                        ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                        ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(helper), thx_ref, av, idx, val, iav);
#else
                        ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(helper), av, idx, val, iav);
#endif
                        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                        ir_IF_TRUE_cold(if_fail);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_fail);
                        end_miss = ir_END();
                    }
                    ir_MERGE_2(end_hit, end_miss);
                    end_fast = ir_END();
                }
                ir_IF_FALSE_cold(if_fast);
                {
                    void *helper = is_nv ? (void *)jit_av_store_nv : (void *)jit_av_store_iv;
                    ir_ref iav = (fn.kind == JIT_LOOP_PATTERN_B) ? iter_av : ir_CONST_ADDR(NULL);
                    ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                    ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(helper), thx_ref, av, idx, val, iav);
#else
                    ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(helper), av, idx, val, iav);
#endif
                    if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_fail);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_fail);
                    end_slow = ir_END();
                }
                ir_MERGE_2(end_fast, end_slow);
                break;
            }

            case JIR_AV_STORE_SV: {
                ir_ref iav = (fn.kind == JIT_LOOP_PATTERN_B) ? iter_av : ir_CONST_ADDR(NULL);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                          &fn.snaps[ins->snap_id], is_nv, vsv, val,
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
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_rok);

                rv = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
                rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
                if_obj = ir_IF(ir_EQ(ir_AND_U32(rvf, ir_CONST_U32(SVs_OBJECT)),
                                     ir_CONST_U32(0)));
                ir_IF_TRUE_cold(if_obj);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_obj);

                stash = ir_LOAD_A(ir_ADD_OFFSET(
                    ir_LOAD_A(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_ANY)),
                    (intptr_t)JIT_OFF_XPVMG_STASH));
                if_st = ir_IF(ir_NE(stash, ir_CONST_ADDR(ins->imm_ptr)));
                ir_IF_TRUE_cold(if_st);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_rok);

                obj = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
                if (has_written_obj_field && self_obj_ref != IR_UNUSED) {
                    ir_ref if_self_alias = ir_IF(ir_EQ(obj, self_obj_ref));
                    ir_IF_TRUE_cold(if_self_alias);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_self_alias);
                }
                of  = ir_LOAD_U32(ir_ADD_OFFSET(obj, (intptr_t)JIT_OFF_SV_FLAGS));
                if_obj = ir_IF(ir_NE(ir_AND_U32(of, ir_CONST_U32(SVTYPEMASK | SVs_OBJECT)),
                                     ir_CONST_U32(SVt_PVOBJ | SVs_OBJECT)));
                ir_IF_TRUE_cold(if_obj);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_obj);

                obj_any = ir_LOAD_A(ir_ADD_OFFSET(obj, (intptr_t)JIT_OFF_SV_ANY));
                stash   = ir_LOAD_A(ir_ADD_OFFSET(obj_any, (intptr_t)JIT_OFF_XPVMG_STASH));
                if_st   = ir_IF(ir_NE(stash, ir_CONST_ADDR(ins->imm_ptr)));
                ir_IF_TRUE_cold(if_st);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_st);

                maxf    = ir_LOAD_I64(ir_ADD_OFFSET(obj_any, (intptr_t)JIT_OFF_XPVOBJ_MAXFIELD));
                if_maxf = ir_IF(ir_UGT(ir_CONST_I64((I64)ins->imm_u32), maxf));
                ir_IF_TRUE_cold(if_maxf);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_maxf);

                flds   = ir_LOAD_A(ir_ADD_OFFSET(obj_any, (intptr_t)JIT_OFF_XPVOBJ_FIELDS));
                fld    = ir_LOAD_A(ir_ADD_OFFSET(flds, (intptr_t)(ins->imm_u32 * sizeof(SV *))));
                if_fld = ir_IF(ir_EQ(fld, ir_CONST_ADDR(NULL)));
                ir_IF_TRUE_cold(if_fld);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fld);
                val_map[cur] = fld;
#else
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                    ir_ref fa = ir_LOAD_U32(ir_ADD_OFFSET(a, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref fb = ir_LOAD_U32(ir_ADD_OFFSET(b, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref both_pv = ir_AND_B(
                        ir_EQ(ir_AND_U32(fa, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                              ir_CONST_U32(JIT_SV_READ_PV_EXPECT)),
                        ir_EQ(ir_AND_U32(fb, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                              ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
                    ir_ref if_pv = ir_IF(both_pv);
                    ir_ref ends[4], vals[4];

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
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_fail);
                        cmp_v = ir_LOAD_I64(out_slot);
                        ends[3] = ir_END();
                        vals[3] = jit_emit_cmp(ctx, ins->cmp_op, cmp_v, ir_CONST_I64(0));
                    }
                    ir_MERGE_N(4, ends);
                    val_map[cur] = ir_PHI_N(IR_BOOL, 4, vals);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                val_map[cur] = ir_LOAD_I64(out_slot);
                break;
            }

            case JIR_SV_STORE_SV: {
                ir_ref ok, if_fail;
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                break;
            }

            case JIR_SV_SET_UNDEF: {
                ir_ref ok, if_fail;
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                break;
            }

            case JIR_SV_MATCH_CCLASS: {
                const JitCclassSpec *spec = &reg->cclass_specs[ins->imm_u32];
                ir_ref sv = val_map[ins->op1];
                ir_ref sf, if_pv, len, if_len1;
                ir_ref res_vals[5];
                ir_ref res_ends[5];
                int n_done = 0;

                if (spec->flags & JIT_CCLASS_IS_DYN_QR) {
                    ir_ref re_sv = val_map[ins->op2];
                    ir_ref rf = ir_LOAD_U32(ir_ADD_OFFSET(re_sv, (intptr_t)JIT_OFF_SV_FLAGS));
                    ir_ref if_rok = ir_IF(ir_EQ(ir_AND_U32(rf, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                                                ir_CONST_U32(SVf_ROK)));
                    ir_ref rv, if_same_rx;
                    ir_IF_FALSE_cold(if_rok);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_TRUE(if_rok);
                    rv = ir_LOAD_A(ir_ADD_OFFSET(re_sv, (intptr_t)JIT_OFF_SV_RV));
                    if_same_rx = ir_IF(ir_NE(rv, ir_CONST_ADDR(spec->expected_rx)));
                    ir_IF_TRUE_cold(if_same_rx);
                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_same_rx);
                }

                sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
                if_pv = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(JIT_SV_READ_PV_MASK)),
                                    ir_CONST_U32(JIT_SV_READ_PV_EXPECT)));
                ir_IF_TRUE_cold(if_pv);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_pv);

                len = ir_LOAD_I64(ir_ADD_OFFSET(
                    ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                    (intptr_t)JIT_OFF_XPV_CUR));
                if_len1 = ir_IF(ir_EQ(len, ir_CONST_I64(1)));
                ir_IF_TRUE(if_len1);
                {
                    ir_ref pv = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_PVX));
                    ir_ref ch = ir_ZEXT_U64(ir_LOAD_U8(pv));
                    ir_ref if_high = ir_IF(ir_UGE(ch, ir_CONST_U64(128)));
                    ir_ref hit_ends[2];
                    ir_ref hit_vals[2];
                    int n_hit = 0;
                    ir_ref matched, if_hit;

                    ir_IF_TRUE_cold(if_high);
                    if (spec->flags & JIT_CCLASS_DEOPT_HIGH) {
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_scan_fail);
                        m_iv = ir_LOAD_I64(scratch_iv_slot);
                        res_vals[n_done] = ir_NE(m_iv, ir_CONST_I64(0));
                        res_ends[n_done] = ir_END();
                        n_done++;
                    }
                }
                ir_MERGE_N(n_done, res_ends);
                val_map[cur] = ir_PHI_N(IR_BOOL, n_done, res_vals);
                break;
            }

            case JIR_SV_APPEND_SV: {
                ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_append_sv),
                               thx_ref, val_map[ins->op1], val_map[ins->op2]);
#else
                ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_append_sv),
                               val_map[ins->op1], val_map[ins->op2]);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                break;
            }

            case JIR_SV_MULTICONCAT: {
                const JitMcSite *ms = &fn.mc_sites[ins->imm_u32];
                ir_ref dst_ref = ms->is_padtmp
                    ? ir_LOAD_A(ir_ADD_OFFSET(curpad, (intptr_t)(ms->targ_padix * sizeof(SV *))))
                    : val_map[ins->op1];
                U32 type_mask = 0;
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
                    ir_IF_FALSE(if_bad);
                    if_def = ir_IF(ir_NE(ir_AND_U32(f, ir_CONST_U32(SVf_OK)), ir_CONST_U32(0)));
                    ir_IF_TRUE(if_def);
                    {
                        ir_ref if_not_iv = ir_IF(ir_NE(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK | SVf_NOK)),
                                                       ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
                        ir_IF_TRUE_cold(if_not_iv);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                                    &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                val_map[cur] = ir_LOAD_A(scratch_sv_slot);
                break;
            }

            case JIR_SV_TRANS: {
                JitTransSpec *spec = &reg->trans_specs[ins->imm_u32];
                bool want_cnt = (spec->flags & JIT_TRANS_WANT_COUNT) ? TRUE : FALSE;
                ir_ref cnt_ptr = want_cnt ? scratch_iv_slot : ir_CONST_ADDR(NULL);
                ir_ref ok, if_fail;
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                const JitSubCallSite *sc = &fn.sub_call_sites[ins->imm_u32];
                const JitRegion *cr = sc->callee_reg;
                ir_ref alive_v, dc_v, sg_v, if_stale;
                ir_ref cargs[JIT_SUB_CALL_MAX_ARGS + 5];
                uint32_t na = 0;
                U8 ai;
                ir_ref ok, if_fail;

                /* Verify callee sub region is still alive and generation matches. */
                alive_v = ir_LOAD_U8(ir_CONST_ADDR(&cr->sub_alive));
                dc_v    = ir_LOAD_U32(ir_CONST_ADDR(&cr->deopt_count));
                sg_v    = ir_LOAD_U32(JIT_PL_ADDR(thx_ref, sub_generation));
                if_stale = ir_IF(ir_OR_B(
                    ir_OR_B(ir_EQ(alive_v, ir_CONST_U8(0)),
                            ir_UGE(dc_v, ir_CONST_U32(JIT_MAX_ENTRY_DEOPTS))),
                    ir_NE(sg_v, ir_CONST_U32(cr->sub_gen))));
                ir_IF_TRUE_cold(if_stale);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_stale);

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
                                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                                            &fn.snaps[ins->snap_id], live_buf, val_map);
                                    ir_IF_FALSE(if_big);
                                    vals[1] = ir_INT2FP(IR_DOUBLE, iv);
                                    ends[1] = ir_END();
                                    ir_IF_FALSE_cold(if_iv);
                                    jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                cargs[na++] = ir_CONST_I64(500);
                cargs[na++] = scratch_sv_slot;

                ok = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(cr->sub_inner_fn), na, cargs);
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);

                if (sc->want_val) {
                    if (cr->sub_ret_type == JT_I64) {
                        val_map[cur] = ir_LOAD_I64(scratch_sv_slot);
                    }
                    else if (cr->sub_ret_type == JT_F64) {
                        val_map[cur] = ir_LOAD_D(scratch_sv_slot);
                    }
                    else {
                        ir_ref rv = ir_LOAD_A(scratch_sv_slot);
                        if (sc->need_ret_copy && fn.num_perl_call_sites > 0) {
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
                                                    &fn.snaps[ins->snap_id], live_buf, val_map);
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
                const JitPerlCallSpec *ps = &fn.perl_call_sites[ins->imm_u32];
                const JitPerlCallRuntime *rt = &reg->perl_call_sites[ins->imm_u32];
                U16 si;
                U8 ai;
                ir_ref out_p, jmp_ret, if_throw, sig_p, pdb_p, if_ev;

                /* 1. Spill live unboxed variables back to Perl SVs before calling Perl. */
                for (si = 0; si < ps->num_spills; si++) {
                    U16 v = ps->spill_vars[si];
                    ir_ref sv_dst = var_svs[v];
                    ir_ref vv = val_map[ps->spill_vals[si]];
                    if (fn.vars[v].loop_type == JT_F64) {
#ifdef MULTIPLICITY
                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_sv_setnv_safe), thx_ref, sv_dst, vv);
#else
                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_setnv_safe), sv_dst, vv);
#endif
                    }
                    else {
#ifdef MULTIPLICITY
                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_sv_setiv_safe), thx_ref, sv_dst, vv);
#else
                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_setiv_safe), sv_dst, vv);
#endif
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
#ifdef MULTIPLICITY
                jmp_ret = ir_CALL_5(IR_I32, ir_CONST_ADDR(jit_perl_call),
                                    thx_ref, ir_CONST_ADDR(rt), pc_val_buf, out_p, mut_iter_slot);
#else
                jmp_ret = ir_CALL_4(IR_I32, ir_CONST_ADDR(jit_perl_call),
                                    ir_CONST_ADDR(rt), pc_val_buf, out_p, mut_iter_slot);
#endif
                if_throw = ir_IF(ir_GT(jmp_ret, ir_CONST_I32(0)));
                ir_IF_TRUE_cold(if_throw);
                if (fn.kind == JIT_LOOP_PATTERN_B) {
#ifdef MULTIPLICITY
                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), thx_ref, iter_av);
#else
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), iter_av);
#endif
                }
#ifdef MULTIPLICITY
                ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_rethrow_jmpenv), thx_ref, jmp_ret);
#else
                ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_rethrow_jmpenv), jmp_ret);
#endif
                ir_UNREACHABLE();
                ir_IF_FALSE(if_throw);

                if (ps->want_val == 1) {
                    val_map[cur] = ir_LOAD_A(scratch_sv_slot);
                }

                if (ps->iter_arg_mask != 0) {
                    ir_ref if_iter_mut = ir_IF(ir_LT(jmp_ret, ir_CONST_I32(0)));
                    ir_IF_TRUE_cold(if_iter_mut);
                    jit_emit_deopt_call_ex(ctx, thx_ref, reg, (U16)ins->snap_id,
                                           &fn.snaps[ins->snap_id], live_buf, val_map,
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_ev);

                for (ai = 0; ai < ps->argc; ai++) {
                    if (ps->arg_padix[ai] != 0) {
                        U16 lv;
                        for (lv = 0; lv < fn.num_vars; lv++) {
                            if ((fn.vars[lv].flags & JIT_VAR_LOOP_LOCAL)
                                && fn.vars[lv].loop_type == JT_SV
                                && fn.vars[lv].padix == ps->arg_padix[ai]
                                && var_svs[lv] != IR_UNUSED) {
                                ir_ref rc = ir_LOAD_U32(ir_ADD_OFFSET(var_svs[lv],
                                                                      (intptr_t)JIT_OFF_SV_REFCNT));
                                ir_ref if_rc = ir_IF(ir_NE(rc, ir_CONST_U32(1)));
                                ir_IF_TRUE_cold(if_rc);
                                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                                ir_IF_FALSE(if_rc);
                                break;
                            }
                        }
                    }
                }

                if (fn.kind == JIT_LOOP_PATTERN_B) {
                    const JitSnapSpec *psnap = &fn.snaps[ins->snap_id];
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
                const JitVarInfo *vi = &fn.vars[ins->imm_u32];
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
                                            &fn.snaps[ins->snap_id], live_buf, val_map);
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
                ir_ref targ    = ins->imm_ptr
                    ? ir_CONST_ADDR(ins->imm_ptr)
                    : ir_LOAD_A(ir_ADD_OFFSET(curpad, (intptr_t)(ins->imm_u32 * sizeof(SV *))));
                bool has_len   = (ins->op3 != JIT_VAL_NONE);
                ir_ref len_ref = has_len ? val_map[ins->op3] : ir_CONST_I64(0);
                ir_ref cargs[7];
                uint32_t na = 0;
                ir_ref ok, if_fail;
#ifdef MULTIPLICITY
                cargs[na++] = thx_ref;
#endif
                cargs[na++] = val_map[ins->op1];
                cargs[na++] = val_map[ins->op2];
                cargs[na++] = len_ref;
                cargs[na++] = ir_CONST_BOOL(has_len ? 1 : 0);
                cargs[na++] = targ;
                cargs[na++] = scratch_sv_slot;
                ok = ir_CALL_N(IR_BOOL, ir_CONST_ADDR(jit_sv_substr), na, cargs);
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                ir_IF_FALSE(if_fail);
                val_map[cur] = ir_LOAD_A(scratch_sv_slot);
                break;
            }

            case JIR_AV_POP:
            case JIR_AV_SHIFT: {
                bool want_val = (ins->imm_u8 != 0);
                ir_ref iav = (fn.kind == JIT_LOOP_PATTERN_B) ? iter_av : ir_CONST_ADDR(NULL);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                ir_ref iav = (fn.kind == JIT_LOOP_PATTERN_B) ? iter_av : ir_CONST_ADDR(NULL);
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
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
                if (bb->succ[0] == fn.header_bb) {
                    for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
                        if ((fn.vars[v_idx].flags & JIT_VAR_LOOP_LOCAL)
                            && fn.vars[v_idx].loop_type == JT_SV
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
#ifdef MULTIPLICITY
                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_unwind_tmps_above),
                                  thx_ref, entry_tmps_ix_ref, ir_CONST_BOOL(0));
#else
                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_unwind_tmps_above),
                                  entry_tmps_ix_ref, ir_CONST_BOOL(0));
#endif
                    }
                }
                bb_info[b_idx].out_end = (bb->succ[0] == fn.header_bb)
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
                if (b_idx == fn.exit_bb) {
                    for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
                        const JitVarInfo *vi = &fn.vars[v_idx];
                        I32 ev_id = fn.exit_vals[v_idx];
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
                    for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
                        const JitVarInfo *vi = &fn.vars[v_idx];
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
#ifdef MULTIPLICITY
                        ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_unwind_tmps_above),
                                  thx_ref, entry_tmps_ix_ref, ir_CONST_BOOL(1));
#else
                        ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_unwind_tmps_above),
                                  entry_tmps_ix_ref, ir_CONST_BOOL(1));
#endif
                    }
                }
                if (fn.has_regex_match) {
                    ir_STORE(JIT_PL_ADDR(thx_ref, curpm), saved_curpm_ref);
                }
                if (fn.kind == JIT_LOOP_PATTERN_B) {
#ifdef MULTIPLICITY
                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), thx_ref, iter_av);
#else
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), iter_av);
#endif
                }
                if (fn.kind == JIT_LOOP_PATTERN_LIST) {
#ifdef MULTIPLICITY
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_enteriter_pop_list), thx_ref);
#else
                    ir_CALL(IR_VOID, ir_CONST_ADDR(jit_enteriter_pop_list));
#endif
                }
                if (fn.want_mode != OPf_WANT_VOID) {
                    ir_ref is_last_ref = (ins->op1 != JIT_VAL_NONE)
                                         ? val_map[ins->op1]
                                         : ir_CONST_BOOL(ins->imm_u8 ? 1 : 0);
#ifdef MULTIPLICITY
                    ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_loop_exit_push_want),
                              thx_ref, ir_CONST_U8(fn.want_mode), is_last_ref);
#else
                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_loop_exit_push_want),
                              ir_CONST_U8(fn.want_mode), is_last_ref);
#endif
                }
                ir_RETURN(ir_CONST_ADDR(reg->exit_op));
                break;
            }

            case JIR_RET_SUB: {
                const JitRetSite *rs = &fn.ret_sites[ins->imm_u32];
                ir_ref ret_val = val_map[ins->op1];
                bool has_sv_ll = FALSE;
                void *ret_helper;
                ir_ref ret_op;

                for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
                    const JitVarInfo *vi = &fn.vars[v_idx];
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
                    for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
                        const JitVarInfo *vi = &fn.vars[v_idx];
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
                if (fn.has_regex_match) {
                    ir_STORE(JIT_PL_ADDR(thx_ref, curpm), saved_curpm_ref);
                }
                if (fn.kind == JIT_LOOP_PATTERN_B) {
#ifdef MULTIPLICITY
                    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), thx_ref, iter_av);
#else
                    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_av_refcnt_dec), iter_av);
#endif
                }
                if (fn.kind == JIT_LOOP_PATTERN_LIST) {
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
                                        &fn.snaps[ins->snap_id], live_buf, val_map);
                break;

            default:
                break;
            }
            if (!fn_use_rc_guard
                && (ins->op == JIR_HV_FETCH_CONST || ins->op == JIR_HV_FETCH_DYN
                    || ins->op == JIR_AV_FETCH || ins->op == JIR_OBJ_FIELD)) {
                U16 av_i;
                for (av_i = 0; av_i < fn.num_vars; av_i++) {
                    if (((fn.vars[av_i].flags & JIT_VAR_WRITTEN) || fn_has_mem_store)
                        && fn.vars[av_i].loop_type != JT_SV
                        && !(fn.vars[av_i].flags & JIT_VAR_OBJECT_FIELD)
                        && var_svs[av_i] != IR_UNUSED) {
                        ir_ref if_al = ir_IF(ir_EQ(val_map[cur], var_svs[av_i]));
                        ir_IF_TRUE_cold(if_al);
                        jit_emit_deopt_call_idx(ctx, thx_ref, reg, (U16)ins->snap_id,
                                                &fn.snaps[ins->snap_id], live_buf, val_map);
                        ir_IF_FALSE(if_al);
                    }
                }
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

    code_fn = jit_ir_compile_and_emit(ctx);
    ir_free(ctx);
    jit_ir_free(&fn);

    if (!code_fn) {
        jit_cg_free_region(aTHX_ reg);
        return NULL;
    }

    reg->code_fn = (JitPpFn)code_fn;
    return reg;
}
