#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <stdlib.h>
#include <string.h>

#include "jit_codegen_internal.h"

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
jit_ir_compile_and_emit(ir_ctx *ctx, const char *label)
{
    size_t code_size = 0;
    void *entry = NULL;
    U32 tflags = jit_runtime_trace_flags();
    const char *lbl = (label && *label) ? label : "perl_jit";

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

    if (UNLIKELY((tflags & JIT_TRACE_IR_LOW) && jit_runtime_trace_match(lbl))) {
        fprintf(stderr, "=== [jit:ir_low] %s ===\n", lbl);
        ir_save(ctx, IR_SAVE_CFG | IR_SAVE_RULES | IR_SAVE_REGS, stderr);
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
        if (UNLIKELY(tflags & JIT_TRACE_PERF)) {
            ir_perf_map_register(lbl, entry, code_size);
        }
        if (UNLIKELY((tflags & JIT_TRACE_COMPILE) && jit_runtime_trace_match(lbl))) {
            fprintf(stderr, "[jit:compile] %s addr=%p size=%zu\n", lbl, entry, code_size);
        }
        if (UNLIKELY((tflags & JIT_TRACE_ASM) && jit_runtime_trace_match(lbl))) {
            const unsigned char *bytes = (const unsigned char *)entry;
            size_t bi;
            fprintf(stderr, "[jit:asm] %s addr=0x%lx size=%zu bytes=",
                    lbl, (unsigned long)(uintptr_t)entry, code_size);
            for (bi = 0; bi < code_size; bi++) {
                fprintf(stderr, "%02x", (unsigned)bytes[bi]);
            }
            fputc('\n', stderr);
        }
    }
    return entry;
}

void *
jit_codegen_emit_ir(struct _ir_ctx *ctx, const char *label)
{
    return jit_ir_compile_and_emit(ctx, label);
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

    fn = jit_ir_compile_and_emit(ctx, "kernel_0a");
    ir_free(ctx);

    if (fn) {
        g_kernel_0a = (JitKernel0AFn)fn;
    }
    return g_kernel_0a;
}

ir_ref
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

ir_type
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

ir_ref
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

void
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

void
jit_emit_deopt_call_idx(ir_ctx *ctx, ir_ref thx_ref, JitRegion *reg, U16 snap_idx,
                        const JitSnapSpec *sp, ir_ref live_buf, const ir_ref *val_map)
{
    jit_emit_deopt_call_ex(ctx, thx_ref, reg, snap_idx, sp, live_buf, val_map, IR_UNUSED);
}

void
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

ir_ref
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

