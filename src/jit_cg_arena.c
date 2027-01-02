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
            ir_ref hvf = ir_LOAD_U32(ir_ADD_OFFSET(hv, (intptr_t)JIT_OFF_SV_FLAGS));
            ir_ref if_kf = ir_IF(ir_NE(ir_AND_U32(hvf, ir_CONST_U32(SVphv_HASKFLAGS)),
                                       ir_CONST_U32(0)));
            ir_IF_FALSE(if_kf);
            ok_ends[n_ok] = ir_END();
            ok_vals[n_ok] = JIT_PL_ADDR(thx_ref, sv_undef);
            n_ok++;
            ir_IF_TRUE_cold(if_kf);
            {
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

static void
jit_emit_unpin_reg(ir_ctx *ctx, ir_ref thx_ref, ir_ref reg_ref)
{
    ir_ref rc = ir_LOAD_U32(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, refcnt)));
    ir_ref if_gt1 = ir_IF(ir_GT(rc, ir_CONST_U32(1)));
    ir_ref e0, e1;
    ir_IF_TRUE(if_gt1);
    ir_STORE(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, refcnt)),
             ir_SUB_U32(rc, ir_CONST_U32(1)));
    e0 = ir_END();
    ir_IF_FALSE_cold(if_gt1);
#ifdef MULTIPLICITY
    ir_CALL_3(IR_VOID, ir_CONST_ADDR(jit_region_release), thx_ref, reg_ref, ir_CONST_BOOL(1));
#else
    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_region_release), reg_ref, ir_CONST_BOOL(1));
#endif
    e1 = ir_END();
    ir_MERGE_2(e0, e1);
}

static void
jit_emit_unpin_sv(ir_ctx *ctx, ir_ref thx_ref, ir_ref sv_ref)
{
    ir_ref rc = ir_LOAD_U32(ir_ADD_OFFSET(sv_ref, (intptr_t)JIT_OFF_SV_REFCNT));
    ir_ref if_gt1 = ir_IF(ir_GT(rc, ir_CONST_U32(1)));
    ir_ref e0, e1;
    ir_IF_TRUE(if_gt1);
    ir_STORE(ir_ADD_OFFSET(sv_ref, (intptr_t)JIT_OFF_SV_REFCNT),
             ir_SUB_U32(rc, ir_CONST_U32(1)));
    e0 = ir_END();
    ir_IF_FALSE_cold(if_gt1);
#ifdef MULTIPLICITY
    ir_CALL_2(IR_VOID, ir_CONST_ADDR(jit_sv_refcnt_dec_slow), thx_ref, sv_ref);
#else
    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_sv_refcnt_dec_slow), sv_ref);
#endif
    e1 = ir_END();
    ir_MERGE_2(e0, e1);
}

int32_t
jit_emit_slot_0arg_fast(struct _ir_ctx *ctx, int32_t thx_ref,
                        const JitPerlCallRuntime *rt,
                        int32_t out_slot, int32_t sret_slot,
                        bool is_tail, bool save_sf)
{
    return jit_emit_slot_fast(ctx, thx_ref, rt, out_slot, sret_slot,
                              IR_UNUSED, IR_UNUSED, is_tail, save_sf);
}

int32_t
jit_emit_slot_fast(struct _ir_ctx *ctx, int32_t thx_ref,
                   const JitPerlCallRuntime *rt,
                   int32_t out_slot, int32_t sret_slot,
                   int32_t pc_val_buf, int32_t mut_iter_slot,
                   bool is_tail, bool save_sf)
{
    JitSubSlot *slot = rt ? rt->sub_slot : NULL;
    SV *dsv = rt ? rt->dispatch_sv : NULL;
    ir_ref slow_ends[20];
    int n_slow = 0;
    ir_ref done_ends[6];
    ir_ref done_vals[6];
    int n_done = 0;
    ir_ref slot_ref, cv_ref, reg_ref, kind_u8, bad_env;

    if (!slot || !dsv || !isGV_with_GP(dsv) || rt->is_method
        || rt->argc > JIT_STATEFUL_MAX_ARGS) {
        if (is_tail) {
#ifdef MULTIPLICITY
            return ir_CALL_3(IR_I32, ir_CONST_ADDR(jit_call_slot_0arg_tail),
                             thx_ref, ir_CONST_ADDR(rt), out_slot);
#else
            return ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_call_slot_0arg_tail),
                             ir_CONST_ADDR(rt), out_slot);
#endif
        }
        if (rt && rt->argc > 0) {
            ir_ref out_arg = (out_slot != IR_UNUSED) ? out_slot : ir_CONST_ADDR(NULL);
            ir_ref mi_arg  = (mut_iter_slot != IR_UNUSED) ? mut_iter_slot : ir_CONST_ADDR(NULL);
            ir_ref vb_arg  = (pc_val_buf != IR_UNUSED) ? pc_val_buf : ir_CONST_ADDR(NULL);
#ifdef MULTIPLICITY
            return ir_CALL_5(IR_I32, ir_CONST_ADDR(jit_perl_call),
                             thx_ref, ir_CONST_ADDR(rt), vb_arg, out_arg, mi_arg);
#else
            return ir_CALL_4(IR_I32, ir_CONST_ADDR(jit_perl_call),
                             ir_CONST_ADDR(rt), vb_arg, out_arg, mi_arg);
#endif
        }
        {
            ir_ref out_arg = (out_slot != IR_UNUSED) ? out_slot : ir_CONST_ADDR(NULL);
#ifdef MULTIPLICITY
            return ir_CALL_3(IR_I32, ir_CONST_ADDR(jit_call_slot_0arg),
                             thx_ref, ir_CONST_ADDR(rt), out_arg);
#else
            return ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_call_slot_0arg),
                             ir_CONST_ADDR(rt), out_arg);
#endif
        }
    }

    slot_ref = ir_CONST_ADDR(slot);
    if (slot->is_cloned) {
        /* For CvCLONED direct subs, load live CV from GV->GP->gp_cv dynamically */
        cv_ref = IR_UNUSED;
    }
    else {
        cv_ref = ir_CONST_ADDR(slot->callee_cv);
    }

    /* 1. Global runtime guards: !PL_perldb && !g_disabled_threads (&& !PL_tainting) */
    {
        ir_ref perldb = ir_LOAD_U32(JIT_PL_ADDR(thx_ref, perldb));
        ir_ref dis    = ir_LOAD_U32(ir_CONST_ADDR(jit_runtime_disabled_threads_addr()));
        bad_env = ir_OR_U32(perldb, dis);
#ifndef NO_TAINT_SUPPORT
        bad_env = ir_OR_U32(bad_env, ir_ZEXT_U32(ir_LOAD_U8(JIT_PL_ADDR(thx_ref, tainting))));
#endif
        {
            ir_ref if_env = ir_IF(ir_NE(bad_env, ir_CONST_U32(0)));
            ir_IF_TRUE_cold(if_env);
            slow_ends[n_slow++] = ir_END();
            ir_IF_FALSE(if_env);
        }
    }

    /* 2. Slot table + non-reentrant + region liveness guards */
    {
        ir_ref in_tab  = ir_LOAD_U8(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, in_table)));
        ir_ref in_call = ir_LOAD_U8(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, in_call)));
        ir_ref if_slot = ir_IF(ir_OR_B(ir_EQ(in_tab, ir_CONST_U8(0)),
                                       ir_NE(in_call, ir_CONST_U8(0))));
        ir_IF_TRUE_cold(if_slot);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_slot);
    }

    reg_ref = ir_LOAD_A(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, region)));
    {
        ir_ref if_nr = ir_IF(ir_EQ(reg_ref, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_nr);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_nr);
    }
    {
        ir_ref alive = ir_LOAD_U8(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, sub_alive)));
        ir_ref dcnt  = ir_LOAD_U32(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, deopt_count)));
        ir_ref if_rd = ir_IF(ir_OR_B(ir_EQ(alive, ir_CONST_U8(0)),
                                     ir_GE(dcnt, ir_CONST_U32(JIT_MAX_ENTRY_DEOPTS))));
        ir_IF_TRUE_cold(if_rd);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_rd);
    }

    /* 3. Direct GV->GP->gp_cv & CvROOT identity check (GvCVu, gp_cvgen == 0) */
    {
        ir_ref gv_ref = ir_CONST_ADDR(dsv);
        ir_ref gf     = ir_LOAD_U32(ir_ADD_OFFSET(gv_ref, (intptr_t)JIT_OFF_SV_FLAGS));
        ir_ref if_gv  = ir_IF(ir_NE(ir_AND_U32(gf, ir_CONST_U32(SVTYPEMASK | SVpgv_GP | SVp_POK)),
                                    ir_CONST_U32(SVt_PVGV | SVpgv_GP)));
        ir_ref gp, gp_gen, gp_cv, cv_any, cv_root, if_gp, if_cv;
        ir_IF_TRUE_cold(if_gv);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_gv);

        gp    = ir_LOAD_A(ir_ADD_OFFSET(gv_ref, (intptr_t)JIT_OFF_GV_GP));
        if_gp = ir_IF(ir_EQ(gp, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_gp);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_gp);

        gp_gen  = ir_LOAD_U32(ir_ADD_OFFSET(gp, (intptr_t)JIT_OFF_GP_CVGEN));
        gp_cv   = ir_LOAD_A(ir_ADD_OFFSET(gp, (intptr_t)JIT_OFF_GP_CV));
        if (slot->is_cloned) {
            ir_ref if_ngp = ir_IF(ir_OR_B(ir_NE(gp_gen, ir_CONST_U32(0)),
                                          ir_EQ(gp_cv, ir_CONST_ADDR(NULL))));
            ir_IF_TRUE_cold(if_ngp);
            slow_ends[n_slow++] = ir_END();
            ir_IF_FALSE(if_ngp);
            cv_ref  = gp_cv;
            cv_any  = ir_LOAD_A(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_ANY));
            cv_root = ir_LOAD_A(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_ROOT));
            if_cv   = ir_IF(ir_OR_B(ir_EQ(ir_AND_U32(
                                        ir_LOAD_U32(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_FLAGS)),
                                        ir_CONST_U32(CVf_CLONED)), ir_CONST_U32(0)),
                                    ir_NE(cv_root, ir_CONST_ADDR(slot->cv_root))));
            ir_IF_TRUE_cold(if_cv);
            slow_ends[n_slow++] = ir_END();
            ir_IF_FALSE(if_cv);
        }
        else {
            cv_any  = ir_LOAD_A(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_ANY));
            cv_root = ir_LOAD_A(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_ROOT));
            if_cv   = ir_IF(ir_OR_B(ir_NE(gp_gen, ir_CONST_U32(0)),
                                    ir_OR_B(ir_NE(gp_cv, cv_ref),
                                            ir_NE(cv_root, ir_CONST_ADDR(slot->cv_root)))));
            ir_IF_TRUE_cold(if_cv);
            slow_ends[n_slow++] = ir_END();
            ir_IF_FALSE(if_cv);
        }
    }

    kind_u8 = ir_LOAD_U8(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, kind)));

    /* 4. Dispatch on slot->kind */
    {
        ir_ref if_ssub = ir_IF(ir_EQ(kind_u8, ir_CONST_U8(JIT_SLOT_STATEFUL_SUB)));
        ir_IF_TRUE(if_ssub);
        {
            ir_ref sfn = ir_LOAD_A(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, stateful_fn)));
            ir_ref if_nfn = ir_IF(ir_EQ(sfn, ir_CONST_ADDR(NULL)));
            ir_ref saved_sf_ref = IR_UNUSED, saved_cop_ref = IR_UNUSED;
            ir_ref ret_arg, rc, if_rc0;
            ir_IF_TRUE_cold(if_nfn);
            slow_ends[n_slow++] = ir_END();
            ir_IF_FALSE(if_nfn);

            /* Pin CV and JitRegion */
            {
                ir_ref cv_rc  = ir_LOAD_U32(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_REFCNT));
                ir_ref reg_rc = ir_LOAD_U32(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, refcnt)));
                ir_STORE(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_REFCNT),
                         ir_ADD_U32(cv_rc, ir_CONST_U32(1)));
                ir_STORE(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, refcnt)),
                         ir_ADD_U32(reg_rc, ir_CONST_U32(1)));
            }

            if (save_sf) {
                ir_ref sf_addr = ir_CONST_ADDR(jit_runtime_stateful_frame_addr());
                saved_sf_ref   = ir_LOAD_A(sf_addr);
                ir_STORE(sf_addr, ir_CONST_ADDR(NULL));
            }
            if (rt->call_cop) {
                saved_cop_ref = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curcop));
                ir_STORE(JIT_PL_ADDR(thx_ref, curcop), ir_CONST_ADDR(rt->call_cop));
            }

            if (is_tail) {
                ir_STORE(ir_ADD_OFFSET(out_slot, (intptr_t)offsetof(JitStatefulRet, callee_cv)),
                         cv_ref);
                ir_STORE(ir_ADD_OFFSET(out_slot, (intptr_t)offsetof(JitStatefulRet, argc)),
                         ir_CONST_U8(0));
                ret_arg = out_slot;
            }
            else {
                U8 ai;
                ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, sv)),
                         ir_CONST_ADDR(NULL));
                ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, push_av)),
                         ir_CONST_ADDR(NULL));
                ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, callee_cv)),
                         cv_ref);
                ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, want)),
                         ir_CONST_U8(rt->want_val));
                ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, argc)),
                         ir_CONST_U8(rt->argc));
                for (ai = 0; ai < rt->argc; ai++) {
                    ir_ref at_addr = ir_ADD_OFFSET(sret_slot,
                        (intptr_t)(offsetof(JitStatefulRet, arg_types) + ai));
                    ir_ref av_addr = ir_ADD_OFFSET(sret_slot,
                        (intptr_t)(offsetof(JitStatefulRet, args) + ai * sizeof(JitValue)));
                    if (rt->arg_padix[ai] != 0) {
                        ir_ref cpad = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curpad));
                        ir_ref psv  = ir_LOAD_A(ir_ADD_OFFSET(cpad,
                                        (intptr_t)(rt->arg_padix[ai] * sizeof(SV *))));
                        ir_ref safe = ir_COND(IR_ADDR, ir_NE(psv, ir_CONST_ADDR(NULL)),
                                              psv, JIT_PL_ADDR(thx_ref, sv_undef));
                        ir_STORE(at_addr, ir_CONST_U8(4)); /* JT_SV */
                        ir_STORE(av_addr, safe);
                    }
                    else {
                        ir_ref raw = ir_LOAD_I64(ir_ADD_OFFSET(pc_val_buf,
                                         (intptr_t)(ai * sizeof(JitValue))));
                        ir_STORE(at_addr, ir_CONST_U8(rt->arg_types[ai]));
                        ir_STORE(av_addr, raw);
                    }
                }
                ret_arg = sret_slot;
            }

            {
                ir_ref ca[2];
                U32 na = 0;
#ifdef MULTIPLICITY
                ca[na++] = thx_ref;
#endif
                ca[na++] = ret_arg;
                rc = ir_CALL_N(IR_I32, sfn, na, ca);
            }

            if (rt->call_cop) {
                ir_STORE(JIT_PL_ADDR(thx_ref, curcop), saved_cop_ref);
            }
            if (save_sf) {
                ir_STORE(ir_CONST_ADDR(jit_runtime_stateful_frame_addr()), saved_sf_ref);
            }
            jit_emit_unpin_reg(ctx, thx_ref, reg_ref);
            jit_emit_unpin_sv(ctx, thx_ref, cv_ref);

            if_rc0 = ir_IF(ir_EQ(rc, ir_CONST_I32(0)));
            ir_IF_TRUE_cold(if_rc0);
            slow_ends[n_slow++] = ir_END();
            ir_IF_FALSE(if_rc0);

            if (is_tail) {
                done_vals[n_done] = rc;
                done_ends[n_done] = ir_END();
                n_done++;
            }
            else {
                ir_ref if_ok = ir_IF(ir_GT(rc, ir_CONST_I32(0)));
                ir_IF_TRUE(if_ok);
                if (rt->want_val == 1 && out_slot != IR_UNUSED) {
                    ir_ref rsv   = ir_LOAD_A(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, sv)));
                    ir_ref use_r = ir_AND_B(ir_EQ(rc, ir_CONST_I32(1)),
                                            ir_NE(rsv, ir_CONST_ADDR(NULL)));
                    ir_ref fin   = ir_COND(IR_ADDR, use_r, rsv, JIT_PL_ADDR(thx_ref, sv_undef));
                    ir_STORE(out_slot, fin);
                }
                done_vals[n_done] = ir_CONST_I32(0);
                done_ends[n_done] = ir_END();
                n_done++;

                ir_IF_FALSE_cold(if_ok);
                done_vals[n_done] = ir_NEG_I32(rc);
                done_ends[n_done] = ir_END();
                n_done++;
            }
        }

        ir_IF_FALSE(if_ssub);
        if (!is_tail && rt->want_val == 0 && rt->argc == 0 && !slot->is_cloned
            && sret_slot != IR_UNUSED) {
            ir_ref if_lw = ir_IF(ir_EQ(kind_u8, ir_CONST_U8(JIT_SLOT_LOOP_WRAPPER)));
            ir_IF_FALSE_cold(if_lw);
            slow_ends[n_slow++] = ir_END();
            ir_IF_TRUE(if_lw);
            {
                ir_ref ndc    = ir_LOAD_U8(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, no_direct_croak)));
                ir_ref cfn    = ir_LOAD_A(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, code_fn)));
                ir_ref ex_op  = ir_LOAD_A(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, exit_op)));
                ir_ref cv_any = ir_LOAD_A(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_ANY));
                ir_ref depth  = ir_LOAD_I32(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_DEPTH));
                ir_ref pl     = ir_LOAD_A(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_PADLIST));
                ir_ref bad_lw = ir_OR_B(
                    ir_OR_B(ir_EQ(ndc, ir_CONST_U8(0)), ir_EQ(cfn, ir_CONST_ADDR(NULL))),
                    ir_OR_B(ir_EQ(ex_op, ir_CONST_ADDR(NULL)),
                            ir_OR_B(ir_NE(depth, ir_CONST_I32(0)), ir_EQ(pl, ir_CONST_ADDR(NULL)))));
                ir_ref if_blw = ir_IF(bad_lw);
                ir_ref pl_max, if_pmax, pl_arr, pad1, if_pad1, pad1_arr;
                ir_ref saved_cpad, saved_curp, saved_op, saved_cop, saved_sp_p, saved_sb_p;
                ir_ref saved_sf_ref, saved_catch, next_op, if_ex;

                ir_IF_TRUE_cold(if_blw);
                slow_ends[n_slow++] = ir_END();
                ir_IF_FALSE(if_blw);

                pl_max  = ir_LOAD_I64(ir_ADD_OFFSET(pl, (intptr_t)JIT_OFF_PADLIST_MAX));
                if_pmax = ir_IF(ir_LT(pl_max, ir_CONST_I64(1)));
                ir_IF_TRUE_cold(if_pmax);
                slow_ends[n_slow++] = ir_END();
                ir_IF_FALSE(if_pmax);

                pl_arr  = ir_LOAD_A(ir_ADD_OFFSET(pl, (intptr_t)JIT_OFF_PADLIST_ARR));
                pad1    = ir_LOAD_A(ir_ADD_OFFSET(pl_arr, (intptr_t)sizeof(PAD *)));
                if_pad1 = ir_IF(ir_EQ(pad1, ir_CONST_ADDR(NULL)));
                ir_IF_TRUE_cold(if_pad1);
                slow_ends[n_slow++] = ir_END();
                ir_IF_FALSE(if_pad1);

                pad1_arr = ir_LOAD_A(ir_ADD_OFFSET(pad1, (intptr_t)JIT_OFF_AV_ARRAY));

                /* Pin CV & JitRegion, enter loop-wrapper pad */
                {
                    ir_ref cv_rc  = ir_LOAD_U32(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_REFCNT));
                    ir_ref reg_rc = ir_LOAD_U32(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, refcnt)));
                    ir_STORE(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_REFCNT),
                             ir_ADD_U32(cv_rc, ir_CONST_U32(1)));
                    ir_STORE(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, refcnt)),
                             ir_ADD_U32(reg_rc, ir_CONST_U32(1)));
                }
                saved_cpad   = ir_LOAD_A(JIT_PL_ADDR(thx_ref, comppad));
                saved_curp   = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curpad));
                saved_op     = ir_LOAD_A(JIT_PL_ADDR(thx_ref, op));
                saved_cop    = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curcop));
                saved_sp_p   = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_sp));
                saved_sb_p   = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_base));
                saved_sf_ref = ir_LOAD_A(ir_CONST_ADDR(jit_runtime_stateful_frame_addr()));
                saved_catch  = ir_LOAD_U8(ir_CONST_ADDR(jit_runtime_loop_catch_throw_addr()));

                {
                    ir_ref lwf = ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, lw_frame));
                    ir_STORE(ir_ADD_OFFSET(lwf, (intptr_t)offsetof(JitStatefulFrame, prev)), saved_sf_ref);
                    ir_STORE(ir_ADD_OFFSET(lwf, (intptr_t)offsetof(JitStatefulFrame, saved_comppad)), saved_cpad);
                    ir_STORE(ir_ADD_OFFSET(lwf, (intptr_t)offsetof(JitStatefulFrame, saved_curpad)), saved_curp);
                    ir_STORE(ir_ADD_OFFSET(lwf, (intptr_t)offsetof(JitStatefulFrame, pushed_sub_cx)), ir_CONST_U8(0));
                    ir_STORE(ir_CONST_ADDR(jit_runtime_stateful_frame_addr()), lwf);
                }

                ir_STORE(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, in_call)),
                         ir_CONST_U8(1));
                ir_STORE(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_DEPTH),
                         ir_CONST_I32(1));
                ir_STORE(JIT_PL_ADDR(thx_ref, comppad), pad1);
                ir_STORE(JIT_PL_ADDR(thx_ref, curpad), pad1_arr);
                ir_STORE(JIT_PL_ADDR(thx_ref, op),
                         ir_LOAD_A(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, entry_op))));
                ir_STORE(ir_CONST_ADDR(jit_runtime_loop_catch_throw_addr()), ir_CONST_U8(1));

#ifdef MULTIPLICITY
                next_op = ir_CALL_1(IR_ADDR, cfn, thx_ref);
#else
                next_op = ir_CALL(IR_ADDR, cfn);
#endif
                ir_STORE(ir_CONST_ADDR(jit_runtime_loop_catch_throw_addr()), saved_catch);

                {
                    ir_ref sp_now = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_sp));
                    ir_ref sb_now = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_base));
                    ir_ref pushed_cx = ir_LOAD_U8(ir_ADD_OFFSET(
                        slot_ref, (intptr_t)(offsetof(JitSubSlot, lw_frame)
                                             + offsetof(JitStatefulFrame, pushed_sub_cx))));
                    if_ex = ir_IF(ir_AND_B(
                        ir_AND_B(ir_EQ(next_op, ex_op),
                                 ir_AND_B(ir_EQ(sp_now, saved_sp_p), ir_EQ(sb_now, saved_sb_p))),
                        ir_EQ(pushed_cx, ir_CONST_U8(0))));
                }
                ir_IF_TRUE(if_ex);
                ir_STORE(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_DEPTH), ir_CONST_I32(0));
                ir_STORE(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, in_call)),
                         ir_CONST_U8(0));
                ir_STORE(JIT_PL_ADDR(thx_ref, comppad), saved_cpad);
                ir_STORE(JIT_PL_ADDR(thx_ref, curpad), saved_curp);
                ir_STORE(JIT_PL_ADDR(thx_ref, op), saved_op);
                ir_STORE(JIT_PL_ADDR(thx_ref, curcop), saved_cop);
                ir_STORE(ir_CONST_ADDR(jit_runtime_stateful_frame_addr()), saved_sf_ref);
                jit_emit_unpin_reg(ctx, thx_ref, reg_ref);
                jit_emit_unpin_sv(ctx, thx_ref, cv_ref);
                done_vals[n_done] = ir_CONST_I32(0);
                done_ends[n_done] = ir_END();
                n_done++;

                ir_IF_FALSE_cold(if_ex);
                {
                    ir_ref saved_sp_idx = ir_SAR_I64(ir_SUB_I64(ir_BITCAST_I64(saved_sp_p),
                                                                ir_BITCAST_I64(saved_sb_p)),
                                                     ir_CONST_I64(3));
                    ir_ref fjr;
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitLoopWrapperFinishArgs, slot)),
                             slot_ref);
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitLoopWrapperFinishArgs, lreg)),
                             reg_ref);
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitLoopWrapperFinishArgs, cv)),
                             cv_ref);
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitLoopWrapperFinishArgs, next_op)),
                             next_op);
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitLoopWrapperFinishArgs, saved_comppad)),
                             saved_cpad);
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitLoopWrapperFinishArgs, saved_curpad)),
                             saved_curp);
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitLoopWrapperFinishArgs, saved_op)),
                             saved_op);
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitLoopWrapperFinishArgs, saved_cop)),
                             saved_cop);
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitLoopWrapperFinishArgs, saved_sp)),
                             saved_sp_idx);
                    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitLoopWrapperFinishArgs, saved_sf)),
                             saved_sf_ref);
#ifdef MULTIPLICITY
                    fjr = ir_CALL_2(IR_I32, ir_CONST_ADDR(jit_slot_loop_wrapper_finish_cold),
                                    thx_ref, sret_slot);
#else
                    fjr = ir_CALL_1(IR_I32, ir_CONST_ADDR(jit_slot_loop_wrapper_finish_cold),
                                    sret_slot);
#endif
                    done_vals[n_done] = fjr;
                    done_ends[n_done] = ir_END();
                    n_done++;
                }
            }
        }
        else {
            slow_ends[n_slow++] = ir_END();
        }
    }

    /* 5. Slow fallback path */
    if (n_slow == 1) {
        ir_BEGIN(slow_ends[0]);
    }
    else {
        ir_MERGE_N(n_slow, slow_ends);
    }
    if (is_tail) {
        ir_ref ca[3];
        U32 na = 0;
#ifdef MULTIPLICITY
        ca[na++] = thx_ref;
#endif
        ca[na++] = ir_CONST_ADDR(rt);
        ca[na++] = out_slot;
        done_vals[n_done] = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_call_slot_0arg_tail), na, ca);
    }
    else if (rt->argc > 0) {
        ir_ref ca[5];
        U32 na = 0;
#ifdef MULTIPLICITY
        ca[na++] = thx_ref;
#endif
        ca[na++] = ir_CONST_ADDR(rt);
        ca[na++] = (pc_val_buf != IR_UNUSED) ? pc_val_buf : ir_CONST_ADDR(NULL);
        ca[na++] = (rt->want_val == 1 && out_slot != IR_UNUSED) ? out_slot : ir_CONST_ADDR(NULL);
        ca[na++] = (mut_iter_slot != IR_UNUSED) ? mut_iter_slot : ir_CONST_ADDR(NULL);
        done_vals[n_done] = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_perl_call), na, ca);
    }
    else {
        ir_ref ca[3];
        U32 na = 0;
#ifdef MULTIPLICITY
        ca[na++] = thx_ref;
#endif
        ca[na++] = ir_CONST_ADDR(rt);
        ca[na++] = (rt->want_val == 1 && out_slot != IR_UNUSED) ? out_slot : ir_CONST_ADDR(NULL);
        done_vals[n_done] = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_call_slot_0arg), na, ca);
    }
    done_ends[n_done] = ir_END();
    n_done++;

    if (n_done == 1) {
        ir_BEGIN(done_ends[0]);
        return done_vals[0];
    }
    ir_MERGE_N(n_done, done_ends);
    return ir_PHI_N(IR_I32, n_done, done_vals);
}

int32_t
jit_emit_method_pic_fast(struct _ir_ctx *ctx, int32_t thx_ref,
                         const JitPerlCallRuntime *rt,
                         int32_t out_slot, int32_t sret_slot,
                         int32_t pc_val_buf, int32_t mut_iter_slot,
                         bool save_sf)
{
    ir_ref slow_ends[20];
    int n_slow = 0;
    ir_ref done_ends[4];
    ir_ref done_vals[4];
    int n_done = 0;
    ir_ref rt_ref, inv_sv, inv_f, rv, rvf, stash;
    ir_ref slot_ref, cv_ref, reg_ref, sfn;
    ir_ref saved_sf_ref = IR_UNUSED, saved_cop_ref = IR_UNUSED;
    ir_ref rc, if_rc0;
    U8 ai;

    if (!rt || !rt->is_method || rt->argc < 1 || rt->argc > JIT_STATEFUL_MAX_ARGS
        || (rt->arg_padix[0] == 0 && rt->arg_types[0] != 4)) {
        ir_ref out_arg = (out_slot != IR_UNUSED) ? out_slot : ir_CONST_ADDR(NULL);
        ir_ref mi_arg  = (mut_iter_slot != IR_UNUSED) ? mut_iter_slot : ir_CONST_ADDR(NULL);
        ir_ref vb_arg  = (pc_val_buf != IR_UNUSED) ? pc_val_buf : ir_CONST_ADDR(NULL);
#ifdef MULTIPLICITY
        return ir_CALL_5(IR_I32, ir_CONST_ADDR(jit_perl_call),
                         thx_ref, ir_CONST_ADDR(rt), vb_arg, out_arg, mi_arg);
#else
        return ir_CALL_4(IR_I32, ir_CONST_ADDR(jit_perl_call),
                         ir_CONST_ADDR(rt), vb_arg, out_arg, mi_arg);
#endif
    }

    rt_ref = ir_CONST_ADDR(rt);

    /* 1. Global runtime guards */
    {
        ir_ref perldb = ir_LOAD_U32(JIT_PL_ADDR(thx_ref, perldb));
        ir_ref dis    = ir_LOAD_U32(ir_CONST_ADDR(jit_runtime_disabled_threads_addr()));
        ir_ref bad_env = ir_OR_U32(perldb, dis);
        ir_ref if_env;
#ifndef NO_TAINT_SUPPORT
        bad_env = ir_OR_U32(bad_env, ir_ZEXT_U32(ir_LOAD_U8(JIT_PL_ADDR(thx_ref, tainting))));
#endif
        if_env = ir_IF(ir_NE(bad_env, ir_CONST_U32(0)));
        ir_IF_TRUE_cold(if_env);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_env);
    }

    /* 2. Extract receiver SV and its blessed HV* stash */
    if (rt->arg_padix[0] != 0) {
        ir_ref cpad = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curpad));
        inv_sv = ir_LOAD_A(ir_ADD_OFFSET(cpad, (intptr_t)(rt->arg_padix[0] * sizeof(SV *))));
    }
    else {
        inv_sv = ir_LOAD_A(pc_val_buf);
    }
    {
        ir_ref if_ni = ir_IF(ir_EQ(inv_sv, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_ni);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_ni);
    }
    inv_f = ir_LOAD_U32(ir_ADD_OFFSET(inv_sv, (intptr_t)JIT_OFF_SV_FLAGS));
    {
        ir_ref if_nrok = ir_IF(ir_NE(ir_AND_U32(inv_f, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                                     ir_CONST_U32(SVf_ROK)));
        ir_IF_TRUE_cold(if_nrok);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_nrok);
    }
    rv = ir_LOAD_A(ir_ADD_OFFSET(inv_sv, (intptr_t)JIT_OFF_SV_RV));
    {
        ir_ref if_nrv = ir_IF(ir_EQ(rv, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_nrv);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_nrv);
    }
    rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
    {
        ir_ref if_nobj = ir_IF(ir_EQ(ir_AND_U32(rvf, ir_CONST_U32(SVs_OBJECT)),
                                     ir_CONST_U32(0)));
        ir_IF_TRUE_cold(if_nobj);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_nobj);
    }
    stash = ir_LOAD_A(ir_ADD_OFFSET(
        ir_LOAD_A(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_ANY)),
        (intptr_t)JIT_OFF_XPVMG_STASH));
    {
        ir_ref if_nst = ir_IF(ir_EQ(stash, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_nst);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_nst);
    }

    /* 3. Inline 2-entry PIC probe: pic[0].stash, else pic[1].stash,
     *    then validate HvARRAY(stash), mro_meta->(pkg_gen, cache_gen), and CvROOT */
    {
        ir_ref p0_ref = ir_ADD_OFFSET(rt_ref, (intptr_t)offsetof(JitPerlCallRuntime, pic));
        ir_ref p1_ref = ir_ADD_OFFSET(p0_ref, (intptr_t)sizeof(JitMethodPicEntry));
        ir_ref st0    = ir_LOAD_A(ir_ADD_OFFSET(p0_ref, (intptr_t)offsetof(JitMethodPicEntry, stash)));
        ir_ref if_p0  = ir_IF(ir_EQ(stash, st0));
        ir_ref hit_ends[2], hit_entries[2];
        ir_ref entry_ref, hv_arr, if_nha, meta_ref, if_nm;
        ir_ref cur_pg, exp_pg, cur_cg, exp_cg, if_gen;
        ir_ref cv_any, cur_root, exp_root, if_root;

        ir_IF_TRUE(if_p0);
        hit_entries[0] = p0_ref;
        hit_ends[0]    = ir_END();

        ir_IF_FALSE(if_p0);
        {
            ir_ref st1   = ir_LOAD_A(ir_ADD_OFFSET(p1_ref, (intptr_t)offsetof(JitMethodPicEntry, stash)));
            ir_ref if_p1 = ir_IF(ir_EQ(stash, st1));
            ir_IF_TRUE(if_p1);
            hit_entries[1] = p1_ref;
            hit_ends[1]    = ir_END();
            ir_IF_FALSE_cold(if_p1);
            slow_ends[n_slow++] = ir_END();
        }

        ir_MERGE_2(hit_ends[0], hit_ends[1]);
        entry_ref = ir_PHI_2(IR_ADDR, hit_entries[0], hit_entries[1]);

        hv_arr = ir_LOAD_A(ir_ADD_OFFSET(stash, (intptr_t)JIT_OFF_HV_ARRAY));
        if_nha = ir_IF(ir_EQ(hv_arr, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_nha);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_nha);

        meta_ref = ir_LOAD_A(ir_ADD_OFFSET(entry_ref, (intptr_t)offsetof(JitMethodPicEntry, mro_meta)));
        if_nm    = ir_IF(ir_EQ(meta_ref, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_nm);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_nm);

        cur_pg = ir_LOAD_U32(ir_ADD_OFFSET(meta_ref, (intptr_t)JIT_OFF_MROMETA_PKG_GEN));
        exp_pg = ir_LOAD_U32(ir_ADD_OFFSET(entry_ref, (intptr_t)offsetof(JitMethodPicEntry, pkg_gen)));
        cur_cg = ir_LOAD_U32(ir_ADD_OFFSET(meta_ref, (intptr_t)JIT_OFF_MROMETA_CACHE_GEN));
        exp_cg = ir_LOAD_U32(ir_ADD_OFFSET(entry_ref, (intptr_t)offsetof(JitMethodPicEntry, cache_gen)));
        if_gen = ir_IF(ir_OR_B(ir_NE(cur_pg, exp_pg), ir_NE(cur_cg, exp_cg)));
        ir_IF_TRUE_cold(if_gen);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_gen);

        slot_ref = ir_LOAD_A(ir_ADD_OFFSET(entry_ref, (intptr_t)offsetof(JitMethodPicEntry, sub_slot)));
        cv_ref   = ir_LOAD_A(ir_ADD_OFFSET(entry_ref, (intptr_t)offsetof(JitMethodPicEntry, callee_cv)));
        {
            ir_ref if_ns = ir_IF(ir_OR_B(ir_EQ(slot_ref, ir_CONST_ADDR(NULL)),
                                         ir_EQ(cv_ref, ir_CONST_ADDR(NULL))));
            ir_IF_TRUE_cold(if_ns);
            slow_ends[n_slow++] = ir_END();
            ir_IF_FALSE(if_ns);
        }

        cv_any   = ir_LOAD_A(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_ANY));
        cur_root = ir_LOAD_A(ir_ADD_OFFSET(cv_any, (intptr_t)JIT_OFF_XPVCV_ROOT));
        exp_root = ir_LOAD_A(ir_ADD_OFFSET(entry_ref, (intptr_t)offsetof(JitMethodPicEntry, cv_root)));
        if_root  = ir_IF(ir_NE(cur_root, exp_root));
        ir_IF_TRUE_cold(if_root);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_root);
    }

    /* 4. Validate slot & region liveness */
    {
        ir_ref in_tab  = ir_LOAD_U8(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, in_table)));
        ir_ref in_call = ir_LOAD_U8(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, in_call)));
        ir_ref kind    = ir_LOAD_U8(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, kind)));
        ir_ref bad_s   = ir_OR_B(ir_EQ(in_tab, ir_CONST_U8(0)),
                                 ir_OR_B(ir_NE(in_call, ir_CONST_U8(0)),
                                         ir_NE(kind, ir_CONST_U8(JIT_SLOT_STATEFUL_SUB))));
        ir_ref if_bs   = ir_IF(bad_s);
        ir_IF_TRUE_cold(if_bs);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_bs);
    }
    reg_ref = ir_LOAD_A(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, region)));
    sfn     = ir_LOAD_A(ir_ADD_OFFSET(slot_ref, (intptr_t)offsetof(JitSubSlot, stateful_fn)));
    {
        ir_ref if_nr = ir_IF(ir_OR_B(ir_EQ(reg_ref, ir_CONST_ADDR(NULL)),
                                     ir_EQ(sfn, ir_CONST_ADDR(NULL))));
        ir_IF_TRUE_cold(if_nr);
        slow_ends[n_slow++] = ir_END();
        ir_IF_FALSE(if_nr);
    }
    {
        ir_ref alive = ir_LOAD_U8(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, sub_alive)));
        ir_ref dcnt  = ir_LOAD_U32(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, deopt_count)));
        ir_ref bad_r = ir_OR_B(ir_EQ(alive, ir_CONST_U8(0)),
                               ir_GE(dcnt, ir_CONST_U32(JIT_MAX_ENTRY_DEOPTS)));
        if (rt->iter_arg_mask != 0) {
            ir_ref naa = ir_LOAD_U8(ir_ADD_OFFSET(reg_ref,
                             (intptr_t)offsetof(JitRegion, ssub_no_arg_alias)));
            bad_r = ir_OR_B(bad_r, ir_EQ(naa, ir_CONST_U8(0)));
        }
        {
            ir_ref if_rd = ir_IF(bad_r);
            ir_IF_TRUE_cold(if_rd);
            slow_ends[n_slow++] = ir_END();
            ir_IF_FALSE(if_rd);
        }
    }

    /* 5. Pin CV & JitRegion, populate sret_slot, invoke stateful_fn directly */
    {
        ir_ref cv_rc  = ir_LOAD_U32(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_REFCNT));
        ir_ref reg_rc = ir_LOAD_U32(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, refcnt)));
        ir_STORE(ir_ADD_OFFSET(cv_ref, (intptr_t)JIT_OFF_SV_REFCNT),
                 ir_ADD_U32(cv_rc, ir_CONST_U32(1)));
        ir_STORE(ir_ADD_OFFSET(reg_ref, (intptr_t)offsetof(JitRegion, refcnt)),
                 ir_ADD_U32(reg_rc, ir_CONST_U32(1)));
    }
    if (save_sf) {
        ir_ref sf_addr = ir_CONST_ADDR(jit_runtime_stateful_frame_addr());
        saved_sf_ref   = ir_LOAD_A(sf_addr);
        ir_STORE(sf_addr, ir_CONST_ADDR(NULL));
    }
    if (rt->call_cop) {
        saved_cop_ref = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curcop));
        ir_STORE(JIT_PL_ADDR(thx_ref, curcop), ir_CONST_ADDR(rt->call_cop));
    }

    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, sv)),
             ir_CONST_ADDR(NULL));
    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, push_av)),
             ir_CONST_ADDR(NULL));
    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, callee_cv)),
             cv_ref);
    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, want)),
             ir_CONST_U8(rt->want_val));
    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, argc)),
             ir_CONST_U8(rt->argc));
    /* Arg 0 is already loaded as inv_sv */
    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, arg_types)),
             ir_CONST_U8(4));
    ir_STORE(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, args)),
             inv_sv);
    for (ai = 1; ai < rt->argc; ai++) {
        ir_ref at_addr = ir_ADD_OFFSET(sret_slot,
            (intptr_t)(offsetof(JitStatefulRet, arg_types) + ai));
        ir_ref av_addr = ir_ADD_OFFSET(sret_slot,
            (intptr_t)(offsetof(JitStatefulRet, args) + ai * sizeof(JitValue)));
        if (rt->arg_padix[ai] != 0) {
            ir_ref cpad = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curpad));
            ir_ref psv  = ir_LOAD_A(ir_ADD_OFFSET(cpad,
                            (intptr_t)(rt->arg_padix[ai] * sizeof(SV *))));
            ir_ref safe = ir_COND(IR_ADDR, ir_NE(psv, ir_CONST_ADDR(NULL)),
                                  psv, JIT_PL_ADDR(thx_ref, sv_undef));
            ir_STORE(at_addr, ir_CONST_U8(4));
            ir_STORE(av_addr, safe);
        }
        else {
            ir_ref raw = ir_LOAD_I64(ir_ADD_OFFSET(pc_val_buf,
                             (intptr_t)(ai * sizeof(JitValue))));
            ir_STORE(at_addr, ir_CONST_U8(rt->arg_types[ai]));
            ir_STORE(av_addr, raw);
        }
    }

    {
        ir_ref ca[2];
        U32 na = 0;
#ifdef MULTIPLICITY
        ca[na++] = thx_ref;
#endif
        ca[na++] = sret_slot;
        rc = ir_CALL_N(IR_I32, sfn, na, ca);
    }

    if (rt->call_cop) {
        ir_STORE(JIT_PL_ADDR(thx_ref, curcop), saved_cop_ref);
    }
    if (save_sf) {
        ir_STORE(ir_CONST_ADDR(jit_runtime_stateful_frame_addr()), saved_sf_ref);
    }
    jit_emit_unpin_reg(ctx, thx_ref, reg_ref);
    jit_emit_unpin_sv(ctx, thx_ref, cv_ref);

    if_rc0 = ir_IF(ir_EQ(rc, ir_CONST_I32(0)));
    ir_IF_TRUE_cold(if_rc0);
    slow_ends[n_slow++] = ir_END();
    ir_IF_FALSE(if_rc0);

    {
        ir_ref if_ok = ir_IF(ir_GT(rc, ir_CONST_I32(0)));
        ir_IF_TRUE(if_ok);
        if (rt->want_val == 1 && out_slot != IR_UNUSED) {
            ir_ref rsv   = ir_LOAD_A(ir_ADD_OFFSET(sret_slot, (intptr_t)offsetof(JitStatefulRet, sv)));
            ir_ref use_r = ir_AND_B(ir_EQ(rc, ir_CONST_I32(1)),
                                    ir_NE(rsv, ir_CONST_ADDR(NULL)));
            ir_ref fin   = ir_COND(IR_ADDR, use_r, rsv, JIT_PL_ADDR(thx_ref, sv_undef));
            ir_STORE(out_slot, fin);
        }
        done_vals[n_done] = ir_CONST_I32(0);
        done_ends[n_done] = ir_END();
        n_done++;

        ir_IF_FALSE_cold(if_ok);
        done_vals[n_done] = ir_NEG_I32(rc);
        done_ends[n_done] = ir_END();
        n_done++;
    }

    /* 6. Slow fallback -> jit_perl_call (populates PIC / runs Perl MRO / megamorphic) */
    ir_MERGE_N(n_slow, slow_ends);
    {
        ir_ref ca[5];
        U32 na = 0;
#ifdef MULTIPLICITY
        ca[na++] = thx_ref;
#endif
        ca[na++] = rt_ref;
        ca[na++] = (pc_val_buf != IR_UNUSED) ? pc_val_buf : ir_CONST_ADDR(NULL);
        ca[na++] = (rt->want_val == 1 && out_slot != IR_UNUSED) ? out_slot : ir_CONST_ADDR(NULL);
        ca[na++] = (mut_iter_slot != IR_UNUSED) ? mut_iter_slot : ir_CONST_ADDR(NULL);
        done_vals[n_done] = ir_CALL_N(IR_I32, ir_CONST_ADDR(jit_perl_call), na, ca);
        done_ends[n_done] = ir_END();
        n_done++;
    }

    ir_MERGE_N(n_done, done_ends);
    return ir_PHI_N(IR_I32, n_done, done_vals);
}

