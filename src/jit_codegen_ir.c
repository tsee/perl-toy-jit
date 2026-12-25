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

    if (!jit_arena_ensure_chunk(16384)) {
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
jit_emit_deopt_call_idx(ir_ctx *ctx, ir_ref thx_ref, JitRegion *reg, U16 snap_idx,
                        const JitSnapSpec *sp, ir_ref live_buf, const ir_ref *val_map)
{
    U16 idx = 0;
    U16 i;
    ir_ref args[3];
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
    ir_RETURN(ret);
}

static bool
jit_populate_snapshots(const JitFunc *fn, JitRegion *reg, U16 *out_max_live)
{
    U32 total_slots = 0;
    U16 i;
    U16 max_live = 0;

    for (i = 0; i < fn->num_snaps; i++) {
        total_slots += fn->snaps[i].num_pad_slots + fn->snaps[i].num_stack_slots;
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

            ds->resume_op       = sp->resume_op;
            ds->resume_cop      = sp->resume_cop;
            ds->rebuild_loop_cx = sp->rebuild_loop_cx;
            ds->check_signals   = sp->check_signals;
            ds->loop_iter_padix = fn->iter_padix;
            ds->loop_op         = fn->loop_op;
            ds->slots           = &reg->slots_buf[slot_off];
            ds->num_slots       = (U16)(sp->num_pad_slots + sp->num_stack_slots);

            for (k = 0; k < sp->num_pad_slots; k++) {
                U16 vi = sp->pad_var_idx[k];
                DeoptSlot *sl = &reg->slots_buf[slot_off++];
                sl->padix   = fn->vars[vi].padix;
                sl->val_idx = live_idx++;
                sl->kind    = (fn->vars[vi].loop_type == JT_F64)
                              ? DEOPT_DEST_PAD_NV : DEOPT_DEST_PAD_IV;
            }
            for (k = 0; k < sp->num_stack_slots; k++) {
                DeoptSlot *sl = &reg->slots_buf[slot_off++];
                sl->kind    = sp->stack_kind[k];
                sl->padix   = sp->stack_padix[k];
                sl->val_idx = live_idx++;
            }
            if (sp->rebuild_loop_cx == JIT_REBUILD_LAZYIV
                || sp->rebuild_loop_cx == JIT_REBUILD_LAZYIV_BLOCK) {
                ds->loop_cur_val_idx = live_idx++;
                ds->loop_end_val_idx = live_idx++;
            }
            if (live_idx > max_live) {
                max_live = live_idx;
            }
        }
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
jit_cg_free_region(JitRegion *reg)
{
    if (!reg) {
        return;
    }
    free(reg->snapshots);
    free(reg->slots_buf);
    free(reg);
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
    ir_ref perldb, dis_thr, cond_raw, if_raw, bail_raw_op;
#ifdef PERL_RC_STACK
    ir_ref curstack, cs_flags, cs_info, nonrc_base, if_rc_flags, if_rc_base;
#endif
    ir_ref bail_list = IR_UNUSED;
    ir_ref sp, sbase, mptr, mark_bytes, mark_ptr, sp_diff, if_argc;
    ir_ref sv_lo = IR_UNUSED, sv_hi = IR_UNUSED, curpad;
    ir_ref lo_ref = IR_UNUSED, hi_ref = IR_UNUSED;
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

    if (!jit_frontend_build_ir(aTHX_ entry->entry_op, &fn)) {
        jit_ir_free(&fn);
        return NULL;
    }

    reg = (JitRegion *)calloc(1, sizeof(JitRegion));
    if (!reg) {
        jit_ir_free(&fn);
        return NULL;
    }
    reg->entry_op    = entry->entry_op;
    reg->orig_ppaddr = entry->orig_ppaddr;
    reg->exit_op     = fn.exit_op;
    reg->deopt_count = 0;

    if (fn.blocks[fn.header_bb].num_preds != 2) {
        jit_cg_free_region(reg);
        jit_ir_free(&fn);
        return NULL;
    }

    if (!jit_populate_snapshots(&fn, reg, &max_live)) {
        jit_cg_free_region(reg);
        jit_ir_free(&fn);
        return NULL;
    }

    if (!g_cpu_inited) {
        g_cpu_mflags = ir_cpuinfo();
        g_cpu_inited = TRUE;
    }

    memset(var_svs, 0, sizeof(var_svs));
    memset(var_entry_vals, 0, sizeof(var_entry_vals));
    memset(val_map, 0, sizeof(val_map));
    memset(bb_info, 0, sizeof(bb_info));

    ir_init(ctx, JIT_IR_FLAGS, 128, 512);
    ctx->mflags   = g_cpu_mflags;
    ctx->ret_type = IR_ADDR;

    ir_START();
#ifdef MULTIPLICITY
    thx_ref = ir_PARAM(IR_ADDR, "thx", 1);
#endif
    if (max_live > 0) {
        live_buf = ir_ALLOCA(ir_CONST_I32((int32_t)(max_live * sizeof(JitValue))));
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
        sp         = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_sp));
        sbase      = ir_LOAD_A(JIT_PL_ADDR(thx_ref, stack_base));
        mptr       = ir_LOAD_A(JIT_PL_ADDR(thx_ref, markstack_ptr));
        mark_bytes = jit_emit_mark_offset_bytes(ctx, mptr);
        mark_ptr   = ir_ADD_A(sbase, mark_bytes);
        sp_diff    = ir_SUB_A(sp, mark_ptr);
        if_argc    = ir_IF(ir_NE(sp_diff, ir_CONST_ADDR(2 * sizeof(SV *))));
        ir_IF_TRUE_cold(if_argc);
        ir_END_list(bail_list);
        ir_IF_FALSE(if_argc);

        sv_lo = ir_LOAD_A(ir_ADD_OFFSET(sp, -(intptr_t)sizeof(SV *)));
        sv_hi = ir_LOAD_A(sp);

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

    /* 3. Pad variable type & aliasing guards */
    curpad = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curpad));
    for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
        const JitVarInfo *vi = &fn.vars[v_idx];
        ir_ref sv, f_sv, if_f;
        if (vi->flags & (JIT_VAR_LOOP_LOCAL | JIT_VAR_LOOP_ITER)) {
            continue;
        }
        sv = ir_LOAD_A(ir_ADD_OFFSET(curpad, (intptr_t)(vi->padix * sizeof(SV *))));
        var_svs[v_idx] = sv;
        f_sv = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));

        if (vi->flags & JIT_VAR_WRITTEN) {
            U32 expect_flags = (vi->entry_type == JT_F64)
                               ? JIT_SV_WRITE_NV_FLAGS : JIT_SV_WRITE_IV_FLAGS;
            ir_ref rc, exp_rc, if_rc;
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

            rc = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_REFCNT));
#ifdef PERL_RC_STACK
            if (fn.kind == JIT_LOOP_PATTERN_A) {
                ir_ref eq_lo = ir_ZEXT_U32(ir_EQ(sv_lo, sv));
                ir_ref eq_hi = ir_ZEXT_U32(ir_EQ(sv_hi, sv));
                exp_rc = ir_ADD_U32(ir_CONST_U32(1), ir_ADD_U32(eq_lo, eq_hi));
            }
            else {
                exp_rc = ir_CONST_U32(1);
            }
#else
            exp_rc = ir_CONST_U32(1);
#endif
            if_rc = ir_IF(ir_NE(rc, exp_rc));
            ir_IF_TRUE_cold(if_rc);
            ir_END_list(bail_list);
            ir_IF_FALSE(if_rc);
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
        }
    }

    /* 4. Pop Pattern A bounds after all entry guards pass, then unbox entry vars */
    if (fn.kind == JIT_LOOP_PATTERN_A) {
#ifdef MULTIPLICITY
        ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_enteriter_pop_2_clean_ivs), thx_ref);
#else
        ir_CALL(IR_VOID, ir_CONST_ADDR(jit_enteriter_pop_2_clean_ivs));
#endif
    }

    for (v_idx = 0; v_idx < fn.num_vars; v_idx++) {
        const JitVarInfo *vi = &fn.vars[v_idx];
        ir_ref any_p, val;
        if (vi->flags & (JIT_VAR_LOOP_LOCAL | JIT_VAR_LOOP_ITER)) {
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
            case JIR_CONST_I64:
                val_map[cur] = ir_CONST_I64(ins->imm_i64);
                break;
            case JIR_CONST_F64:
                val_map[cur] = ir_CONST_DOUBLE(ins->imm_f64);
                break;
            case JIR_CONST_BOOL:
                val_map[cur] = ir_CONST_BOOL(ins->imm_i64 ? 1 : 0);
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

            case JIR_JMP:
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
                            || !(vi->flags & JIT_VAR_WRITTEN)) {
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
                ir_RETURN(ir_CONST_ADDR(reg->exit_op));
                break;
            }

            default:
                break;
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
            jit_cg_free_region(reg);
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
        jit_cg_free_region(reg);
        return NULL;
    }

    reg->code_fn = (JitPpFn)code_fn;
    return reg;
}
