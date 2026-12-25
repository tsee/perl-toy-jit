#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <stdlib.h>
#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_runtime.h"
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

typedef struct {
    LOOP      *enteriter;
    OP        *iter_op;
    OP        *and_op;
    OP        *leaveloop;
    OP        *exit_op;
    COP       *body_cop;
    OP        *add_op;
    PADOFFSET  iter_padix;
    PADOFFSET  sum_padix;
    bool       is_stacked;
} PatternAPlan;

static bool
jit_recognize_pattern_a(OP *entry_op, PatternAPlan *plan)
{
    OP *first_child, *list_op, *mark_op, *lo_op, *hi_op;
    OP *iter_op, *and_op, *leaveloop, *body_op, *pad1, *pad2, *add_op, *unstack_op;
    PADOFFSET iter_padix, sum_padix;
    bool is_stacked;

    if (!entry_op || entry_op->op_type != OP_ENTERITER) {
        return FALSE;
    }
    if (entry_op->op_flags != (OPf_WANT_VOID | OPf_KIDS | OPf_STACKED)) {
        return FALSE;
    }
    if (entry_op->op_private != OPpLVAL_INTRO || entry_op->op_targ == 0) {
        return FALSE;
    }
    iter_padix = entry_op->op_targ;

    /* Child tree: ex-pushmark -> ex-list(pushmark -> lo -> hi) */
    first_child = cLISTOPx(entry_op)->op_first;
    if (!first_child || first_child->op_type != OP_NULL) {
        return FALSE;
    }
    list_op = OpSIBLING(first_child);
    if (!list_op || list_op->op_type != OP_NULL || !(list_op->op_flags & OPf_KIDS)) {
        return FALSE;
    }
    if (OpSIBLING(list_op) != NULL) {
        return FALSE;
    }
    mark_op = cLISTOPx(list_op)->op_first;
    if (!mark_op || mark_op->op_type != OP_PUSHMARK) {
        return FALSE;
    }
    lo_op = OpSIBLING(mark_op);
    hi_op = lo_op ? OpSIBLING(lo_op) : NULL;
    if (!lo_op || !hi_op || OpSIBLING(hi_op) != NULL) {
        return FALSE;
    }
    if (lo_op->op_type == OP_PADAV || lo_op->op_type == OP_RV2AV
        || hi_op->op_type == OP_PADAV || hi_op->op_type == OP_RV2AV) {
        return FALSE;
    }

    /* Threaded CFG: enteriter -> iter -> and(other -> body) -> leaveloop -> exit_op */
    iter_op = entry_op->op_next;
    if (!iter_op || iter_op->op_type != OP_ITER
        || iter_op->op_targ != 0 || iter_op->op_private != 0) {
        return FALSE;
    }
    and_op = iter_op->op_next;
    if (!and_op || and_op->op_type != OP_AND) {
        return FALSE;
    }
    leaveloop = and_op->op_next;
    if (!leaveloop || leaveloop->op_type != OP_LEAVELOOP
        || (leaveloop->op_flags & OPf_WANT) != OPf_WANT_VOID) {
        return FALSE;
    }

    /* Body: nextstate -> padsv -> padsv -> add -> unstack -> iter */
    body_op = cLOGOPx(and_op)->op_other;
    if (!body_op || body_op->op_type != OP_NEXTSTATE) {
        return FALSE;
    }
    pad1 = body_op->op_next;
    if (!pad1 || pad1->op_type != OP_PADSV
        || (pad1->op_private & (OPpLVAL_INTRO | OPpPAD_STATE))) {
        return FALSE;
    }
    pad2 = pad1->op_next;
    if (!pad2 || pad2->op_type != OP_PADSV
        || (pad2->op_private & (OPpLVAL_INTRO | OPpPAD_STATE))) {
        return FALSE;
    }
    add_op = pad2->op_next;
    if (!add_op || add_op->op_type != OP_ADD) {
        return FALSE;
    }
    if (add_op->op_flags & OPf_STACKED) {
        is_stacked = TRUE;
        sum_padix  = pad1->op_targ;
        if (pad2->op_targ != iter_padix) {
            return FALSE;
        }
    }
    else if (add_op->op_private & OPpTARGET_MY) {
        is_stacked = FALSE;
        sum_padix  = add_op->op_targ;
        if (pad1->op_targ != sum_padix || pad2->op_targ != iter_padix) {
            return FALSE;
        }
    }
    else {
        return FALSE;
    }

    if (sum_padix == 0 || sum_padix == iter_padix) {
        return FALSE;
    }

    unstack_op = add_op->op_next;
    if (!unstack_op || unstack_op->op_type != OP_UNSTACK || unstack_op->op_next != iter_op) {
        return FALSE;
    }

    plan->enteriter  = (LOOP *)entry_op;
    plan->iter_op    = iter_op;
    plan->and_op     = and_op;
    plan->leaveloop  = leaveloop;
    plan->exit_op    = leaveloop->op_next;
    plan->body_cop   = (COP *)body_op;
    plan->add_op     = add_op;
    plan->iter_padix = iter_padix;
    plan->sum_padix  = sum_padix;
    plan->is_stacked = is_stacked;
    return TRUE;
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

JitRegion *
jit_compile_entry(pTHX_ JitEntry *entry)
{
    PatternAPlan plan;
    JitRegion *reg;
    DeoptSnapshot *snaps;
    DeoptSlot *slots;
    ir_ctx ctx_s;
    ir_ctx *ctx = &ctx_s;

#ifdef MULTIPLICITY
    ir_ref thx_ref = IR_UNUSED;
#endif
    ir_ref live_buf;
    ir_ref perldb, dis_thr, cond_raw;
    ir_ref if_raw;
    ir_ref bail_raw_op;
#ifdef PERL_RC_STACK
    ir_ref curstack, cs_flags, cs_info, nonrc_base, if_rc_flags, if_rc_base;
#endif
    ir_ref bail_list = IR_UNUSED;
    ir_ref sp, sbase, mptr, mark_bytes, mark_ptr, sp_diff, if_argc;
    ir_ref sv_lo, sv_hi, curpad, sv_sum;
    ir_ref f_lo, f_hi, f_sum, if_lo, if_hi, if_sum;
    ir_ref rc_sum, exp_rc, if_rc_sum;
    ir_ref lo, hi, if_lo_min, if_hi_min, if_hi_max;
    ir_ref sum0, if_empty;
    ir_ref loop_begin, phi_i, phi_sum;
    ir_ref sig, if_sig;
    ir_ref sum_next, ovf, if_ovf;
    ir_ref if_done, i_next, loop_end;
    ir_ref sv_sum_any, sv_sum_iv_ptr;
    ir_ref empty_exit_end;
    ir_ref deopt_ret_ovf, deopt_ret_sig, bail_ret;
    ir_ref args_bail[2], args_deopt[3];
    void *code_fn;

    if (!jit_recognize_pattern_a(entry->entry_op, &plan)) {
        return NULL;
    }

    reg   = (JitRegion *)calloc(1, sizeof(JitRegion));
    snaps = (DeoptSnapshot *)calloc(2, sizeof(DeoptSnapshot));
    slots = (DeoptSlot *)calloc(4, sizeof(DeoptSlot));
    if (!reg || !snaps || !slots) {
        free(reg);
        free(snaps);
        free(slots);
        return NULL;
    }

    /* slots[0]: sig pad flush */
    slots[0].kind    = DEOPT_DEST_PAD_IV;
    slots[0].val_idx = 0;
    slots[0].padix   = plan.sum_padix;

    /* slots[1..3]: ovf_add pad flush + stack LHS + stack RHS */
    slots[1].kind    = DEOPT_DEST_PAD_IV;
    slots[1].val_idx = 0;
    slots[1].padix   = plan.sum_padix;

    slots[2].kind    = plan.is_stacked ? DEOPT_DEST_STACK_PAD_SV : DEOPT_DEST_STACK_IV;
    slots[2].val_idx = 0;
    slots[2].padix   = plan.sum_padix;

    slots[3].kind    = DEOPT_DEST_STACK_IV;
    slots[3].val_idx = 1;
    slots[3].padix   = 0;

    /* snaps[0]: top-of-loop signal deopt */
    snaps[0].resume_op        = (OP *)plan.body_cop;
    snaps[0].resume_cop       = plan.body_cop;
    snaps[0].num_slots        = 1;
    snaps[0].slots            = &slots[0];
    snaps[0].rebuild_loop_cx  = JIT_REBUILD_LAZYIV;
    snaps[0].check_signals    = 1;
    snaps[0].loop_iter_padix  = plan.iter_padix;
    snaps[0].loop_cur_val_idx = 1;
    snaps[0].loop_end_val_idx = 2;
    snaps[0].loop_op          = plan.enteriter;

    /* snaps[1]: OP_ADD overflow deopt */
    snaps[1].resume_op        = plan.add_op;
    snaps[1].resume_cop       = plan.body_cop;
    snaps[1].num_slots        = 3;
    snaps[1].slots            = &slots[1];
    snaps[1].rebuild_loop_cx  = JIT_REBUILD_LAZYIV;
    snaps[1].check_signals    = 0;
    snaps[1].loop_iter_padix  = plan.iter_padix;
    snaps[1].loop_cur_val_idx = 1;
    snaps[1].loop_end_val_idx = 2;
    snaps[1].loop_op          = plan.enteriter;

    reg->entry_op      = entry->entry_op;
    reg->orig_ppaddr   = entry->orig_ppaddr;
    reg->exit_op       = plan.exit_op;
    reg->deopt_count   = 0;
    reg->snapshots     = snaps;
    reg->num_snapshots = 2;
    reg->slots_buf     = slots;

    if (!g_cpu_inited) {
        g_cpu_mflags = ir_cpuinfo();
        g_cpu_inited = TRUE;
    }

    /* Build dstogov/ir graph */
    ir_init(ctx, JIT_IR_FLAGS, 64, 256);
    ctx->mflags   = g_cpu_mflags;
    ctx->ret_type = IR_ADDR;

    ir_START();
#ifdef MULTIPLICITY
    thx_ref = ir_PARAM(IR_ADDR, "thx", 1);
#endif
    live_buf = ir_ALLOCA(ir_CONST_I32((int32_t)(sizeof(JitValue) * 3)));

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

    /* 2. Peek 2 bound SVs above TOPMARK (NO POP YET) */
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

    sv_lo  = ir_LOAD_A(ir_ADD_OFFSET(sp, -(intptr_t)sizeof(SV *)));
    sv_hi  = ir_LOAD_A(sp);
    curpad = ir_LOAD_A(JIT_PL_ADDR(thx_ref, curpad));
    sv_sum = ir_LOAD_A(ir_ADD_OFFSET(curpad, (intptr_t)(plan.sum_padix * sizeof(SV *))));

    /* 3. Bound SvFLAGS + writable sum SvFLAGS + SvREFCNT aliasing guard */
    f_lo = ir_LOAD_U32(ir_ADD_OFFSET(sv_lo, (intptr_t)JIT_OFF_SV_FLAGS));
    if_lo = ir_IF(ir_NE(ir_AND_U32(f_lo, ir_CONST_U32(JIT_SV_READ_BOUND_IV_MASK)),
                        ir_CONST_U32(JIT_SV_READ_BOUND_IV_EXPECT)));
    ir_IF_TRUE_cold(if_lo);
    ir_END_list(bail_list);
    ir_IF_FALSE(if_lo);

    f_hi = ir_LOAD_U32(ir_ADD_OFFSET(sv_hi, (intptr_t)JIT_OFF_SV_FLAGS));
    if_hi = ir_IF(ir_NE(ir_AND_U32(f_hi, ir_CONST_U32(JIT_SV_READ_BOUND_IV_MASK)),
                        ir_CONST_U32(JIT_SV_READ_BOUND_IV_EXPECT)));
    ir_IF_TRUE_cold(if_hi);
    ir_END_list(bail_list);
    ir_IF_FALSE(if_hi);

    f_sum = ir_LOAD_U32(ir_ADD_OFFSET(sv_sum, (intptr_t)JIT_OFF_SV_FLAGS));
    if_sum = ir_IF(ir_NE(f_sum, ir_CONST_U32(JIT_SV_WRITE_IV_EXPECT)));
    ir_IF_TRUE_cold(if_sum);
    ir_END_list(bail_list);
    ir_IF_FALSE(if_sum);

    rc_sum = ir_LOAD_U32(ir_ADD_OFFSET(sv_sum, (intptr_t)JIT_OFF_SV_REFCNT));
#ifdef PERL_RC_STACK
    {
        ir_ref eq_lo = ir_ZEXT_U32(ir_EQ(sv_lo, sv_sum));
        ir_ref eq_hi = ir_ZEXT_U32(ir_EQ(sv_hi, sv_sum));
        exp_rc = ir_ADD_U32(ir_CONST_U32(1), ir_ADD_U32(eq_lo, eq_hi));
    }
#else
    exp_rc = ir_CONST_U32(1);
#endif
    if_rc_sum = ir_IF(ir_NE(rc_sum, exp_rc));
    ir_IF_TRUE_cold(if_rc_sum);
    ir_END_list(bail_list);
    ir_IF_FALSE(if_rc_sum);

    /* 4. Uniform SvANY unboxing + range bounds guard */
    lo = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv_lo, (intptr_t)JIT_OFF_SV_ANY)),
                                   (intptr_t)JIT_OFF_XPVIV_IV));
    hi = ir_LOAD_I64(ir_ADD_OFFSET(ir_LOAD_A(ir_ADD_OFFSET(sv_hi, (intptr_t)JIT_OFF_SV_ANY)),
                                   (intptr_t)JIT_OFF_XPVIV_IV));

    if_lo_min = ir_IF(ir_LE(lo, ir_CONST_I64(IV_MIN + 1024)));
    ir_IF_TRUE_cold(if_lo_min);
    ir_END_list(bail_list);
    ir_IF_FALSE(if_lo_min);

    if_hi_min = ir_IF(ir_LE(hi, ir_CONST_I64(IV_MIN + 1024)));
    ir_IF_TRUE_cold(if_hi_min);
    ir_END_list(bail_list);
    ir_IF_FALSE(if_hi_min);

    if_hi_max = ir_IF(ir_EQ(hi, ir_CONST_I64(IV_MAX)));
    ir_IF_TRUE_cold(if_hi_max);
    ir_END_list(bail_list);
    ir_IF_FALSE(if_hi_max);

    /* 5. All entry guards passed -> POPMARK + pop 2 clean bounds, then unbox sum0 */
#ifdef MULTIPLICITY
    ir_CALL_1(IR_VOID, ir_CONST_ADDR(jit_enteriter_pop_2_clean_ivs), thx_ref);
#else
    ir_CALL(IR_VOID, ir_CONST_ADDR(jit_enteriter_pop_2_clean_ivs));
#endif
    sv_sum_any    = ir_LOAD_A(ir_ADD_OFFSET(sv_sum, (intptr_t)JIT_OFF_SV_ANY));
    sv_sum_iv_ptr = ir_ADD_OFFSET(sv_sum_any, (intptr_t)JIT_OFF_XPVIV_IV);
    sum0          = ir_LOAD_I64(sv_sum_iv_ptr);

    if_empty = ir_IF(ir_GT(lo, hi));
    ir_IF_TRUE_cold(if_empty);
    empty_exit_end = ir_END();

    ir_IF_FALSE(if_empty);
    loop_begin = ir_LOOP_BEGIN(ir_END());
    phi_i   = ir_PHI_2(IR_I64, lo,   IR_UNUSED);
    phi_sum = ir_PHI_2(IR_I64, sum0, IR_UNUSED);

    /* 6. Top-of-loop safe signal check BEFORE body mutation */
    sig    = ir_LOAD_I32(JIT_PL_ADDR(thx_ref, sig_pending));
    if_sig = ir_IF(ir_NE(sig, ir_CONST_I32(0)));
    ir_IF_TRUE_cold(if_sig);
    ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(0 * sizeof(JitValue))), phi_sum);
    ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(1 * sizeof(JitValue))), phi_i);
    ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(2 * sizeof(JitValue))), hi);
#ifdef MULTIPLICITY
    args_deopt[0] = thx_ref;
    args_deopt[1] = ir_CONST_ADDR(&reg->snapshots[0]);
    args_deopt[2] = live_buf;
    deopt_ret_sig = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_deopt_materialize), 3, args_deopt);
#else
    args_deopt[0] = ir_CONST_ADDR(&reg->snapshots[0]);
    args_deopt[1] = live_buf;
    deopt_ret_sig = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_deopt_materialize), 2, args_deopt);
#endif
    ir_RETURN(deopt_ret_sig);

    ir_IF_FALSE(if_sig);
    sum_next = ir_ADD_OV_I64(phi_sum, phi_i);
    ovf      = ir_OVERFLOW(sum_next);
    if_ovf   = ir_IF(ovf);
    ir_IF_TRUE_cold(if_ovf);
    ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(0 * sizeof(JitValue))), phi_sum);
    ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(1 * sizeof(JitValue))), phi_i);
    ir_STORE(ir_ADD_OFFSET(live_buf, (intptr_t)(2 * sizeof(JitValue))), hi);
#ifdef MULTIPLICITY
    args_deopt[0] = thx_ref;
    args_deopt[1] = ir_CONST_ADDR(&reg->snapshots[1]);
    args_deopt[2] = live_buf;
    deopt_ret_ovf = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_deopt_materialize), 3, args_deopt);
#else
    args_deopt[0] = ir_CONST_ADDR(&reg->snapshots[1]);
    args_deopt[1] = live_buf;
    deopt_ret_ovf = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_deopt_materialize), 2, args_deopt);
#endif
    ir_RETURN(deopt_ret_ovf);

    ir_IF_FALSE(if_ovf);
    if_done = ir_IF(ir_EQ(phi_i, hi));

    ir_IF_FALSE(if_done);
    i_next   = ir_ADD_I64(phi_i, ir_CONST_I64(1));
    loop_end = ir_LOOP_END();
    ir_MERGE_SET_OP(loop_begin, 2, loop_end);
    ir_PHI_SET_OP(phi_i,   2, i_next);
    ir_PHI_SET_OP(phi_sum, 2, sum_next);
    (void)loop_begin;
    (void)loop_end;

    /* 7. Normal loop exit: store sum_next once outside loop (no FREETMPS!) */
    ir_IF_TRUE(if_done);
    ir_STORE(sv_sum_iv_ptr, sum_next);
    ir_MERGE_2(ir_END(), empty_exit_end);
    ir_RETURN(ir_CONST_ADDR(reg->exit_op));

    /* Cold entry bailout merge */
    ir_MERGE_list(bail_list);
#ifdef MULTIPLICITY
    args_bail[0] = thx_ref;
    args_bail[1] = ir_CONST_ADDR(reg);
    bail_ret = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), 2, args_bail);
#else
    args_bail[0] = ir_CONST_ADDR(reg);
    bail_ret = ir_CALL_N(IR_ADDR, ir_CONST_ADDR(jit_entry_bailout), 1, args_bail);
#endif
    ir_RETURN(bail_ret);

    code_fn = jit_ir_compile_and_emit(ctx);
    ir_free(ctx);

    if (!code_fn) {
        free(snaps);
        free(slots);
        free(reg);
        return NULL;
    }

    reg->code_fn = (JitPpFn)code_fn;
    return reg;
}
