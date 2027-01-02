#ifndef PERL_JIT_CODEGEN_INTERNAL_H
#define PERL_JIT_CODEGEN_INTERNAL_H

#include "jit_perl_offsets.h"
#include "jit_runtime.h"
#include "jit_ir.h"
#include "jit_codegen_ir.h"

#include "ir.h"
#include "ir_builder.h"

#define JIT_IR_FLAGS \
    (IR_FUNCTION | IR_USE_FRAME_POINTER | IR_OPT_FOLDING | IR_OPT_CFG | IR_OPT_CODEGEN)

#ifdef MULTIPLICITY
#  define JIT_PL_ADDR(thx, field) \
       ir_ADD_OFFSET((thx), (intptr_t)JIT_PL_FIELD_OFFSET(field))
#else
#  define JIT_PL_ADDR(thx, field) \
       ir_CONST_ADDR(&PL_##field)
#endif

typedef struct {
    ir_ref out_end;
    ir_ref loop_begin;
    ir_ref out_branch_end[2];
} CgBlockInfo;

typedef struct {
    ir_ctx        *ctx;
    const JitFunc *fn;
    JitRegion     *reg;
    U16            max_live;
    ir_ref         thx_ref;
    ir_ref         live_buf;
    ir_ref         saved_curpm_ref;
    ir_ref         entry_tmps_ix_ref;
    bool           fn_has_mortals;
    ir_ref         scratch_iv_slot;
    ir_ref         scratch_sv_slot;
    ir_ref         mc_val_buf;
    ir_ref         pc_val_buf;
    ir_ref         sret_slot;
    ir_ref         anon_val_buf;
    ir_ref         mut_iter_slot;
    ir_ref         kb_sv_slot;
    ir_ref         kb_byte_slot;
    ir_ref         ro_clean_slot;
    const ir_ref  *ro_truthy_vals;
    const ir_ref  *ro_byte_ok;
    const ir_ref  *ro_byte_vals;
    const ir_ref  *ro_qr_ok;
    const U16     *ro_qr_var;
    ir_ref         curpad;
    ir_ref         lo_ref;
    ir_ref         hi_ref;
    ir_ref         iter_av;
    ir_ref         ary_base_ref;
    ir_ref         ary_fill_ref;
    ir_ref         list_base_ref;
    ir_ref         list_cnt_ref;
    ir_ref         dyn_key_buf;
#ifdef ObjectFIELDS
    ir_ref         obj_fields_ref;
    ir_ref         self_obj_ref;
    bool           has_written_obj_field;
#endif
    bool           fn_has_mem_store;
    bool           fn_use_rc_guard;
    bool           fn_has_cold_exits;
    ir_ref        *var_svs;
    ir_ref        *var_entry_vals;
    ir_ref        *val_map;
    CgBlockInfo   *bb_info;
} JitCgCtx;

/* jit_cg_arena.c */
ir_ref  jit_emit_mark_offset_bytes(ir_ctx *ctx, ir_ref mptr);
ir_type jit_ir_to_dstogov_type(JitType t);
ir_ref  jit_emit_cmp(ir_ctx *ctx, JitCmpOp cmp, ir_ref a, ir_ref b);
void    jit_emit_deopt_call_ex(ir_ctx *ctx, ir_ref thx_ref, JitRegion *reg, U16 snap_idx,
                               const JitSnapSpec *sp, ir_ref live_buf,
                               const ir_ref *val_map, ir_ref mut_iter_sv);
void    jit_emit_deopt_call_idx(ir_ctx *ctx, ir_ref thx_ref, JitRegion *reg, U16 snap_idx,
                                const JitSnapSpec *sp, ir_ref live_buf,
                                const ir_ref *val_map);
void    jit_emit_sv_store(ir_ctx *ctx, ir_ref thx_ref, JitRegion *reg, U16 snap_idx,
                          const JitSnapSpec *snap, bool is_nv, ir_ref sv, ir_ref val,
                          ir_ref live_buf, const ir_ref *val_map);
ir_ref  jit_emit_hv_fetch(ir_ctx *ctx, ir_ref thx_ref, JitRegion *reg,
                          const JitIns *ins, const JitSnapSpec *snap,
                          ir_ref hv, ir_ref key_sv, ir_ref target_hek, ir_ref hash_u32,
                          bool is_dyn, ir_ref live_buf, ir_ref scratch_sv_slot,
                          const ir_ref *val_map);

/* jit_cg_ops.c */
void    jit_cg_emit_ins(JitCgCtx *cg, U16 b_idx, const JitBlock *bb,
                        I32 cur, const JitIns *ins);

#endif /* PERL_JIT_CODEGEN_INTERNAL_H */
