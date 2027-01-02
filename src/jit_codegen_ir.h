#ifndef PERL_JIT_CODEGEN_IR_H
#define PERL_JIT_CODEGEN_IR_H

#include "EXTERN.h"
#include "perl.h"
#include "jit_runtime.h"

struct _ir_ctx;

typedef void (*JitKernel0AFn)(
#ifdef MULTIPLICITY
    pTHX_
#endif
    SV *sv, IV new_val, const char *msg
);

JitKernel0AFn jit_get_kernel_0a(void);
void         *jit_codegen_emit_ir(struct _ir_ctx *ctx, const char *label);
uint32_t      jit_codegen_cpu_mflags(void);
int32_t       jit_emit_slot_0arg_fast(struct _ir_ctx *ctx, int32_t thx_ref,
                                      const JitPerlCallRuntime *rt,
                                      int32_t out_slot, int32_t sret_slot,
                                      bool is_tail, bool save_sf);
int32_t       jit_emit_slot_fast(struct _ir_ctx *ctx, int32_t thx_ref,
                                 const JitPerlCallRuntime *rt,
                                 int32_t out_slot, int32_t sret_slot,
                                 int32_t pc_val_buf, int32_t mut_iter_slot,
                                 bool is_tail, bool save_sf);
int32_t       jit_emit_method_pic_fast(struct _ir_ctx *ctx, int32_t thx_ref,
                                       const JitPerlCallRuntime *rt,
                                       int32_t out_slot, int32_t sret_slot,
                                       int32_t pc_val_buf, int32_t mut_iter_slot,
                                       bool save_sf);

#endif /* PERL_JIT_CODEGEN_IR_H */
