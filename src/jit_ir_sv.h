#ifndef PERL_JIT_IR_SV_H
#define PERL_JIT_IR_SV_H

#include "jit_runtime.h"
#include "jit_perl_offsets.h"
#include "ir.h"
#include "ir_builder.h"

/*
 * Shared dstogov/ir SV primitive emitters used across all three JIT compilers
 * (loop JIT in jit_cg_ops.c, stateless sub-JIT in jit_sub.c, and stateful
 * sub-JIT in jit_stateful_sub.c). Keeping SV flag masks, container guards,
 * truthiness, unboxing, and hash/array probes in one module prevents semantic
 * drift and prepares a clean base for M17 (N-arg stateful subs) and M18
 * (method PICs, CvCLONED closures, and isa/blessed/reftype intrinsics).
 */

typedef void (*JitSvFailFn)(ir_ctx *ctx, void *fail_ctx);

typedef struct {
    ir_ctx     *ctx;
    ir_ref      thx_ref;
    JitSvFailFn emit_fail;
    void       *fail_ctx;
} JitSvEmit;

/* Convert I64 to double, failing if |iv| > 2^53 (exact IEEE-754 integer bound). */
ir_ref jit_sv_emit_i64_to_f64_exact(const JitSvEmit *e, ir_ref iv);

/* Unbox a clean IV (allowing SVf_POK stringified ints; rejecting NV/magic/refs/UV). */
ir_ref jit_sv_emit_unbox_iv(const JitSvEmit *e, ir_ref sv);

/* Unbox a clean NV (allowing SVf_POK stringified nums), optionally accepting clean IVs. */
ir_ref jit_sv_emit_unbox_nv(const JitSvEmit *e, ir_ref sv,
                            bool allow_iv, bool check_53bit);

/* Perl SV boolean truthiness (undef/no/yes/IV/NV/PV/cleared-undef/non-obj ROK). */
ir_ref jit_sv_emit_truthy(const JitSvEmit *e, ir_ref sv);

/* Dereference a plain HV or AV reference (guarding SVf_ROK, SVs_GMG, SVf_AMAGIC).
 * When check_amg_table is TRUE, stashes with SVf_AMAGIC are checked via
 * jit_stash_allows_direct_deref() so string-overloaded classes deref natively;
 * when FALSE, SVf_AMAGIC fails directly to keep tight inner loops call-free. */
ir_ref jit_sv_emit_rv_to_container(const JitSvEmit *e, ir_ref sv,
                                   bool is_hv, bool is_write,
                                   bool check_amg_table);

/* Validate a lexical pad/outer HV or AV container. */
ir_ref jit_sv_emit_pad_container(const JitSvEmit *e, ir_ref sv, bool is_hv);

/* Array element fetch ($av->[$idx]), unsigned bounds check + negative fail. */
ir_ref jit_sv_emit_av_fetch(const JitSvEmit *e, ir_ref av, ir_ref idx,
                            bool is_defer, bool is_write);

/* Array length (fill + 1, or fill >= 0 when want_bool) and max index ($#av). */
ir_ref jit_sv_emit_av_len(const JitSvEmit *e, ir_ref av, bool want_bool);
ir_ref jit_sv_emit_av_fill(const JitSvEmit *e, ir_ref av);

/* Constant shared-HEK hash fetch or exists with 4-step inline probe + fallback. */
ir_ref jit_sv_emit_hv_fetch_const(const JitSvEmit *e, ir_ref hv, SV *ksv,
                                  ir_ref scratch_sv_slot, bool is_exists);

/* Fast inline IV / 0..1-byte PV pad-SV stores returning IR_BOOL (0 => deopt). */
ir_ref jit_sv_emit_store_iv_fast(ir_ctx *ctx, ir_ref thx_ref,
                                 ir_ref dst_sv, ir_ref iv_val);
ir_ref jit_sv_emit_store_sv_fast(ir_ctx *ctx, ir_ref thx_ref,
                                 ir_ref dst_sv, ir_ref src_sv);

/* Perl 5.44 type / OO predicate intrinsics: isa, blessed, reftype (M18c + M22). */
ir_ref jit_sv_emit_isa(const JitSvEmit *e, ir_ref sv, ir_ref class_sv,
                       ir_ref tmp_iv_slot, ir_ref ic_ref);
ir_ref jit_sv_emit_is_blessed(const JitSvEmit *e, ir_ref sv);
ir_ref jit_sv_emit_reftype_eq(const JitSvEmit *e, ir_ref sv, U32 target_svtype,
                              bool is_ne, const COP *cop);
ir_ref jit_sv_emit_blessed(const JitSvEmit *e, ir_ref sv, ir_ref targ_sv);
ir_ref jit_sv_emit_reftype(const JitSvEmit *e, ir_ref sv, ir_ref targ_sv);

#endif /* PERL_JIT_IR_SV_H */
