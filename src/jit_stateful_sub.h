#ifndef PERL_JIT_STATEFUL_SUB_H
#define PERL_JIT_STATEFUL_SUB_H

#include "jit_runtime.h"

/* Compile a 0..4-arg stateful Perl sub or CvCLONED closure (DAG or prologue +
 * compiled loop) into a direct JitStatefulSubFn stored in a JitRegion owned by slot. */
JitRegion *jit_compile_stateful_sub(pTHX_ JitSubSlot *slot, CV *sample_cv);

/* M20: Compile (or attach to existing JitSubSlot) a standalone stateful sub
 * invoked from interpreted Perl via top-level entersub / jit_profile_trampoline. */
JitRegion *jit_compile_stateful_sub_entry(pTHX_ JitEntry *entry);

#endif /* PERL_JIT_STATEFUL_SUB_H */
