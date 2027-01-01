#ifndef PERL_JIT_STATEFUL_SUB_H
#define PERL_JIT_STATEFUL_SUB_H

#include "jit_runtime.h"

/* Compile a 0-arg stateful Perl sub (loop-free DAG or prologue + compiled loop)
 * into a direct JitStatefulSubFn stored in a JitRegion owned by slot. */
JitRegion *jit_compile_stateful_sub(pTHX_ JitSubSlot *slot);

#endif /* PERL_JIT_STATEFUL_SUB_H */
