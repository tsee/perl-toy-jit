#ifndef PERL_JIT_MAPGREP_H
#define PERL_JIT_MAPGREP_H

#include "jit_runtime.h"

/* M25: Compile native map { ... } and grep { ... } loops from OP_MAPSTART / OP_GREPSTART. */
JitRegion *jit_compile_mapgrep_entry(pTHX_ JitEntry *entry);

#endif /* PERL_JIT_MAPGREP_H */
