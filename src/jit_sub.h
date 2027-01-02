#ifndef PERL_JIT_SUB_H
#define PERL_JIT_SUB_H

#include "EXTERN.h"
#include "perl.h"
#include "jit_runtime.h"

JitRegion        *jit_compile_sub_entry(pTHX_ JitEntry *entry);
JitStatefulSubFn  jit_sub_compile_slot_adapter(pTHX_ JitRegion *sub_reg);

#endif /* PERL_JIT_SUB_H */
