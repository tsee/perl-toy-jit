#ifndef PERL_JIT_FRONTEND_H
#define PERL_JIT_FRONTEND_H

#include "EXTERN.h"
#include "perl.h"
#include "jit_ir.h"
#include "jit_runtime.h"

bool jit_frontend_build_ir(pTHX_ OP *entry_op, JitFunc *fn, JitRejectInfo *rej);

#endif /* PERL_JIT_FRONTEND_H */
