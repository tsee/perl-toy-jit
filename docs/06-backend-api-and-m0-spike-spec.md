# Research Artifact 06: `dstogov/ir` Backend Integration & Milestone M0 Spike Specification (v5 — Stabilized)

> **Artifact ID:** `06-backend-api-and-m0-spike-spec.md`  
> **Builds On:** `01-core-baseline-and-rc-stack.md`, `03-strategy-and-backend-selection.md`, `04-perl544-optree-patterns-and-guards.md`, `05-perl-ir-deopt-and-jmpenv-protocol.md`  
> **Status:** Stabilized & empirically verified against live `perl -MO=Concise`, `Devel::Peek`, and `CORE/*.h` (`07-adversarial-review-and-errata.md`).  
> **Stage:** Phase 1 Final Handoff — Concrete Antigravity M0 Implementation Spec (No Implementation Yet)

---

## 1. Backend Call: `dstogov/ir` Sole M0 Backend (`vnmakarov/mir` Plan B Only)

* **Primary (`dstogov/ir`, MIT, pure C, PHP 8.4/8.5 hardened):**
  * Two public headers (`ir.h`, `ir_builder.h`): `ir_init` → builder macros → `ir_build_cfg` → `ir_sccp` → `ir_gcm` → `ir_schedule` → `ir_match` → `ir_assign_virtual_registers` → `ir_compute_dessa_moves` → `ir_reg_alloc` → `ir_emit_code`.
  * ~0.96× `GCC -O2`, native SSA `IR_ADD_OV`/`IR_SUB_OV`/`IR_MUL_OV` + `IR_OVERFLOW` projection, explicit `ir_code_buffer` + `ir_mem_mmap`/`protect`/`unprotect`/`flush` W^X arena helpers, built-in GDB/JIT + Linux `perf` interfaces.
  * **Zero external Lua dependency (OS/ABI-exact emitter generation):** Because `ir_emit_x86.h` depends on OS-specific `dynasm` flags (`-D X64=1` on Linux, `-D X64APPLE=1 -D X64=1` on macOS, `-D X64=1 -D X64WIN=1` on Windows), compile vendored `vendor/ir/dynasm/minilua.c` using Perl's configured C compiler during `make` to emit the exact target header automatically (see `08-m0-implementation-playbook.md §1`).
* **Plan B (`vnmakarov/mir`, MIT, pure C, ~15K–20K LOC, non-SSA pipeline):** Retained strictly as a documented fallback *only if* `dstogov/ir` hits an unforeseen build or W^X blocker in M0.3.

---

## 2. `jit_perl_offsets.h` — `MULTIPLICITY`-Agnostic Bridge & Compile-Time `_Static_assert`s

```c
/* src/jit_perl_offsets.h — compiled directly against target perl.h */
#include "EXTERN.h"
#include "perl.h"
#include <stddef.h>

#if IVSIZE != 8 || NVSIZE != 8
#  error "PerlJIT M0/M1 requires 64-bit IV and IEEE-754 double NV"
#endif

/* Uniform SV offsets (verified against CORE/sv.h: valid for SVt_IV, SVt_PVIV, SVt_NV, SVt_PVNV, SVt_PVMG) */
#define JIT_OFF_SV_ANY      offsetof(SV, sv_any)
#define JIT_OFF_SV_REFCNT   offsetof(SV, sv_refcnt)
#define JIT_OFF_SV_FLAGS    offsetof(SV, sv_flags)
#define JIT_OFF_XPVIV_IV    offsetof(XPVIV, xiv_u.xivu_iv)
#define JIT_OFF_XPVNV_NV    offsetof(XPVNV, xnv_u.xnv_nv)

/* Exact field-width compile-time assertions (prevents silent over-reads like U32 on bool PL_tainting!) */
_Static_assert(sizeof(((SV *)0)->sv_flags)  == 4, "sv_flags must be 32-bit");
_Static_assert(sizeof(((SV *)0)->sv_refcnt) == 4, "sv_refcnt must be 32-bit");
_Static_assert(sizeof(void *)               == 8, "64-bit pointers required");
_Static_assert(sizeof(PL_perldb)            == 4, "PL_perldb must be 32-bit U32");
_Static_assert(sizeof(PL_sig_pending)       == 4, "PL_sig_pending must be 32-bit int");
_Static_assert(sizeof(PL_tmps_ix)           == 8, "PL_tmps_ix must be 64-bit SSize_t");
_Static_assert(sizeof(PL_tmps_floor)        == 8, "PL_tmps_floor must be 64-bit SSize_t");
#ifndef NO_TAINT_SUPPORT
_Static_assert(sizeof(PL_tainting)          == 1, "PL_tainting must be 8-bit bool");
#endif

/* MULTIPLICITY-agnostic interpreter field addressing for dstogov/ir lowering */
#ifdef MULTIPLICITY
#  define JIT_PL_FIELD_ADDR(thx_ref, field) \
       ir_ADD_OFFSET((thx_ref), offsetof(PerlInterpreter, I##field))
#else
#  define JIT_PL_FIELD_ADDR(thx_ref, field) \
       ir_CONST_ADDR(&PL_##field)
#endif
```

**Mandatory `BOOT:` Self-Test (`jit_verify_perl_abi(aTHX)`):**
Allocates real `SVt_IV`, `SVt_PVIV` (`"42" + 0`), `SVt_NV`, `SVt_PVNV`, `SVt_PVAV`, and `SVt_PVOBJ` values and asserts exact pointer equality between Perl's own macros (`&SvIVX(sv)`, `&SvNVX(sv)`, `&SvFLAGS(sv)`, `&SvREFCNT(sv)`, `&PL_curpad`, `&PL_sig_pending`, `&PL_perldb`, `&PL_tainting`, `&PL_stack_sp`, `&PL_markstack_ptr`, `&PL_tmps_ix`, `&PL_tmps_floor`) and `JIT_OFF_*` / `JIT_PL_FIELD_ADDR`—**failing closed (leaving JIT disabled)** on any mismatch.

---

## 3. Stabilized Pattern A Lowering (Kernel 0B, Direct `op_ppaddr = code_fn`)

Target Perl loop hooked directly at **`OP_ENTERITER`** (`entry_op->op_ppaddr = code_fn`):
```perl
my $sum = 0;
for my $i (0 .. $n) {
    $sum += $i;   # OP_ADD with OPf_STACKED
}
```

```text
func @pattern_a_enteriter(thx: PTR [omitted under !MULTIPLICITY]) -> PTR {
bb_entry:
  ; 1. Fast prologue checks (exact verified field widths!)
  perldb  = LOAD_U32  JIT_PL_FIELD_ADDR(thx, perldb)
  taint   = LOAD_U8   JIT_PL_FIELD_ADDR(thx, tainting)        ; #ifndef NO_TAINT_SUPPORT
  dis_thr = LOAD_U32  [CONST_ADDR(&jit_disabled_threads)]
  BR((perldb | taint | dis_thr) != 0, bb_entry_bail_raw, bb_check_rc)

bb_check_rc:
  ; #ifdef PERL_RC_STACK: verify AvREAL(PL_curstack) && PL_curstackinfo->si_stack_nonrc_base == 0
  ; (else -> bb_entry_bail_raw)

  ; 2. Peek 2 bound SVs above live TOPMARK (emp. verified via perl -MO=Concise!) — NO POP YET
  sp      = LOAD_PTR  JIT_PL_FIELD_ADDR(thx, stack_sp)
  sbase   = LOAD_PTR  JIT_PL_FIELD_ADDR(thx, stack_base)
  mptr    = LOAD_PTR  JIT_PL_FIELD_ADDR(thx, markstack_ptr)
  mark    = LOAD_I32  [mptr]
  BR((sp - (sbase + mark * 8)) != 16, bb_entry_bail, bb_peek_bounds)

bb_peek_bounds:
  sv_lo   = LOAD_PTR  [sp - 8]
  sv_hi   = LOAD_PTR  [sp]
  curpad  = LOAD_PTR  JIT_PL_FIELD_ADDR(thx, curpad)
  sv_sum  = LOAD_PTR  [curpad + padix($sum) * 8]

  ; 3. Verified SvFLAGS + SvREFCNT == 1 aliasing guard (allows const READONLY & CoW dualvar reads!)
  GUARD_SV_IV(sv_lo, bb_entry_bail)                           ; (flags & READ_IV_MASK) == SVf_IOK
  GUARD_SV_IV(sv_hi, bb_entry_bail)
  GUARD_SV_WRITABLE_IV(sv_sum, bb_entry_bail)                 ; (flags & WRITE_MASK) == (SVt_IV|SVf_IOK|SVp_IOK)
  BR(LOAD_U32([sv_sum + JIT_OFF_SV_REFCNT]) != 1, bb_entry_bail, bb_unbox)

bb_unbox:
  ; 4. Uniform SvANY unboxing (valid for SVt_IV, SVt_PVIV, SVt_PVNV!) + guard hi < IV_MAX
  lo      = UNBOX_IV  sv_lo                                   ; [sv_lo->sv_any + JIT_OFF_XPVIV_IV]
  hi      = UNBOX_IV  sv_hi
  BR(CMP_I64_EQ(hi, IV_MAX), bb_entry_bail, bb_pop_and_go)    ; matches pp_enteriter LAZYSV fallback!

bb_pop_and_go:
  sum0    = UNBOX_IV  sv_sum                                  ; uniform SvANY load
  ; 5. All guards passed -> POPMARK + pop 2 clean guarded non-ROK IVs (#ifdef PERL_RC_STACK safe)
  CALL_HELPER(jit_enteriter_pop_2_clean_ivs, thx)
  BR(CMP_I64_LE(lo, hi), bb_loop, bb_exit_unchanged)

bb_loop:
  i       = PHI(bb_pop_and_go: lo,   bb_inc: i_next)
  sum     = PHI(bb_pop_and_go: sum0, bb_inc: sum_next)

  ; 6. Check PL_sig_pending (I32) at TOP of loop body BEFORE any body mutation
  sig     = LOAD_I32  JIT_PL_FIELD_ADDR(thx, sig_pending)
  BR(CMP_NE(sig, 0), bb_deopt_sig, bb_body)

bb_body:
  sum_next = ADD_I64_OVF(sum, i, bb_deopt_ovf_add)            ; dstogov/ir IR_ADD_OV + IR_OVERFLOW
  BR(CMP_I64_EQ(i, hi), bb_exit_ok, bb_inc)

bb_inc:
  i_next  = ADD_I64_WRAP(i, 1)                                ; guaranteed no overflow since i < hi < IV_MAX!
  JMP(bb_loop)

bb_exit_ok:
  ; 7. Single uniform SvANY store outside loop -> THEN cold FREETMPS with updated PL_curcop
  STORE_SV_IV(sv_sum, sum_next)                               ; [sv_sum->sv_any + JIT_OFF_XPVIV_IV] = sum_next
  JMP(bb_exit_unchanged)

bb_exit_unchanged:
  t_ix    = LOAD_I64  JIT_PL_FIELD_ADDR(thx, tmps_ix)
  t_fl    = LOAD_I64  JIT_PL_FIELD_ADDR(thx, tmps_floor)
  BR(CMP_I64_GT(t_ix, t_fl), bb_exit_freetmps, bb_ret_ok)

bb_exit_freetmps:                                             ; cold: sets PL_curcop/PL_op then Perl_free_tmps
  CALL_HELPER(jit_exit_free_tmps, thx, CONST_ADDR(reg))
  JMP(bb_ret_ok)

bb_ret_ok:
  RET_OP(CONST_ADDR(reg->exit_op))                            ; op_next after OP_LEAVELOOP

bb_entry_bail_raw:                                            ; cold: threads/debugger/taint -> no counter write!
  op = CALL_HELPER(CONST_ADDR(reg->orig_ppaddr), thx)
  RET_OP(op)

bb_entry_bail:                                                ; cold: increments deopt_count, restores at threshold
  op = CALL_HELPER(jit_entry_bailout, thx, CONST_ADDR(reg))
  RET_OP(op)

bb_deopt_sig:                                                 ; cold: rebuilds CXt_LOOP_LAZYIV|CXp_FOR_PAD,
  ; live_vals = { sum, i, hi }                                ; invokes PERL_ASYNC_CHECK(), resumes first body op
  op = CALL_HELPER(jit_deopt_materialize, thx, CONST_ADDR(&snap_sig), &live_vals)
  RET_OP(op)

bb_deopt_ovf_add:                                             ; cold: materializes sum into PL_curpad, pushes
  ; live_vals = { sum, i, hi }                                ; DEOPT_DEST_STACK_PAD_SV($sum) + STACK_IV(i)
  op = CALL_HELPER(jit_deopt_materialize, thx, CONST_ADDR(&snap_ovf_add), &live_vals)
  RET_OP(op)
}
```

---

## 4. Milestone M0 Spike Workspace & Step-by-Step Plan

### 4.1 Repository Layout
```text
perl5-jit-xs/
├── AGENTS.md                        # Copy from Perl-JIT-Research/AGENTS.md
├── docs/                            # Copy of Perl-JIT-Research INDEX.md + Artifacts 01–08
├── Makefile.PL                      # Detects Perl version, PERL_RC_STACK, MULTIPLICITY, arch, ASan
├── lib/Perl/JIT.pm                  # Minimal XS loader, PERL_JIT_THRESHOLD, disable()
├── src/
│   ├── JIT.xs                       # BOOT ABI check, PL_rpeep + PL_opfreehook, CLONE, call_atexit
│   ├── jit_perl_offsets.h           # offsetof(), _Static_assert widths, JIT_PL_FIELD_ADDR, ABI self-test
│   ├── jit_runtime.h / .c           # JitRegion table + opfree eviction, 32 MB capped bump arena,
│   │                                # jit_profile_trampoline, jit_entry_bailout (deopt_count),
│   │                                # jit_enteriter_pop_2_clean_ivs, jit_exit_free_tmps,
│   │                                # jit_deopt_materialize (OPf_STACKED + CXt_LOOP_LAZYIV + ASYNC_CHECK)
│   └── jit_codegen_ir.c             # dstogov/ir lowering (ARM64 W^X safe unprotect/emit/flush/protect)
├── vendor/
│   └── ir/                          # Pinned dstogov/ir C sources + dynasm/minilua.c (emits OS-exact ir_emit_*.h)
├── t/
│   ├── 00-abi-offsets.t             # BOOT ABI assertions across SVt_IV/SVt_PVIV/SVt_NV/SVt_PVNV/AV/PVOBJ
│   ├── 01-jmpenv.t                  # T0.1 & T0.2 (eval/try/catch across JIT frame + lexical flush)
│   ├── 02-rc-stack-and-lifecycle.t  # T0.3, T0.4, T0.5, T0.6 (-DPERL_RC_STACK, 10k eval, -T, deopt breaker)
│   ├── 03-deopt-overflow.t          # T1.1 (OPf_STACKED & OPpTARGET_MY IV_MAX -> NV, hi == IV_MAX fallback)
│   ├── 04-signals-and-perldb.t      # T1.4 & T1.5 (SIGALRM exact sum, perl -d, complex bounds, mortal exit)
│   ├── 05-dualvar-aliasing-magic.t  # T1.2 & T1.3 (const 0, PVIV bound, 1.5 float, CoW, alias, tie, overload)
│   └── 06-arithmetic-edge-cases.t   # T1.6 (use integer wrap, IV_MIN/-1, NV div, floor mod, NaN)
└── bench/
    ├── m0_loop_bench.pl             # Dumbbench: Pattern A steady-state ns/iter & compile latency
    └── macro_baseline.pl            # Real-world macro suite (JSON decode, Moo hash-OO, tree walk)
```

### 4.2 Strictly Gated M0 Steps
1. **M0.1 — XS Harness & ABI Self-Test (`t/00-abi-offsets.t`):** Chain `PL_rpeep` + `PL_opfreehook`, add `CLONE` + `Perl_call_atexit` teardown, verify `jit_verify_perl_abi(aTHX)` and `_Static_assert`s across classic threaded, `-DPERL_RC_STACK -DDEBUGGING`, and `!MULTIPLICITY`.
2. **M0.2 — Runtime Safety Layer (`jit_runtime.c`):** Implement `JitRegion` hash table + `PL_opfreehook` eviction, 32 MB capped bump arena (ARM64 W^X Rule W-1), `jit_profile_trampoline`, `jit_entry_bailout`, `jit_enteriter_pop_2_clean_ivs`, `jit_exit_free_tmps`, `jit_sv_setiv_safe`/`jit_sv_setnv_safe`, and `jit_deopt_materialize`.
3. **M0.3 — `dstogov/ir` Smoke Kernels (`jit_codegen_ir.c`):** Vendor pinned `dstogov/ir` (generating OS-exact `ir_emit_*.h` via vendored `minilua.c`) and implement **Kernel 0A** (`JMPENV` croak after register update + `FLUSH_DIRTY_STATE`) and **Kernel 0B** (Pattern A loop following §3 directly via `entry_op->op_ppaddr = code_fn`). *(Invoke Plan B `vnmakarov/mir` ONLY if `dstogov/ir` hits an unresolvable build/W^X blocker.)*
4. **M0.4 — Torture-Test Gate (`t/00`–`t/06`):** 100% pass across classic threaded, `-DPERL_RC_STACK -DDEBUGGING`, `!MULTIPLICITY`, and ASan/Valgrind.
5. **M0.5 — `Dumbbench` Gate & Macro-Benchmark Seed:** Verify **≥5× speedup** on Kernel 0B at `$n = 100_000` and **< 2 ms** compile latency; record baseline numbers on `bench/macro_baseline.pl` to guide M2/M3.
