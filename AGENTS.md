# AGENTS.md — Perl 5 XS JIT Compiler (`Perl::JIT`)

For general development practices, see ../AGENTS.md as well.

---

## 1. Mission & Non-Negotiable Architecture

We are building an **incremental, CPAN-compatible JIT compiler for Perl 5.44+** shipped as a **pure-C XS module** (no fork of `Perl/perl5`).

* **No core fork & direct `op_ppaddr` dispatch:** Use `PL_rpeepp` **only** to attach `jit_profile_trampoline` to candidate entry ops; compile lazily at runtime (`PERL_JIT_THRESHOLD`, default `50` in M1, `1` in M0/tests) and hot-swap **`entry_op->op_ppaddr = compiled_code_fn`** directly (`OP* (*)(pTHX)` — zero hot-path hash-table lookup). Keep `op_type`, flags, child links, and the original optree untouched for deoptimization, `B::*`, and `Perl::JIT::disable()`.
* **Decoupled middle-end + single pure-C backend:** Lower post-peephole optrees into our small CFG-SSA **Perl-IR** (`docs/05-perl-ir-deopt-and-jmpenv-protocol.md`), then lower to **`dstogov/ir`** (sole M0 backend; compile vendored `vendor/ir/dynasm/minilua.c` with Perl's C compiler at build time to generate the OS/ABI-specific `ir_emit_x86.h` / `ir_emit_aarch64.h` — see `docs/08-m0-implementation-playbook.md`; `vnmakarov/mir` is Plan B *only* if blocked in M0.3). **Do NOT roll a custom assembler or register allocator.**
* **Full CI build matrix (mandatory on every milestone, using unstripped debug builds in `/home/steffenm/src/perl5-builds/5.44-*`):**
  1. Stock Perl 5.44 (classic non-RC stack, threaded `MULTIPLICITY`),
  2. `-DPERL_RC_STACK -DDEBUGGING` Perl 5.44 build,
  3. Non-threaded (`!MULTIPLICITY`) Perl 5.44 build,
  4. AddressSanitizer (`5.44-asan`) and Perl-specific Valgrind (`tools/run-valgrind.pl` with `PERL_DESTRUCT_LEVEL=2` and `tools/perl-valgrind.supp`).
* **Benchmark-gated discipline:** Gate every milestone with `Dumbbench`. Seed a real-world macro-benchmark suite (`bench/macro_baseline.pl`: pure-Perl JSON decode, blessed-hash `Moo` accessors, tree walk) at M0.5 so M2–M3 target real Perl bottlenecks, not just numeric loops.

---

## 2. Hard Correctness Invariants (Empirically Verified Against `CORE/*.h` — Never Violate)

1. **Uniform `SvANY` Access & Verified `SvFLAGS` Bitmasks (`docs/05 §3`):**
   * **NEVER** access `sv->sv_u.svu_iv` directly. ALL `IV`/`NV` reads and inline writes use **`SvANY(sv) + JIT_OFF_XPVIV_IV`** and **`SvANY(sv) + JIT_OFF_XPVNV_NV`** (valid uniformly across `SVt_IV`, `SVt_PVIV`, `SVt_NV`, `SVt_PVNV`, `SVt_PVMG`).
   * **Read masks (NEVER include `SVf_THINKFIRST` or `SVf_AMAGIC`!):**
     * Signed IV (general): `(SvFLAGS(sv) & (SVf_IOK | SVf_IVisUV | SVf_ROK | SVs_GMG)) == SVf_IOK` (permits `const` `READONLY|PROTECT` and CoW dualvars; rejects `SVp_IOK`-only truncated floats like `1.5`, `UV`, `ROK`/overloaded objects, and get-magic).
     * Signed IV (`OP_ENTERITER` bounds): `(SvFLAGS(sv) & (SVf_IOK | SVf_NOK | SVf_IVisUV | SVf_ROK | SVs_GMG | SVs_OBJECT | SVs_RMG)) == SVf_IOK` (additionally excludes `SVf_NOK` dualvars, blessed objects, and random-magic SVs so `rpp_popfree_2_NN()` cannot fire `DESTROY`/`svt_free` and negative bounds match `S_outside_integer`).
     * Float NV: `(SvFLAGS(sv) & (SVf_NOK | SVf_ROK | SVs_GMG)) == SVf_NOK`.
   * **Fast in-place write masks:** Exact full-word equality `SvFLAGS(sv) == (SVt_IV | SVf_IOK | SVp_IOK)` (or `SVt_NV | SVf_NOK | SVp_NOK`) — automatically rejects `SVf_THINKFIRST`, `SVs_GMG`/`SMG`, `SVs_PADSTALE`, `SVs_PADTMP`, `SVs_TEMP`, `SVf_UTF8`, `SVf_BREAK`, and future flags — PLUS **`SvREFCNT(sv) == 1`** on every written `PAD_PRIVATE_LEXICAL` (or `1 + (sv_lo == sv) + (sv_hi == sv)` pre-pop under `PERL_RC_STACK`, proving zero inter-pad or external `\$var` aliasing). Otherwise call `jit_sv_setiv_safe` / `jit_sv_setnv_safe`.
2. **Prologue Guards, Exact Field Widths & `!MULTIPLICITY` (`docs/05 §2`, `docs/06 §2`):**
   * Check `PL_perldb == 0` (`U32`), `PL_tainting == 0` (**1-byte `U8`**, `#ifndef NO_TAINT_SUPPORT`), `jit_disabled_threads == 0` (`U32`), and (under `#ifdef PERL_RC_STACK`) `AvREAL(PL_curstack) && PL_curstackinfo->si_stack_nonrc_base == 0`. On failure, branch to `bb_entry_bail_raw` (NO `deopt_count` write!) → `orig_ppaddr(aTHX)`.
   * Address interpreter fields via `JIT_PL_FIELD_ADDR(thx, field)` (`[thx + offset]` under `MULTIPLICITY`, `[&PL_field]` under `!MULTIPLICITY`). Enforce `STATIC_ASSERT_DECL` on all field widths (including `Stack_off_t`) and run `jit_verify_perl_abi(aTHX)` in `BOOT:` (fail closed on mismatch).
   * Missing entry in Phase-A lookup must `Perl_croak`—never silently return `PL_op->op_next`.
3. **Pattern A (`OP_ENTERITER`) Strict Whitelist & Peek-Before-Pop Stack Contract (`docs/04 §2`, `docs/06 §3`):**
   * Strict opcode/flag whitelist only (reject unknown ops/flags such as `OP_PUSHDEFER`, `OP_ENTERTRYCATCH`, `OPpPAD_STATE`).
   * Verify exact `enteriter->op_flags == (OPf_WANT_VOID | OPf_KIDS | OPf_STACKED)` (rejects non-void `do {}`/`eval {}`/`sub {}` tail loops and `OPf_PARENS` multi-var), `enteriter->op_private == OPpLVAL_INTRO` (loop-scoped `my $i`, rejecting `OPpOUR_INTRO`/`OPpITER_REVERSED`/`OPpITER_DEF`), `enteriter->op_targ != 0`, `iter->op_targ == 0 && iter->op_private == 0`, `(leaveloop->op_flags & OPf_WANT) == OPf_WANT_VOID`, range child tree with live `OP_PUSHMARK` and 2 bound subtrees (not `OP_PADAV`/`OP_RV2AV`), and zero writes/`\$i` to `$i` in the body.
   * Peek `(PL_stack_sp - (PL_stack_base + TOPMARK)) == 2`, peek `sv_lo`/`sv_hi`, guard `JIT_SV_READ_BOUND_IV_*`, unbox, and **guard `lo > IV_MIN + 1024 && hi > IV_MIN + 1024 && hi < IV_MAX`** (matches `S_outside_integer` near `IV_MIN` on 64-bit Perl and prevents `lazyiv.cur = cur_i + 1` signed wraparound at `IV_MAX`) BEFORE popping. On failure, call `jit_entry_bailout` (`deopt_count` breaker → restore `orig_ppaddr` at threshold 16) with stack/markstack untouched.
   * Only after all entry guards pass, call `jit_enteriter_pop_2_clean_ivs(aTHX)` (`POPMARK` + `#ifdef PERL_RC_STACK`-safe pop of 2 clean non-ROK/non-OBJECT/non-RMG IVs).
4. **Exact 6-Step Deoptimization & Outer-Mortal Preservation (`docs/05 §4`):**
   * Centralize ALL deoptimization in plain-C `jit_deopt_materialize`.
   * Order: (1) while `PL_curcop` still holds the outer pre-loop `COP` (so `blk_oldcop` is exact!), set `PL_op = (OP*)snap->loop_op` and rebuild `CXt_LOOP_LAZYIV | CXp_FOR_PAD` via `cx_pushblock(..., GIMME_V, ...)` + **`PL_curpad[loop_iter_padix] = newSViv(cur_i)`** (fresh refcnt=1 so `Perl_cx_poploop` never UAFs `itersave`!) + `cx_pushloop_for` + `lazyiv.cur = cur_i + 1` BEFORE pushing expression operands; (2) restore `PL_curcop = snap->resume_cop`; (3) materialize dirty pad slots; (4) push mid-expression stack operands (**`DEOPT_DEST_STACK_PAD_SV`** for `OPf_STACKED` LHS!); (5) call `PERL_ASYNC_CHECK()` directly if `snap->check_signals` (handles single-stmt Pattern C `ex-nextstate`); (6) return `snap->resume_op`.
   * Check `PL_sig_pending` (`I32`) at the **top of `bb_loop` before any body mutation**.
   * On normal loop exit, flush dirty accumulators **FIRST** and return `reg->exit_op` directly without calling `Perl_free_tmps` (pure M0/M1 loops allocate zero mortals, and freeing down to outer `PL_tmps_floor` would UAF pre-loop mortals!). Future M2+ loops that allocate mortals must save `entry_tmps_ix` and never free below it.
5. **Perl Arithmetic & Loop-Local `my` Rules (`docs/04 §2`):**
   * Separate `OP_ADD` (`ADD_I64_OVF`) from `use integer` `OP_I_ADD` (`ADD_I64_WRAP`); `OP_DIVIDE` is always `NV`; guard `OP_I_DIVIDE`/`OP_I_MODULO` against `b == 0 || (a == IV_MIN && b == -1)` (`SIGFPE`); never lower `OP_MODULO` to C `%`; preserve `NaN` ordering in `CMP_F64`.
   * Allow loop-body `my $tmp` (`OPpLVAL_INTRO`) only if definitely-assigned-before-read (dead at backedge, never materialized on exit).
6. **`JMPENV`, ARM64 W^X, & Lifecycle (`docs/05 §6–§7`):**
   * Zero unmanaged native resources across `MAY_THROW` callouts; mandatory `FLUSH_DIRTY_STATE` beforehand; never emit `JMPENV_PUSH` in hot JIT frames; 16-byte stack alignment + frame pointers.
   * **ARM64 W^X Rule (W-1):** Zero Perl API or `MAY_THROW` calls between `ir_mem_unprotect` and `ir_mem_protect`; always call `ir_mem_flush` before `ir_mem_protect`.
   * Chain `PL_opfreehook` (evict freed `OP*`), export `CLONE` (`jit_disabled_threads = 1`), check `jit_disabled_threads` in `PL_rpeepp`/`jit_profile_trampoline`/`PL_opfreehook` with mutex-protected `OP*` table, cap bump executable arenas at `PERL_JIT_MAX_CODE_MB` (32 MB), and teardown via `Perl_call_atexit` (skip if `aTHX != owner_thx`) restoring all `op_ppaddr` before unmapping (never unmap in `END`, and never unmap if `jit_disabled_threads != 0`).
5. **M0.1:** XS harness (`PL_rpeepp`, `PL_opfreehook`, `CLONE`, `Perl_call_atexit`), `jit_perl_offsets.h` (`STATIC_ASSERT_DECL`s + `jit_verify_perl_abi` in `BOOT:`), `t/00-abi-offsets.t` passing on all 3 Perl build configs.
6. **M0.2:** `jit_runtime.c` (`JitRegion` + `opfree` eviction, 32 MB bump arena with W^X Rule W-1, `jit_profile_trampoline`, `jit_entry_bailout`, `jit_enteriter_pop_2_clean_ivs`, safe SV write-backs, 6-step `jit_deopt_materialize`).
3. **M0.3:** Vendor pinned `dstogov/ir` (compiling `minilua.c` via `Makefile.PL` per `docs/08-m0-implementation-playbook.md`); implement Kernel 0A (`JMPENV` croak) & Kernel 0B (direct `op_ppaddr` Pattern A loop).
4. **M0.4:** Pass `t/00` through `t/06` via `tools/run-hermetic-tests.pl` (`docs/09-hermetic-test-environment.md`) across classic threaded, `-DPERL_RC_STACK -DDEBUGGING`, `!MULTIPLICITY`, and ASan/Valgrind (zero `STDERR` VM/sanitizer diagnostics), and seed the offline CPAN snapshot parity harness (`--parity`).
5. **M0.5:** Verify **≥5× speedup** on Tier A `a_pattern_a_sum_100k` (`< 2 ms` compile latency, 100% output digest parity) via `bench/run-benchmarks.pl` (`docs/10-benchmark-suite-design.md`) and capture baseline JSON across Tiers A–E before starting M1.
