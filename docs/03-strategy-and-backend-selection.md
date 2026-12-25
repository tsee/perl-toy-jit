# Research Artifact 03: High-Level Strategy, Copy-and-Patch Evaluation & Backend Selection (v4 — Stabilized)

> **Artifact ID:** `03-strategy-and-backend-selection.md`  
> **Builds On:** `01-core-baseline-and-rc-stack.md`, `02-prior-art-and-architecture-taxonomy.md`  
> **Status:** Stabilized after 3 empirical audit passes (`07-adversarial-review-and-errata.md`).  
> **Stage:** Phase 1 — Strategic Architectural Calls & Backend Selection (No Implementation Yet)

---

## 1. Five Locked Strategic Calls

Given a **tiny team**, **mandatory CPAN/XS compatibility**, **no core fork**, and **incremental, benchmark-validated milestones**, five strategic calls govern the project:

### Call 1: XS Module With Lazy Runtime Compilation & Direct `op_ppaddr` Dispatch
* **Mechanism:**
  * Use `PL_rpeepp` **only** to register candidate entry ops with a lightweight Phase-A counter stub (`jit_profile_trampoline`)—never compile eagerly inside `PL_rpeepp` (avoids snapshotting stale optrees if another XS module chains `PL_rpeepp` or mutates ops in `CHECK`/`INIT`, and protects CLI startup on cold scripts).
  * Compile lazily on entry #50 at runtime (configurable via `PERL_JIT_THRESHOLD`, default `50` in M1, `1` in M0/tests) and **hot-swap `entry_op->op_ppaddr = compiled_code_fn` directly** (exact `OP* (*)(pTHX)` signature — **zero hot-path hash-table lookup**).
  * Keep `op_type`, flags, child links, and the original optree untouched for deoptimization, `B::Deparse`, `B::Concise`, and `Perl::JIT::disable()`. Chain `PL_opfreehook` for safe `OP*` slab-reuse eviction and add a `deopt_count` circuit-breaker (permanently restoring `orig_ppaddr` if a polymorphic hot spot bails out repeatedly).
* **Why this wins:** Zero core-fork mortality, ~100% CPAN/XS compatibility across stock Perl 5.38–5.45+ (threaded & non-threaded, classic & `PERL_RC_STACK`), and zero dispatch-table tax on short loops and small M3 functions.

### Call 2: Region / Subroutine Compilation Over Post-Peephole Optrees (Not a Tracing JIT)
* Compile **structured hot regions** via a tiny, printable CFG-SSA **Perl-IR** rather than building a trace recorder. `Perl_peep` already provides a resolved CFG (`op_next` + `LOGOP->op_other`), pre-resolved pad targets (`OPpTARGET_MY` / `OPf_STACKED`), and core super-ops (`OP_MULTIDEREF`, `OP_MULTICONCAT`, `OP_MULTIPARAM`).

### Call 3: Hybrid Specialization & Real-World Workload Focus
* **Dynamic speculative guards first:** Accelerates unmodified Perl and CPAN immediately.
* **Avoid the numeric-loop mirage:** Pure arithmetic loops are <5% of real Perl applications; real Perl apps spend most of their CPU in **hash lookups (`OP_MULTIDEREF`)**, **subroutine/method call overhead**, and **string/regex ops**.
  * Treat M0/M1 numeric loops strictly as correctness & plumbing harnesses.
  * Seed a **real-world macro-benchmark suite** (pure-Perl JSON decode, blessed-hash `Moo` accessor loop, recursive tree walk) at the end of M0 so M2–M3 are gated on realistic Perl workloads.
  * Prioritize **blessed-hash OO (`$self->{const_key}` via `OP_MULTIDEREF` shared-`HEK` lookups)** as M2 Priority 1 ahead of `feature 'class'` (`SVt_PVOBJ`).
  * Layer optional backwards-compatible lexical typing (`XS::Parse::Keyword` / attributes) in M4 as a **Tier-2 accelerator** feeding trusted static facts into the same IR.

### Call 4: Decouple Perl-IR From Codegen — Start M0 With `dstogov/ir` Only
* Keep Perl semantics (uniform `SvANY` unboxing, `SvREFCNT == 1` aliasing guards, `PAD_IS_OBJECT_FIELD` barriers, deopt snapshots, `PERL_RC_STACK` & `JMPENV` safety) in Perl-IR.
* **Do NOT roll a custom assembler/regalloc, and do NOT pay the dual-backend M0 tax:** **`dstogov/ir`** already leads on peak loop codegen (~0.96× vs ~0.70× `GCC -O2`), native SSA alignment with Perl-IR (`IR_ADD_OV` + `IR_OVERFLOW`), explicit `ir_code_buffer` / W^X arena helpers, built-in GDB/`perf` JIT profiling, and PHP 8.4/8.5 production hardening. Build M0 directly on **`dstogov/ir`**, retaining **`vnmakarov/mir`** strictly as a documented Plan B fallback if `dstogov/ir` hits an unexpected build/W^X blocker in M0.3.

### Call 5: Scope M3 v1 Inlining Strictly to Pure Leaf Subs & Getters
* Avoid mid-callee `CXt_SUB` frame synthesis (`blk_sub.olddepth`, pad-depth recursion swaps, `SAVEFREESV` unwinds) in M3 v1. Restrict initial inlining to **pure leaf subs and `class`/hash getters** where any guard failure happens before observable mutation and side-exits cleanly back to the caller's `OP_ENTERSUB`.

---

## 2. Evaluation of Copy-and-Patch for a Perl XS JIT

* **Strengths:** Zero handwritten assembly; Clang compiles stencils directly against target `perl.h` macros (`USE_ITHREADS`, `PERL_RC_STACK`, struct offsets).
* **Three Hard Limits:**
  1. **No free register allocation:** CPython 3.13–3.15 proved boxed stencils yield minimal gains without a middle-end optimizer and register management; even `preserve_none` tail-call stencils cover only a small fixed window (2–4 slots), falling short of loop-wide allocation for 6–12 live lexicals.
  2. **CPAN packaging catch:** Stencils depend on the exact target `perl` build config, requiring `clang` at `Makefile.PL` install time (friction on GCC-only Linux and Windows/Strawberry Perl).
  3. **Cross-op optimization ceiling:** Hoisting loop-invariant guards requires fine-grained micro-ops and an optimizer anyway—at which point lowering into `dstogov/ir` takes less total effort and emits faster loop code.
* **Verdict:** Use Copy-and-Patch selectively only if we ever want a future Tier-0 baseline or macro-extracted cold helpers, not as the main Tier-2 engine.

---

## 3. Code Generation Backend Matrix

| Backend | Language / XS Build Fit | Architectures & OS | Optimizer & RegAlloc | Compile Latency & Footprint | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`dstogov/ir`** *(Selected Primary)* | **Pure C**, MIT, zero runtime deps; vendor pre-generated `ir_emit_*.h` headers (as PHP does) | `x86_64`, `x86`, `AArch64` (Linux, macOS, Windows) | **Full:** Sea-of-Nodes SSA, declarative folding, SCCP, GCM, Max-Munch tiling, linear-scan regalloc (~0.96× `GCC -O2`) | Very fast compile, small C codebase; PHP 8.4/8.5 hardened | **Sole M0 backend.** Native `IR_ADD_OV`, W^X arena helpers (`ir_code_buffer`), GDB/`perf` JIT support. |
| **`vnmakarov/mir`** *(Plan B Fallback)* | **Pure C**, MIT, ~15K–20K LOC, zero runtime deps, zero build-time code generators | `x86_64`, `AArch64`, `ppc64`, `s390x`, `riscv64` (Linux, macOS, Windows) | **Non-SSA pipeline:** GCSE, DCE, reaching-def renaming, reg-pressure-aware LICM, SCCP, priority regalloc with coalescing (~70% `GCC -O2`) | Ultra-fast compile, tiny footprint, readable textual IR | **Documented Plan B** only if `dstogov/ir` hits an unforeseen build/W^X blocker in M0.3. |
| **Copy-and-Patch Stencils** | C stencils; requires Clang at install time | Any Clang target | **None built-in** | Fastest runtime compile | Weak for loop regalloc; install-time Clang hurts CPAN portability. |
| **`AsmJit`** | Zero-dep **C++17** | `x86`, `x86_64`, `AArch64` | `Compiler` regalloc/ABI only | Fast compile | C++17 friction in XS; no LICM/GVN/DCE. |
| **`SLJIT`** | **Pure C**, tiny, BSD | Widest arch support | **None** (fixed reg set) | Extremely fast, tiny | Too low-level for multi-lexical regalloc. |
| **`Cranelift`** | **Rust** (needs Cargo + custom C-FFI) | `x86_64`, `AArch64`, `s390x`, `riscv64` | Excellent SSA + `regalloc2` | ~1–3 ms/module | Great compiler, poor CPAN XS packaging fit. |
| **`TPDE`** / **LLVM ORC** | C++ (ELF-only / huge runtime dep) | Limited / Everywhere | Single-pass / Peak | Ultra-fast / Heavy RSS | Wrong fit for portable CPAN Perl XS. |

---

## 4. Incremental Validation Roadmap (Stabilized M0–M4)

| Milestone | Scope | What Gets Built | Validation Gate (Go / No-Go) |
| :--- | :--- | :--- | :--- |
| **M0: Feasibility, ABI & `dstogov/ir` Spike** | 2–3 days | XS harness (`PL_rpeepp` tagging + `PL_opfreehook` eviction + `CLONE` fail-safe + `Perl_call_atexit` teardown + `BOOT:` ABI check), `jit_runtime.c` (32 MB capped bump arena, `jit_deopt_materialize`, `#ifdef PERL_RC_STACK` helpers, `deopt_count` breaker), direct `op_ppaddr` Kernel 0A (`JMPENV` croak) & Kernel 0B (Pattern A loop) on **`dstogov/ir`**, plus initial macro-benchmark harness. | 100% pass on `t/00`–`t/06` across classic threaded, `-DPERL_RC_STACK -DDEBUGGING`, `!MULTIPLICITY`, and ASan/Valgrind; **≥5× speedup** on Kernel 0B at `$n=100_000`; **< 2 ms** compile latency. |
| **M1: Numeric Loop Kernel + Lazy Tiering** | 1–2 weeks | General Perl-IR + strict-whitelist recognizer for Pattern A & C numeric loops (`OP_ADD` vs `OP_I_ADD`, `OPf_STACKED`, `OPpTARGET_MY`, comparisons, loop-local `my`, `SvREFCNT == 1` aliasing guard) + lazy compilation at `PERL_JIT_THRESHOLD=50`. | **≥3×–5× speedup** on hot numeric loops (`Dumbbench`), < 2% startup overhead on cold scripts, 100% parity on overflow, `undef`, dualvars, `tie`, signals, `-T`, `-d`, `IV_MIN / -1`, `NaN`. |
| **M2: Real-World Data Structures (Hash OO First)** | 3–4 weeks | **P1:** Rvalue `OP_MULTIDEREF` constant-key `HV` (`$self->{key}` via shared `HEK` pointer compare). **P2:** `AV` indexing (`OP_MULTIDEREF` / `OP_AELEMFAST_LEX`). **P3:** `OP_METHSTART` `PAD_IS_OBJECT_FIELD` aliasing for `feature 'class'`. | **≥1.5×–3× speedup** on hash-OO / macro-benchmark suite; zero leaks under Valgrind/ASan and `-DPERL_RC_STACK`. |
| **M3: Pure-Leaf Call & Method Inlining** | 4–6 weeks | Guard on `PL_sub_generation` / `mro_meta->pkg_gen` / `SvSTASH` to inline **pure leaf** `OP_MULTIPARAM` subs and `feature 'class'` / hash getters (bypassing `CXt_SUB` and `OP_METHSTART` → direct `ObjectFIELDS` / `HV` loads; zero mid-callee `CXt_SUB` synthesis). | Meaningful speedup on real-world CPAN & macro-benchmark workloads. |
| **M4: Optional Static Typing Accelerator** | Optional / Parallel | `XS::Parse::Keyword` (or attribute) pragma feeding trusted `JT_I64`/`JT_F64` facts into Perl-IR to eliminate entry/loop guards in annotated kernels. | Clear incremental win on typed kernels without breaking untyped callers or CPAN interop. |
