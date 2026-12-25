# Perl 5 JIT Research — Phase 1 Master Index (v7 — Complete Phase 1 Research, Hermetic Test & Benchmark Packet)

> **Target Repository:** `github.com/Perl/perl5` (`blead` = 5.45.x; latest stable = 5.44.0)  
> **Workspace Goal:** Research, feasibility study, and architectural specification for an incremental, CPAN-compatible Perl 5 JIT compiler shipped as an XS module (no core fork).  
> **Status:** **Phase 1 Complete & Stabilized (v8).** Audited across 4 rounds against live `perl -MO=Concise`, `Devel::Peek`, `CORE/*.h`, and `v5.44.0` C sources (`07-adversarial-review-and-errata.md`). Zero known open bugs.  
> **Intended Next Environment:** Google Antigravity workspace (Milestone M0–M1 implementation).

---

## Core Architectural Decisions (Locked & Stabilized)

1. **XS Module With Lazy Runtime Compilation & Direct `op_ppaddr` Dispatch:**
   * Use `PL_rpeepp` **only** to register candidate entry ops with `jit_profile_trampoline`; compile lazily at runtime (`PERL_JIT_THRESHOLD`, default `50` in M1, `1` in M0/tests) after `CHECK`/`INIT` and chained XS hooks finish.
   * Hot-swap **`entry_op->op_ppaddr = compiled_code_fn`** directly (`OP* (*)(pTHX)` — **zero hot-path hash-table lookup**), leaving `op_type` and the original optree untouched for deopt, `B::*`, and `Perl::JIT::disable()`.
   * Chain `PL_opfreehook` (`OP*` eviction), export `CLONE` (`ithreads` fail-safe), enforce a `deopt_count` circuit-breaker, cap executable arenas at 32 MB, and teardown via `Perl_call_atexit` (never unmap in `END`).
2. **Region / Subroutine Compilation Over Post-Peephole Optrees:** Strict opcode/flag whitelisting over `Perl_peep`'s threaded CFG (`op_next` + `LOGOP->op_other`), `OPpTARGET_MY`/`OPf_STACKED`, and core super-ops (`OP_MULTIDEREF`, `OP_MULTIPARAM`, `OP_METHSTART`).
3. **Hybrid Specialization + Real-World Workload Focus:** Dynamic speculative guards first; treat M0/M1 numeric loops strictly as correctness/plumbing harnesses; seed a **real-world macro-benchmark suite** (JSON decode, `Moo` hash-OO, tree walk) at M0.5; prioritize **blessed-hash `$self->{const_key}` `OP_MULTIDEREF`** as M2 Priority 1; scope M3 v1 inlining to **pure leaf subs & getters** (no `CXt_SUB` synthesis); layer optional typing (`XS::Parse::Keyword`) in M4.
4. **Decoupled Perl-IR + Single Pure-C Backend (`dstogov/ir`):** Keep Perl semantics in CFG-SSA **Perl-IR** lowered directly to **`dstogov/ir`** (MIT, pure C, `minilua.c` pure-C build-time emitter generation (`08-m0-implementation-playbook.md`), ~0.96× `GCC -O2`, PHP 8.4/8.5 hardened, W^X arena helpers, GDB/`perf` JIT). Retain `vnmakarov/mir` strictly as documented Plan B only if blocked in M0.3.
5. **Full Build-Matrix Verification:** Gate every milestone on **(1) classic threaded**, **(2) `-DPERL_RC_STACK -DDEBUGGING`**, **(3) non-threaded `!MULTIPLICITY`**, **(4) ASan/Valgrind**, and **`Dumbbench`**.

---

## Artifact Map

| File | Title | Scope | Antigravity Usage |
| :--- | :--- | :--- | :--- |
| [`AGENTS.md`](../AGENTS.md) | Antigravity Workspace Rules & M0 Guardrails | Locked decisions, all empirically verified safety invariants, step-by-step M0 execution contract | Repo root (`AGENTS.md`) |
| [`01-core-baseline-and-rc-stack.md`](./01-core-baseline-and-rc-stack.md) | Perl Core Internals Baseline & `PERL_RC_STACK` Validation | `PERL_RC_STACK` status & `rpp_*` mechanics, Perl 5 execution pipeline, `SV` uniform `SvANY` layout, 6 stacks, semantic hazards | Core VM reference |
| [`02-prior-art-and-architecture-taxonomy.md`](./02-prior-art-and-architecture-taxonomy.md) | Prior Art Analysis & Dynamic-Language JIT Taxonomy | `tsee/jit-experiments`, Perl prior art, Ruby YJIT/ZJIT, CPython 3.13–3.15 (PEP 836), PHP 8.4 `dstogov/ir`, Deegen, V8, 4-axis design space | Design rationale |
| [`03-strategy-and-backend-selection.md`](./03-strategy-and-backend-selection.md) | High-Level Strategy, Copy-and-Patch & Backend Selection | 5 strategic calls, Copy-and-Patch limits, backend matrix (`dstogov/ir` primary, `MIR` Plan B), stabilized M0–M4 roadmap | Roadmap & strategy |
| [`04-perl544-optree-patterns-and-guards.md`](./04-perl544-optree-patterns-and-guards.md) | Perl 5.44 Post-Peephole Optree Patterns & Recognizer Spec | Strict whitelist; verified Pattern A (`OP_PUSHMARK` + `OP_ENTERITER` child check, `hi < IV_MAX`, `$i` immutability), Pattern C (`ex-nextstate`, `OP_ENTER`/`OP_LEAVE`), arithmetic traps, `OP_MULTIDEREF`, `feature 'class'`, pure-leaf `OP_MULTIPARAM` | Frontend recognizer spec |
| [`05-perl-ir-deopt-and-jmpenv-protocol.md`](./05-perl-ir-deopt-and-jmpenv-protocol.md) | Perl-IR, Deoptimization, `PERL_RC_STACK`, `JMPENV` & Lifecycle Protocol | CFG-SSA Perl-IR, verified `sv.h` read/write bitmasks + `SvREFCNT == 1` aliasing guard, direct `op_ppaddr` + `deopt_count` breaker, exact 6-step `jit_deopt_materialize` (`CXt_LOOP_LAZYIV\|CXp_FOR_PAD`, `newSViv(cur_i)`, `PERL_ASYNC_CHECK()`), ARM64 W^X, `L-1`..`L-4`, torture tests `T0.1`–`T2.2` | Middle-end IR & safety contract |
| [`06-backend-api-and-m0-spike-spec.md`](./06-backend-api-and-m0-spike-spec.md) | `dstogov/ir` Integration & Milestone M0 Spike Spec | `jit_perl_offsets.h` (`STATIC_ASSERT_DECL` widths + `!MULTIPLICITY` `JIT_PL_FIELD_ADDR`), stabilized Pattern A lowering, M0 repo layout & M0.1–M0.5 gates | Concrete M0 implementation spec |
| [`07-adversarial-review-and-errata.md`](./07-adversarial-review-and-errata.md) | Adversarial Design Review & Stabilization Log (Rounds 1–4) | Complete audit trail of every bug, regression catch, and `v5.44.0` source verification across Rounds 1–4 | Regression checklist |
| [`08-m0-implementation-playbook.md`](./08-m0-implementation-playbook.md) | M0 Implementation Playbook (`dstogov/ir`, `pp_enteriter`, CI & Macro Profile) | `minilua.c` OS-specific `DASM_FLAGS` build rule, exact `dstogov/ir` file list & W^X sequence, `pp_enteriter`/`pp_iter` audit, 3-build Perl 5.44 `Configure` + CI matrix, empirical `OP_MULTIDEREF` (`OPpLVAL_DEFER`) macro-benchmark findings | Concrete M0–M2 build & test playbook |
| [`09-hermetic-test-environment.md`](./09-hermetic-test-environment.md) | Hermetic Real-World Test Environment & Pure-Perl Orchestrator | Offline vendored CPAN DarkPAN snapshot (`SHA256SUMS`), core-only `tools/run-hermetic-tests.pl` (`%ENV` scrub, pgrp timeouts, `STDERR` diagnostic scan), dual-run `tools/run-cpan-corpus.pl` TAP parity runner, air-gapped CI | Offline CI & real-world CPAN parity harness |
| [`10-benchmark-suite-design.md`](./10-benchmark-suite-design.md) | Statistical Benchmark Suite & Anti-Regression Harness Design | `Dumbbench` MAD methodology, interleaved multi-process A/B runner (`bench/run-benchmarks.pl`), SHA-256 output parity, 5-tier taxonomy (Tiers A–E mapped to M0–M4), RSS/arena telemetry, `bench/compare-results.pl` geomean regression gate | Benchmark gating & macro-perf tracking |

---

## Agent Context-Loading Guide (For Antigravity Sessions)
* **Always loaded:** `AGENTS.md` + `docs/INDEX.md`.
* **Working on M0:** Load `docs/05-perl-ir-deopt-and-jmpenv-protocol.md`, `docs/06-backend-api-and-m0-spike-spec.md`, `docs/08-m0-implementation-playbook.md`, `docs/09-hermetic-test-environment.md`, and `docs/10-benchmark-suite-design.md`.
* **Working on M1/M2 recognizer:** Load `docs/04-perl544-optree-patterns-and-guards.md` and `docs/05-perl-ir-deopt-and-jmpenv-protocol.md`.
* **Auditing core structs or edge cases:** Load `docs/01-core-baseline-and-rc-stack.md` and `docs/07-adversarial-review-and-errata.md`.
