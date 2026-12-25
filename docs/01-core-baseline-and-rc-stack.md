# Research Artifact 01: Perl Core Internals Baseline & `PERL_RC_STACK` Validation

> **Artifact ID:** `01-core-baseline-and-rc-stack.md`  
> **Target Repository:** `github.com/Perl/perl5` (`blead` = 5.45.x; latest stable = 5.44.0, released July 2026)  
> **Stage:** Phase 1 — Architectural Reconnaissance & Constraint Mapping (No Implementation)

---

## 1. Validation: Long-Term Status of `PERL_RC_STACK`

**Verdict:** `PERL_RC_STACK` is explicitly intended by core maintainers to become the default—and eventually the *only*—Perl build configuration, **but it is not yet guaranteed on a fixed release timeline and remains an experimental, opt-in compile-time option in Perl 5.44.0 and 5.45.x `blead`.**

### Evidence from `Perl/perl5` and Core Maintainer Reports
* **Stated long-term intent:** Current `pod/perlguts.pod` explicitly states: *"It is intended that eventually this will be the default way (and finally the only way) to configure perl."* Dave Mitchell, who architected `PERL_RC_STACK` under TPF maintenance grants, documented the same roadmap from the outset.
* **Current build state in `blead` (5.45.x):** In `perl.h`, `PERL_RC_STACK` remains commented out as experimental (`/* #define PERL_RC_STACK */`) and must be opted into at configure time via `-Accflags=-DPERL_RC_STACK`. Runtime detection is exposed via `Internals::stack_refcounted()`.
* **Active but incremental progress (2024–2026):**
  * **XS prerequisite refactoring:** A primary blocker to defaulting `PERL_RC_STACK` is the CPAN XS ecosystem, which historically assumes a non-reference-counted argument stack. Through late 2024 and 2025, Dave Mitchell refactored `ExtUtils::ParseXS` into an AST-based parser/code generator and modernized `perlxs.pod` specifically as a prerequisite for generating RC-stack-aware XSUBs.
  * **Ongoing op conversion & bug fixes:** Individual core ops and edge cases are still being migrated and hardened—for example, making `pp_sort()` RC-stack-aware (Sept 2026), resolving `Devel::PPPort` test failures under `-DPERL_RC_STACK` (Oct 2026), and fixing `PERL_RC_STACK` behavior in regex/concatenation ops (Dec 2026).

### Technical Mechanics of `PERL_RC_STACK` Relevant to a JIT

| Mechanism | Classic Stack (Default in 5.44 / 5.45) | `PERL_RC_STACK` Build |
| :--- | :--- | :--- |
| **Stack SV ownership** | Non-refcounted (`!AvREAL`); SVs kept alive by `PL_tmps_stack` (mortals) or container refs | Refcounted (`AvREAL`); each slot on the argument stack owns a refcount |
| **PP function stack API** | `dSP` / `SP` / `PUTBACK` / `SPAGAIN` local shadow pointer macros | Direct `PL_stack_sp` access via `rpp_*` inline helpers (e.g., `rpp_popfree_to`) |
| **Immortal optimization** | Standard push/pop without refcount ops | Shortcuts skip refcount bumps on immortals (`PL_sv_undef`, `PL_sv_yes`, `PL_sv_no`) |
| **Legacy op / XS interop** | Native | Compatibility wrappers (`pp_wrap`, `xs_wrap`) maintain a single split point (`si_stack_nonrc_base`; `0` = clean RC stack); re-entering `runops` invokes `Perl_runops_wrap()` to temporarily reify the stack and revert/mortalize on exit or exception |
| **Stack-of-stacks (`PUSHSTACKi`)** | Required for `DESTROY`, `sort`, magic, regex code blocks | **Still retained permanently.** Dave Mitchell confirmed `PUSHSTACKi`/`POPSTACK` will *not* be removed because `SvREFCNT_dec()` can invoke arbitrary Perl via `DESTROY` and must never reallocate the active `PL_stack_base` underneath a caller |

### Feasibility Implication for JIT Design
* **Do not hard-code to only one stack model yet.** Abstract all stack push/pop/ownership behind a clean `#ifdef PERL_RC_STACK` C helper boundary.
* **Key architectural upside & hazard:** Under `PERL_RC_STACK`, temporary SVs do not need `PL_tmps_stack` merely to survive stack transit, but popping or overwriting an arbitrary stack slot becomes a **potential `SvREFCNT_dec` → `DESTROY` side-effect point**.

---

## 2. Core Perl 5 Implementation Concepts (JIT Perspective)

### 2.1 Compilation & Execution Pipeline
1. **Parse & Optree Construction (`toke.c`, `perly.y`, `op.c`):** Produces a tree of typed `OP` structs linked hierarchically (`op_first`, `op_sibparent`, `op_last`). Compile-time `BEGIN` blocks execute *during* parsing.
2. **Peephole Optimization & Threading (`op.c`: `Perl_peep`, `Perl_rpeep`):** Wires `op_next` into a flat threaded execution graph, performs constant folding, target (`TARG`) allocation (`OPpTARGET_MY`), and super-op fusion (`OP_MULTIDEREF`, `OP_MULTICONCAT`, `OP_MULTIPARAM`).
3. **Dispatch Loop (`run.c`: `Perl_runops_standard`, `dump.c`: `Perl_runops_debug`):** Minimal loop `while ((PL_op = PL_op->op_ppaddr(aTHX))) {}`.

### 2.2 Op Families & Control Flow Representation
Variable-sized C structs inheriting from `BASEOP` (`op.h`): `OP`, `UNOP`, `BINOP`, `LOGOP` (`op_other` vs. `op_next`), `LISTOP`, `PMOP`, `SVOP`, `PADOP`, `PVOP`, `LOOP`, `METHOP`, `UNOP_AUX` (`OP_MULTIDEREF`, `OP_MULTICONCAT`, signatures, `OP_METHSTART`), and `COP` (statement boundary: file, line, hints, warnings, `FREETMPS` point).

### 2.3 Value Representation (`SV` and Derived Types)
* Reference-counted `SV` structs (`sv.h`, `sv.c`), plus `AV`, `HV`, `CV`, `GV`, and `SVt_PVOBJ` (`feature 'class'` objects with indexed field slots).
* **Head + Uniform `SvANY` Access:** Every `SV` has a fixed-size head (`sv_any`, `sv_refcnt`, `sv_flags`, `sv_u`). Even bodyless `SVt_IV` (and 64-bit `SVt_NV`) point `sv_any` backwards into the head so `((XPVIV*)SvANY(sv))->xiv_iv` and `((XPVNV*)SvANY(sv))->xnv_u.xnv_nv` work uniformly across both bodyless and bodied (`PVIV`/`PVNV`/`PVMG`) scalars.
* **Cached Polymorphism (Dualvars):** Simultaneous `SVf_IOK`/`SVp_IOK`, `SVf_NOK`/`SVp_NOK`, `SVf_POK`/`SVp_POK`, and `SVf_IsCOW` (`0x10000000` on scalars; note `SVf_AMAGIC` shares bit `0x10000000` on stashes only).
* **Pad Targets (`TARG` / `OPpTARGET_MY`):** Reusable scratch `SV`s in the pad; `OPpTARGET_MY` writes directly into a lexical `my $x` SV.

### 2.4 Interpreter State & Six Coordinated Stacks (`pTHX` / `PerlInterpreter`)

| Stack | Key Pointers / Structs | Role & JIT Interaction |
| :--- | :--- | :--- |
| **Argument Stack** | `PL_stack_base`, `PL_stack_sp`, `PL_stack_max` | Passes operands between ops and arguments/returns across calls. Swapped via `PUSHSTACKi`/`POPSTACK` (`PERL_SI`) on re-entrant boundaries. |
| **Mark Stack** | `PL_markstack`, `PL_markstack_ptr` | Records stack offsets delimiting variadic argument lists (`PUSHMARK`/`POPMARK`). |
| **Temps / Mortals** | `PL_tmps_stack`, `PL_tmps_ix`, `PL_tmps_floor` | Deferred refcount decrements flushed at statement boundaries (`OP_NEXTSTATE` → `FREETMPS`) and scope exits. |
| **Context Stack** | `cxstack`, `cxstack_ix` (`PERL_CONTEXT`) | Frames for `CXt_SUB`, `CXt_LOOP_*`, `CXt_EVAL`, `CXt_BLOCK`, `CXt_TRY`. Drives `caller()`, `wantarray`, `next`/`last`/`redo`, and exception unwinding. |
| **Save Stack** | `PL_savestack`, `PL_savestack_ix` | Undo log for `local`, lexical clearing, and scope-exit callbacks (`SAVETMPS`, `SAVEFREESV`, `ENTER`/`LEAVE`). |
| **Jump Environment** | `PL_top_env` (`JMPENV`) | `setjmp`/`longjmp` frames used by `die`/`croak` and `eval`/`try`. `longjmp` unwinds C stack frames abruptly; JIT frames must avoid unmanaged native resources across callouts. |

### 2.5 Lexicals, Pads, and Subroutines (`pad.c`, `pad.h`)
* Each `CV` owns a `PADLIST` (slot 0: pad names; slots 1..N: `PAD` `AV` of `SV*` per recursion depth). Active pad array cached in `PL_curpad`; `OP_PADSV` is O(1) `PL_curpad[op_targ]`.
* Closures (`OP_ANONCODE`), `PadWalker`, `refaliasing`, and `eval STRING` can observe/alias pad slots; unboxed register promotion must guard aliasing and materialize lexicals before any escaping call, `eval`, or exception boundary.

---

## 3. Perl-Specific Semantic Hazards (The JIT "Minefield")

1. **Ubiquitous Re-entrancy via Magic, Overloading, and `DESTROY`:** `SVs_GMG`/`SVs_SMG`, overloading (`SvAMAGIC(sv)` via `SvROK` + `SvOBJECT` + `HvAMAGIC`), and `DESTROY` (refcount reaching 0).
2. **Aliasing Semantics:** `@_` aliases caller variables (unless copied or using `feature 'signatures'`); `for my $x (@array)` aliases `$x` to elements in-place; two pad slots can point to the same `SV*` at runtime via `for` aliasing or `refaliasing`.
3. **Dynamic Call-Site Context (`GIMME_V`):** Void, scalar, or list context varies per call site.
4. **Runtime Code & Dispatch Mutation:** Stash/`@ISA` mutations tracked via `PL_sub_generation` and `mro_meta->pkg_gen`; `goto &sub` replaces frames in-place; string `eval` compiles against enclosing pads.
5. **XS, Taint (`-T`), & `B::*` Introspection Compatibility:** CPAN XS expects exact `SV*`, stack, pad, and `cxstack` layouts; `B::Deparse`, `Devel::NYTProf`, `PL_tainting`, and `PL_perldb` inspect/hook optrees or alter semantics.
