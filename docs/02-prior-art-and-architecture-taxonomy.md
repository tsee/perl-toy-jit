# Research Artifact 02: Prior Art Analysis & Dynamic-Language JIT Taxonomy

> **Artifact ID:** `02-prior-art-and-architecture-taxonomy.md`  
> **Builds On:** `01-core-baseline-and-rc-stack.md`  
> **Stage:** Phase 1 — Prior Art Evaluation & Architectural Tradeoff Mapping (No Implementation)

---

## 1. Analysis of `tsee/jit-experiments` (`Perl-JIT`) & Its Core Ideas

`tsee/jit-experiments` (`Perl-JIT`, built with Mattia Barbon, Claes Jakobsson, and Nicholas Perez using `libjit`) explored three ideas directly relevant to a modern Perl 5 JIT design.

### 1.1 Incremental Retrofitting vs. Clean-Slate VM

| Dimension | Retrofit onto `Perl/perl5` (Incremental) | Clean-Slate JIT-Friendly VM |
| :--- | :--- | :--- |
| **CPAN & XS compatibility** | **~100% by construction.** Uncompiled ops, XS modules, `B::*`, and magic fall back directly to standard `pp_*` functions. | **Near-zero without an expensive emulation layer** (C-API shims like PyPy's `cpyext` destroy JIT performance). |
| **Value representation** | **Constrained to `SV*`.** Heap-allocated, refcounted, multi-field structs (`sv_flags`, `sv_any`, `sv_u`). No NaN-boxing or tagged 64-bit pointers. | **Free to design for registers:** NaN-boxing (LuaJIT) or tagged pointers/Smis (V8, CRuby). |
| **Memory & GC model** | **Deterministic refcounting (`DESTROY`) + 6 interpreter stacks**. | Tracing/generational GC with unified native/VM call frames and bump-pointer allocation. |
| **VM↔C boundary** | **High friction.** Every call out to un-JITed `pp_*` or XS forces spilling unboxed registers back to `SV*`. | Builtins can be written in host language or VM IR and inlined directly into hot loops. |
| **Delivery curve** | **Incremental value:** Accelerating 15–20 hot ops yields measurable wins immediately. | **Multi-year valley of death** before running real-world Perl programs. |

### 1.2 Automated Emitter Generation from C Snippets
Anticipated **Copy-and-Patch** (CPython, Deegen) by nearly a decade. Right instinct for tracking Perl's C macro semantics, but raw C snippets alone reproduce boxing/unboxing overhead unless paired with specialized micro-ops or fast-path/slow-path splitting.

### 1.3 Opt-In Partial Typing via Perl's Keyword Plugin API (`PL_keyword_plugin`)
Eliminates speculative guard churn in numeric kernels and lowers compiler complexity with zero tax on untyped code—but delivers zero speedup on unmodified CPAN, incurs boundary boxing friction, and risks dialect fragmentation (`RPerl`, `cperl`). **Strategic verdict:** High-leverage complement, not a substitute, for dynamic specialization—especially when aligned with `feature 'signatures'` and `feature 'class'`.

---

## 2. Other Perl Ecosystem Prior Art

| Project | Architecture | Key Lesson for Our Design |
| :--- | :--- | :--- |
| **`rurban/Jit`** | Unrolled `PL_runops` loop calling existing `pp_*` functions directly. | **Dispatch elimination alone isn't enough;** leaves SV flag checks, refcounting, and stack traffic untouched. |
| **`cperl` & `B::C` / `B::CC`** | Forked Perl 5 with core type stashes, classes, AOT Perl-to-C. | **Never fork Perl core** if ecosystem survival matters; AOT fights `BEGIN`, runtime stash mutation, and `eval`. |
| **`RPerl`** | Strictly typed low-magic Perl 5 subset AOT to C++/XS. | Proves unboxing numeric/array ops yields C-class speedups, but strict subsets isolate from general Perl. |
| **Parallel Perl** | Alternative Perl interpreter in Rust + Rayon + Cranelift. | Demonstrates Cranelift viability for hot loops, but pays clean-slate compatibility cost. |
| **MoarVM (Raku)** | Dynamic type specializer (`spesh`) + expression-tree JIT (`expr-jit`). | Separating type specialization from code generation works well for small teams. |

---

## 3. State-of-the-Art Dynamic Language JITs (2021–2026)

* **CRuby YJIT (LBBV) → ZJIT (Method-Based SSA, merged May 2025, Ruby 4.0):** Closest real-world blueprint. YJIT delivered 15–40%+ production gains via Lazy Basic Block Versioning; ZJIT moved to method-based SSA HIR + LIR with register allocation, matching YJIT response times with ~19% less JIT memory by Oct 2026. Key lesson: crossing VM→C destroys JIT efficiency; hot ops need inline fast paths.
* **CPython 3.13–3.15+ (PEP 836):** Closest memory-model peer (`PyObject*` refcounted heap objects ≈ `SV*`). Separates trace recorder frontend, micro-op (`uop`) optimizer middle-end, and Copy-and-Patch stencil backend. PEP 836 (July 2026) reports 4–12% geomean speedup across Tier-1 platforms (~28% on `tomli`, ~100% on Richards), targeting ≥20% by 3.17. Key lesson: Copy-and-Patch cuts backend maintenance, but without a middle-end optimizer gains stay modest.
* **PHP 8.0–8.4+ (`DynASM` → `dstogov/ir`):** Zend VM is structurally very close to Perl 5. Migrated from hand-coded x86_64/AArch64 DynASM emitters to Dmitry Stogov's pure-C Sea-of-Nodes SSA JIT library (`dstogov/ir`) with SCCP, GCM, linear-scan regalloc, fixed VM frames, and OSR support.
* **Deegen / LuaJIT Remake (Haoran Xu, 2023–2026):** Build-time meta-compilation producing Copy-and-Patch JIT + interpreter (~3.6× faster than PUC Lua). Key lesson: strict hot-path / out-of-line `SlowPathData` split.
* **V8 (Sparkplug/Maglev/Turboshaft) & LuaJIT:** Mid-tier single-pass CFG-SSA (`Maglev`) hits the warmup/peak sweet spot; CFG-based SSA (`Turboshaft`) beats Sea-of-Nodes on maintainability; trace trees struggle with branchy business logic.

---

## 4. Architectural Design Space (4 Orthogonal Axes)

| Axis | Candidate Options | Fit for Perl 5 Core |
| :--- | :--- | :--- |
| **1. Compilation Unit** | A. Subtree / B. Trace / C. LBBV / D. Method or Loop Region | **Method/Loop Region (D)** or **LBBV (C)** fit Perl's branchy post-peephole CFG best. |
| **2. Typing & Specialization** | A. Pure Dynamic / B. Pure Opt-In Static / C. Hybrid | **Hybrid (C):** dynamic guards by default + optional static hints and `signatures`/`class` guarantees. |
| **3. Codegen Backend** | A. Copy-and-Patch / B. Embedded C IR (`dstogov/ir`, `MIR`) / C. Custom LIR / D. LLVM ORC | **B (`dstogov/ir`)** for register allocation & PHP-hardened VM integration; A selectively; D too heavy. |
| **4. Runtime Hook Point** | A. Direct `op_ppaddr` replacement / B. Custom `PL_runops` / C. Core-integrated tiering | **A (direct `op_ppaddr` replacement)** ideal for XS prototyping with zero core fork and zero hot-path trampoline lookup. |

---

## 5. Key Synthesis: Empirical Speedup Tiers

1. **Tier 0 (Dispatch removal only):** ~5–15%.
2. **Tier 1 (Fast-path inlining + SV flag guards + out-of-line slow paths, boxed SVs):** ~20–50%.
3. **Tier 2 (Register unboxing + refcount/stack elision + call/method inlining):** **2×–10×+**, where deoptimization (`PL_op` state materialization) and `PERL_RC_STACK` / `JMPENV` safety are the central challenges.
