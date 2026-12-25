# Research Artifact 05: Perl-IR, Side-Exit Deoptimization, `PERL_RC_STACK`, `JMPENV` & Lifecycle Safety Protocol (v4 — Stabilized)

> **Artifact ID:** `05-perl-ir-deopt-and-jmpenv-protocol.md`  
> **Builds On:** `01-core-baseline-and-rc-stack.md`, `03-strategy-and-backend-selection.md`, `04-perl544-optree-patterns-and-guards.md`  
> **Status:** Stabilized & empirically verified against `CORE/sv.h`, `CORE/inline.h`, `CORE/cop.h`, `CORE/intrpvar.h`, and `Devel::Peek` (`07-adversarial-review-and-errata.md`).  
> **Stage:** Phase 1 — Middle-End IR & Runtime Correctness Contract (No Implementation Yet)

---

## 1. Purpose of This Contract

This contract locks down every runtime invariant between Perl 5's C core and `dstogov/ir`-generated machine code across six failure domains:
1. **Uniform `SvANY` `IV`/`NV` access & exact `SvFLAGS` bitmasks** (allows `const` `SVf_READONLY` reads, blocks `SVp_IOK`-only truncated floats, prevents `SVt_PVIV`/dualvar/CoW/`SvOOK` leaks, proves zero aliasing via `SvREFCNT == 1`).
2. **Exact deoptimization** (`OPf_STACKED` LHS preservation, top-of-loop `PL_sig_pending` + direct `PERL_ASYNC_CHECK()` in trampoline, exact `CXt_LOOP_LAZYIV | CXp_FOR_PAD` + `newSViv(cur_i)` teardown matching `Perl_cx_poploop`).
3. **`PERL_RC_STACK` ownership & `DESTROY` re-entrancy** (`si_stack_nonrc_base == 0` verified sentinel).
4. **`JMPENV` (`longjmp`) unwinding & outer-mortal preservation** (flushes dirty state *before* any `MAY_THROW` callout; pure M0/M1 loops never call `FREETMPS` on normal exit so pre-loop mortals remain alive).
5. **Taint (`-T`), debugger (`-d`), `!MULTIPLICITY`, and exact `intrpvar.h` field widths.**
6. **Memory lifecycle, ARM64 W^X safety, `ithreads`, & shutdown teardown** (`PL_opfreehook`, `CLONE`, 32 MB capped bump arena, `deopt_count` breaker, `Perl_call_atexit` teardown).

---

## 2. Minimal CFG-SSA Perl-IR Design (M1–M2 Scope)

Perl-IR is a **flat-array, CFG-based SSA IR** (~30 instructions for M1–M2), printable as human/LLM-readable text for unit testing and lowered directly to **`dstogov/ir`**.

### 2.1 Value Types & Pad Slot Metadata
* **IR Value Types (`JitType`):** `JT_I64` (`int64_t`, requires `IVSIZE == 8`), `JT_F64` (`double`, requires `NVSIZE == 8`, rejects `USE_LONG_DOUBLE`/`USE_QUADMATH` in M1), `JT_BOOL`, `JT_SV`, `JT_AV`, `JT_HV`, `JT_OBJ`, `JT_VOID`.
* **Per-Pad-Slot Static Metadata (`PadSlotFlags`):**
  * `PAD_PRIVATE_LEXICAL` — Non-captured, non-aliased lexical in current `CV` pad (runtime-guarded `SvREFCNT == 1` when written).
  * `PAD_IS_OBJECT_FIELD` — Pad slot aliased by `OP_METHSTART` to `ObjectFIELDS(self)[fieldix]`. **Shared heap state:** allowed in registers across pure non-escaping blocks/loops, **MUST flush before any escaping callout/side-exit/return and reload after**.
  * `PAD_IS_LOOP_ITER` — Synthetic Pattern A (loop-scoped `my $i`, read-only in body) counter driving `CXt_LOOP_LAZYIV | CXp_FOR_PAD` rebuild.
  * `PAD_IS_LOOP_LOCAL` — Loop-body `my $tmp` (`OPpLVAL_INTRO`) proven definitely-assigned-before-read (dead at backedge, never materialized on normal exit).
  * `PAD_IS_TARG` — Scratch `OP_TARG` slot; dead-store-eliminated unless a side-exit resumes mid-expression expecting `TARG`.

### 2.2 Core Perl-IR Instruction Set (M1–M2)

| Category | Instructions | Semantics & Deopt Behavior |
| :--- | :--- | :--- |
| **Control Flow & SSA** | `PHI`, `JMP`, `BR(cond, bb_t, bb_f)`, `RET_OP(OP*)` | Standard CFG-SSA; `RET_OP` returns next `OP*` directly to `Perl_runops_standard`. |
| **Interpreter State (`MULTIPLICITY`-Agnostic)** | `LOAD_PL_FIELD(field, width)` | Lowers to `[thx + offsetof(PerlInterpreter, Ifield)]` (`MULTIPLICITY`) or `[CONST_ADDR(&PL_field)]` (`!MULTIPLICITY`) with `STATIC_ASSERT_DECL`-verified width (`U8` for `tainting`, `U32` for `perldb`, `I32` for `sig_pending`, `I32`/`I64` for `Stack_off_t`, `I64` for `tmps_ix`/`tmps_floor`). |
| **Runtime Guards** | `GUARD_PROLOGUE(reg)`, `GUARD_SIG_PENDING(snap)` | Prologue checks `PL_perldb == 0`, `PL_tainting == 0` (`U8`), `jit_disabled_threads == 0`, and (under `PERL_RC_STACK`) `AvREAL(PL_curstack) && si_stack_nonrc_base == 0` → cold `jit_entry_bailout(aTHX_ reg)`. |
| **SV Type & Aliasing Guards** | `GUARD_SV_IV(sv, bail)`, `GUARD_SV_NV(sv, bail)`, `GUARD_SV_WRITABLE_IV(sv, bail)`, `GUARD_SV_WRITABLE_NV(sv, bail)` | Exact `sv.h`-verified masks (§3.2); `WRITABLE_*` additionally verifies `SvREFCNT(sv) == 1` for `PAD_PRIVATE_LEXICAL`. |
| **Container / Object Guards** | `GUARD_RV_TO_AV`, `GUARD_RV_TO_HV`, `GUARD_AV_PLAIN`, `GUARD_AV_BOUNDS`, `GUARD_HV_PLAIN`, `GUARD_OBJ_STASH` | Guard container type, `!SvRMAGICAL`, `HvSHAREKEYS`, unsigned `(UV)idx <= (UV)AvFILLp(av)`, or `SVt_PVOBJ` + `SvSTASH`. |
| **Uniform `SvANY` Pad / Container Access** | `LOAD_PAD_SV(padix)`, `UNBOX_IV(sv)`, `UNBOX_NV(sv)`, `STORE_SV_IV(sv, i64)`, `STORE_SV_NV(sv, f64)`, `LOAD_AV_ELEM`, `LOAD_HV_CONST_HEK`, `LOAD_OBJ_FIELD` | **ALL** `IV`/`NV` reads & inline writes go uniformly through `SvANY(sv) + JIT_OFF_XPVIV_IV` / `JIT_OFF_XPVNV_NV` (matches `sv.h` macros exactly; zero `sv_u` head hacks). |
| **Checked Arithmetic (`OP_ADD`, etc.)** | `ADD_I64_OVF`, `SUB_I64_OVF`, `MUL_I64_OVF`, `INC_I64_OVF` | Signed 64-bit ALU op + overflow branch (`IR_ADD_OV` + `IR_OVERFLOW`) → `snap` for exact `NV` promotion. |
| **Wrapping Arithmetic (`use integer` `OP_I_*`)** | `ADD_I64_WRAP`, `SUB_I64_WRAP`, `MUL_I64_WRAP`, `DIV_I64_GUARDED`, `MOD_I64_GUARDED` | 2's-complement wrapping ALU; `DIV`/`MOD` guard `b != 0 && !(a == IV_MIN && b == -1)` against `x86_64` `SIGFPE`. |
| **FP ALU & Comparisons** | `ADD_F64`, `SUB_F64`, `MUL_F64`, `DIV_F64`, `I64_TO_F64`, `CMP_I64`, `CMP_F64` | `DIV_F64` guards `divisor != 0.0`; `CMP_F64` preserves exact IEEE-754 `NaN` unordered semantics *(note: M1 `NV` `OP_ADD` must guard or reject exact-integer `NV`s > `2^53` due to core `lossless_NV_to_IV`)*. |
| **Interpreter Effects** | `FLUSH_DIRTY_STATE(mask)`, `CALL_HELPER(fn, args...)`, `DEOPT_EXIT(snap)` | `FLUSH_DIRTY_STATE` runs **strictly BEFORE** any `MAY_THROW`/`MAY_REENTER_PERL` callout. |

### 2.3 Four High-ROI Middle-End Passes (M1–M2)
1. **Dominator-Tree GVN (Redundant Guard & Unbox Elimination).**
2. **Loop-Invariant Guard & Pad-Base Hoisting** into loop preheader.
3. **Store-to-Load Forwarding & Loop-Exit Store Sinking** (dirty accumulators live in registers across the loop; single uniform `SvANY` write on exit or inside cold `DeoptSnapshot`).
4. **Escape Barrier Insertion (`FLUSH_DIRTY_STATE`)** immediately before every `MAY_THROW` or `MAY_REENTER_PERL` op, invalidating cached `PAD_IS_OBJECT_FIELD`/`AV`/`HV` facts afterward.

---

## 3. Empirically Verified `SvFLAGS` Bitmasks & Uniform `SvANY` Access

Verified directly against `CORE/sv.h` and `Devel::Peek::Dump`:

### 3.1 Why Uniform `SvANY` Eliminates an Entire Class of Bugs
In `sv.h`:
```c
#define SvIVX(sv)         ((XPVIV*) SvANY(sv))->xiv_iv
#define SvNVX(sv)         ((XPVNV*) SvANY(sv))->xnv_u.xnv_nv
#define SvIV_set(sv, val) (((XPVIV*) SvANY(sv))->xiv_iv = (val))
#define SvNV_set(sv, val) (((XPVNV*) SvANY(sv))->xnv_u.xnv_nv = (val))
```
Bodyless `SVt_IV` (and 64-bit `SVt_NV`) point `sv->sv_any` backwards into the SV head so `SvANY(sv) + JIT_OFF_XPVIV_IV` and `SvANY(sv) + JIT_OFF_XPVNV_NV` work **identically on `SVt_IV`, `SVt_PVIV`, `SVt_NV`, `SVt_PVNV`, and `SVt_PVMG`**. Because loop-exit writes happen once outside the loop, eliminating `sv_u` head shortcuts costs ~0 ns inside hot loops and removes all `SVt_PVIV`/`SVt_NV` layout risk.

### 3.2 Exact Read vs. Fast-Write Masks (Verified Against `sv.h` & `Devel::Peek`)

Two critical `sv.h` facts locked into these masks:
* **`SVf_THINKFIRST` (`SVf_READONLY|SVf_PROTECT|SVf_ROK|SVf_FAKE|SVs_RMG|SVf_IsCOW`) MUST NOT be in READ masks**—every `OP_CONST` literal like `0` in `for my $i (0 .. $n)` has `(IOK, READONLY, PROTECT, pIOK)`, and CoW dualvars like `"100" + 0` have `(IOK, POK, IsCOW, pIOK, pPOK)`!
* **`SVf_AMAGIC` (`0x10000000`) is a STASH-only flag** (on scalar SVs, bit `0x10000000` is `SVf_IsCOW`). Checking `SVf_ROK == 0` already guarantees `!SvAMAGIC(sv)` on every scalar!

```c
/* 1. READ GUARDS (safe for constants, dualvars, CoW strings; rejects UV, ROK/overload,
 *    get-magic, undef, and SVp_IOK-only truncated floats like 1.5 after int()) */
#define JIT_SV_READ_IV_MASK   (SVf_IOK | SVf_IVisUV | SVf_ROK | SVs_GMG)
#define JIT_SV_READ_IV_EXPECT (SVf_IOK)

/* 1b. OP_ENTERITER BOUND READ GUARD (additionally excludes SVf_NOK dualvars, blessed
 *     objects, and random magic so rpp_popfree_2_NN() cannot trigger DESTROY/svt_free
 *     and negative bounds match S_outside_integer) */
#define JIT_SV_READ_BOUND_IV_MASK \
    (SVf_IOK | SVf_NOK | SVf_IVisUV | SVf_ROK | SVs_GMG | SVs_OBJECT | SVs_RMG)
#define JIT_SV_READ_BOUND_IV_EXPECT (SVf_IOK)

#define JIT_SV_READ_NV_MASK   (SVf_NOK | SVf_ROK | SVs_GMG)
#define JIT_SV_READ_NV_EXPECT (SVf_NOK)

/* 2. FAST IN-PLACE WRITE GUARDS (exact full-word sv_flags match for bodyless SVt_IV/SVt_NV
 *    with exact OK flags already set and zero other bits -> 1 instruction, zero flag updates,
 *    automatically rejects THINKFIRST, GMG/SMG, PADSTALE, PADTMP, TEMP, UTF8, BREAK, etc.) */
#define JIT_SV_WRITE_MASK      0xFFFFFFFFU
#define JIT_SV_WRITE_IV_EXPECT (SVt_IV | SVf_IOK | SVp_IOK)
#define JIT_SV_WRITE_NV_EXPECT (SVt_NV | SVf_NOK | SVp_NOK)
```

* **Aliasing Proof for Written `PAD_PRIVATE_LEXICAL`:** Entry guard additionally checks `SvREFCNT(sv) == 1` (`LOAD_U32 [sv + JIT_OFF_SV_REFCNT] == 1`; or `1 + (sv_lo == sv) + (sv_hi == sv)` before popping `OP_ENTERITER` bounds under `PERL_RC_STACK`). This proves in 1 comparison that no other pad slot (`for my $alias ($a)`), reference (`\$a`), array, or hash aliases `sv` (and `SVt_IV`/`SVt_NV` already rules out weakrefs). *(Minor safe tradeoff: if an outer closure captures `$sum`, `SvREFCNT >= 2` causes a harmless bailout to stock Perl.)*
* **Fallback Write-Back:** Uninitialized `SVt_NULL` (`my $sum;`) or dualvars (`SVt_PVIV`) use `jit_sv_setiv_safe` / `jit_sv_setnv_safe` (wrapping `Perl_sv_setiv` / `Perl_sv_setnv`).

---

## 4. Direct `op_ppaddr` Dispatch & Side-Exit Deoptimization (`DeoptSnapshot`)

**Golden Rule:** All deoptimization logic lives in **one plain-C trampoline compiled with `perl.h`**, never duplicated in generated machine code.

### 4.1 Two-Phase Dispatch (Zero Hot-Path Hash Lookup)
1. **Phase A (Cold Profiling):** `PL_rpeepp` installs `jit_profile_trampoline` on candidate entry ops and stores a lightweight `JitCandidate` in the `OP*` hash table (mutex-protected under `USE_ITHREADS`, checking `jit_disabled_threads` at entry to `PL_rpeepp`, `jit_profile_trampoline`, and `PL_opfreehook`). On entry #`PERL_JIT_THRESHOLD` (default 50 in M1; 1 in M0/tests), it runs the recognizer + `dstogov/ir` compiler. If lookup ever misses (`!cand`), call `Perl_croak("Perl::JIT internal error: missing entry for OP*")` — **never silently skip execution**.
2. **Phase B (Compiled Direct Dispatch):** On compile success, **set `entry_op->op_ppaddr = compiled_code_fn` directly** (signature `OP* (*)(pTHX)`). `orig_ppaddr`, `exit_op`, `reg`, and `DeoptSnapshot*` pointers are baked as pointer immediates into the generated code.
3. **Cold Entry Bailout & Circuit-Breaker (`jit_entry_bailout`):**
   ```c
   OP *jit_entry_bailout(pTHX_ JitRegion *reg) {
       if (!jit_disabled_threads && ++reg->deopt_count >= JIT_MAX_ENTRY_DEOPTS) {
           /* Polymorphic hot spot: permanently restore stock Perl (zero future overhead) */
           reg->entry_op->op_ppaddr = reg->orig_ppaddr;
       }
       return reg->orig_ppaddr(aTHX);
   }
   ```
   *(Notice `deopt_count` is ONLY mutated when `!jit_disabled_threads`, preventing unlocked counter races under `ithreads`.)*

### 4.2 `DeoptSnapshot` Structure & Exact 6-Step Materialization

On mid-loop overflow, division-by-zero, pending signal, or M2 type mismatch, native code branches out-of-line to a cold stub that spills live unboxed register values into a stack-allocated `JitValue live_vals[MAX_LIVE]` array and calls:
```c
OP *jit_deopt_materialize(pTHX_ const DeoptSnapshot *snap, const JitValue *live_vals);
```

```c
typedef enum {
    DEOPT_DEST_PAD_IV,       /* Materialize live_vals[i].iv into PL_curpad[padix] */
    DEOPT_DEST_PAD_NV,       /* Materialize live_vals[i].nv into PL_curpad[padix] */
    DEOPT_DEST_PAD_SV,       /* Ensure PL_curpad[padix] holds live_vals[i].sv */
    DEOPT_DEST_STACK_IV,     /* Push fresh boxed IV onto Perl arg stack (non-lvalue RHS) */
    DEOPT_DEST_STACK_NV,     /* Push fresh boxed NV onto Perl arg stack */
    DEOPT_DEST_STACK_PAD_SV, /* Push PL_curpad[padix] SV* itself (REQUIRED for OPf_STACKED LHS!) */
    DEOPT_DEST_STACK_SV,     /* Push live_vals[i].sv onto Perl arg stack (RC-aware!) */
} DeoptDestKind;

typedef struct {
    DeoptDestKind kind;
    U16           val_idx;
    PADOFFSET     padix;
} DeoptSlot;

typedef struct {
    OP              *resume_op;        /* First live OP* to return to Perl_runops_standard */
    COP             *resume_cop;       /* Active COP to restore into PL_curcop */
    U16              num_slots;
    const DeoptSlot *slots;            /* Ordered: PAD slots first, then STACK slots */
    U8               rebuild_loop_cx;  /* 0=none, 1=CXt_LOOP_LAZYIV, 2=CXt_LOOP_PLAIN, 3=PLAIN+BLOCK */
    U8               check_signals;    /* 1 = invoke PERL_ASYNC_CHECK() after materializing */
    PADOFFSET        loop_iter_padix;  /* Pattern A: padix of loop-scoped my $i */
    U16              loop_cur_val_idx; /* live_vals index holding current $i */
    U16              loop_end_val_idx; /* live_vals index holding upper bound $n (< IV_MAX) */
    LOOP            *loop_op;          /* Original OP_ENTERITER / OP_ENTERLOOP */
} DeoptSnapshot;
```

**Exact 6-Step `jit_deopt_materialize` Execution Order (Verified Against `CORE/inline.h`):**
1. **Rebuild Elided Loop Context BEFORE Modifying `PL_curcop` or Pushing Mid-Expression Stack Operands** (so `cx->blk_oldcop` captures the outer pre-loop `COP` and `cx->blk_oldsp` records the pre-expression `PL_stack_sp`!):
   * **Pattern A (`CXt_LOOP_LAZYIV | CXp_FOR_PAD`):**
     ```c
     IV cur_i = live_vals[snap->loop_cur_val_idx].iv;
     IV end_i = live_vals[snap->loop_end_val_idx].iv; /* entry-guarded < IV_MAX */
     PL_op = (OP *)snap->loop_op;                     /* REQUIRED: cx_pushloop_for reads cLOOP (PL_op)! */
     PERL_CONTEXT *cx = cx_pushblock(CXt_LOOP_LAZYIV | CXp_FOR_PAD,
                                     GIMME_V,
                                     PL_stack_sp, PL_savestack_ix);
     SV *itersave = PL_curpad[snap->loop_iter_padix];
     PL_curpad[snap->loop_iter_padix] = newSViv(cur_i); /* refcnt=1, freed by Perl_cx_poploop! */
     cx_pushloop_for(cx, &PL_curpad[snap->loop_iter_padix], itersave);
     cx->blk_loop.state_u.lazyiv.cur = cur_i + 1;     /* safe: cur_i <= end_i < IV_MAX! */
     cx->blk_loop.state_u.lazyiv.end = end_i;
     ```
     *Why `newSViv(cur_i)` is mandatory (verified in `inline.h:3079`):* `Perl_cx_poploop` restores `*svp = cx->blk_loop.itersave` and calls `SvREFCNT_dec(cursv)` on the SV sitting in `*svp`. Replacing `*svp` with a fresh refcnt=1 `newSViv(cur_i)` prevents UAF on `itersave` and leaks zero SVs. Calling `cx_pushloop_for` also populates `#ifdef USE_ITHREADS` `cx->blk_loop.oldcomppad = PL_comppad` automatically.
   * **Pattern C (`CXt_LOOP_PLAIN`, plus `CXt_BLOCK` if multi-statement `OP_ENTER` was elided):** Set `PL_op = (OP*)snap->loop_op`, call `cx_pushblock` + `cx_pushloop_plain` (and inner `cx_pushblock(CXt_BLOCK, ...)` when `rebuild_loop_cx == 3`).
2. **Restore `PL_curcop = snap->resume_cop`** (the active loop body `COP`).
3. **Materialize All Dirty Pad Lexicals & Object Fields (`DEOPT_DEST_PAD_*`):** Write back every live modified lexical/field via `jit_sv_setiv_safe` / `jit_sv_setnv_safe`.
4. **Reconstruct Mid-Expression Stack Operands** (call `rpp_extend(n)` before pushing under `PERL_RC_STACK`):
   * **`OPpTARGET_MY` (`$sum = $sum + $i`):** Push operand 1 (`DEOPT_DEST_STACK_IV`) + operand 2 (`DEOPT_DEST_STACK_IV`).
   * **`OPf_STACKED` (`$sum += $i`):** Operand 1 **MUST be `DEOPT_DEST_STACK_PAD_SV` (`PL_curpad[padix($sum)]`, materialized in Step 3)** + operand 2 (`DEOPT_DEST_STACK_IV`).
5. **Dispatch Pending Safe Signals (If `snap->check_signals != 0`):**
   * Call `PERL_ASYNC_CHECK()` directly here. Because `PL_curcop`, `cxstack`, and all pad lexicals are already 100% consistent, a `die` inside `$SIG{ALRM}` unwinds cleanly, and a non-dying handler returns directly to Step 6 so iteration `cur_i` executes **exactly once** (works uniformly on both Pattern A and single-statement Pattern C where `OP_NEXTSTATE` is nulled to `ex-nextstate`!).
6. **Return `snap->resume_op`** to `Perl_runops_standard`.

### 4.3 Normal Loop Exit & Outer-Mortal Preservation
On normal loop exit (`bb_exit_ok` / `bb_exit_unchanged`):
1. Flush all dirty unboxed accumulators (`STORE_SV_IV` / `STORE_SV_NV`) **FIRST**.
2. Return `reg->exit_op` directly **without** calling `Perl_free_tmps`. Pure M0/M1 loops allocate zero mortals, and `pp_enteriter` raises `PL_tmps_floor = PL_tmps_ix` specifically to protect pre-loop mortals (e.g. arguments on the stack in `consume(make_mortal_obj(), do { for ... })`); `pp_leaveloop` never calls `FREETMPS`. Future M2+ loops that allocate mortals must save `entry_tmps_ix` at loop entry and never free below `entry_tmps_ix`.

---

## 5. `PERL_RC_STACK` Ownership Invariants

| Logical Operation | Classic Build (`!PERL_RC_STACK`) | `PERL_RC_STACK` Build |
| :--- | :--- | :--- |
| **Push fresh numeric value (deopt)** | `SV *sv = sv_2mortal(newSViv(v)); XPUSHs(sv); PUTBACK;` | `SV *sv = newSViv(v); rpp_extend(1); rpp_push_1_norc(sv);` |
| **Push existing lexical/immortal `SV*`** | `XPUSHs(sv); PUTBACK;` | `rpp_xpush_1(sv);` |
| **Pop 2 guarded non-ROK IVs + `POPMARK` (Pattern A)** | `POPMARK; SP -= 2; PUTBACK;` | `POPMARK; rpp_popfree_to(PL_stack_sp - 2);` *(cannot fire `DESTROY`/`svt_free`: bounds guarded non-ROK/non-GMG/non-OBJECT/non-RMG `SVf_IOK`)* |
| **Pop / replace arbitrary stack slot** | `SP--;` / `*SP = sv; PUTBACK;` | `rpp_popfree_1();` / `rpp_replace_1_1(sv);` *(**`MAY_REENTER_PERL | MAY_THROW`**!)* |

* **RC-1:** Hot JIT code stays off `PL_stack_sp` (~99% of native code identical across classic and `PERL_RC_STACK`).
* **RC-2:** All stack mutations go through `#ifdef PERL_RC_STACK` C helpers matching core's `inline.h`.
* **RC-3:** Arbitrary pop/replace under `PERL_RC_STACK` is a `MAY_REENTER_PERL | MAY_THROW` barrier (`FLUSH_DIRTY_STATE` before, invalidate cached heap/field state after).
* **RC-4:** Prologue refuses entry unless `AvREAL(PL_curstack) && PL_curstackinfo->si_stack_nonrc_base == 0` (verified clean sentinel in `Perl/perl5` `run.c`/`scope.c`).

---

## 6. `JMPENV` (`setjmp`/`longjmp`) & ARM64 W^X Safety Rules

* **J-1:** Zero unmanaged native resources (`malloc`, locks, unowned SVs) across any `MAY_THROW` callout.
* **J-2:** Mandatory `FLUSH_DIRTY_STATE` before every `MAY_THROW` or `MAY_REENTER_PERL` callout.
* **J-3:** Never emit `JMPENV_PUSH` (`setjmp`) inside hot JIT frames.
* **J-4:** Safe signals (`PL_sig_pending`) checked at top of `bb_loop` before body mutation; `PERL_ASYNC_CHECK()` called strictly inside `jit_deopt_materialize` after state is consistent.
* **J-5:** Maintain 16-byte C-ABI stack alignment + frame pointers before every C callout on `x86_64` and `AArch64`.
* **W-1 (Apple Silicon / ARM64 W^X Window):** Perform all IR building and optimization on normal heap memory. Call **ZERO Perl API functions or `MAY_THROW` functions** between `ir_mem_unprotect` and `ir_mem_protect`; always invoke `ir_mem_flush` (I-cache invalidation) before `ir_mem_protect` so a `longjmp` can never leave a thread stuck in writable/non-executable mode.

---

## 7. Memory Lifecycle, `ithreads` & Code-Cache Invariants

* **L-1 (`PL_opfreehook` Eviction):** Chain `PL_opfreehook` in `BOOT:` to evict freed `OP*` entries from the `OP*` hash table (prevents slab-reuse collisions on `eval STRING` / anon subs). Guard table accesses with a mutex under `USE_ITHREADS` and skip compilation when `jit_disabled_threads != 0`.
* **L-2 (`ithreads` / `CLONE` Fail-Safe):** Export `CLONE` setting process-global atomic `jit_disabled_threads = 1`. Every compiled prologue, `PL_rpeepp`, `jit_profile_trampoline`, and `PL_opfreehook` checks `jit_disabled_threads` before touching mutable metadata, tail-calling `orig_ppaddr(aTHX)` when set.
* **L-3 (Capped Bump-Allocated Executable Arena):** Allocate native code from shared 1–4 MB bump arenas (`dstogov/ir`'s `ir_code_buffer` + `ir_mem_mmap`) capped by `PERL_JIT_MAX_CODE_MB` (default **32 MB**). Once full, stop compiling new regions cleanly (no unbounded VMA growth under `eval STRING` daemons).
* **L-4 (Safe Teardown Ordering — Never Unmap in `END`):** `END` blocks and global-destruction `DESTROY` methods still execute Perl optrees, and `perl_clone` clones `PL_exitlist` into child threads. Register teardown via **`Perl_call_atexit`** recording `owner_thx`: return immediately if `aTHX != owner_thx`, walk all live `JitRegion` entries restoring `entry_op->op_ppaddr = reg->orig_ppaddr`, and **never** unmap process-global arenas if `jit_disabled_threads != 0` (let OS reclaim on process exit).

---

## 8. M0 & M1 Torture-Test Matrix (Go / No-Go Gate)

Run every test across **(1) classic threaded**, **(2) `-DPERL_RC_STACK -DDEBUGGING`**, **(3) non-threaded `!MULTIPLICITY`**, and **(4) ASan/Valgrind**:

| Test ID | Scenario | Invariant Exercised | Expected Result |
| :--- | :--- | :--- | :--- |
| **T0.1** | `eval { jit_dummy_croak() }` & `try { ... } catch ($e) { ... }` | `JMPENV` J-1, J-3, J-5 | Clean `longjmp` unwind; `$@`/`$e` intact; zero leaks |
| **T0.2** | `eval` catching `die` after JIT updates `$sum` before throwing callout | `JMPENV` J-2 | Outer `$sum` equals exact pre-throw value |
| **T0.3** | T0.1–T0.2 under `-DPERL_RC_STACK` + `xs_wrap` non-RC caller | RC-2, RC-4 | Zero refcount assertions; clean fallback on non-RC stripe |
| **T0.4** | Repeated `eval "for my \$i (0..10) { \$s += \$i }"` (10,000×) + global-destruction `DESTROY` running JITed loop | L-1 (`PL_opfreehook`), L-3 (32 MB cap), L-4 (teardown order) | Zero slab-reuse collisions, bounded memory, zero shutdown segfaults |
| **T0.5** | Running under `perl -T` (taint mode) | `PL_tainting` (`U8`) guard | Clean fail-closed fallback to stock Perl; taint preserved |
| **T0.6** | Polymorphic loop failing entry guards 100× (`$sum` alternates string/int) | `deopt_count` circuit-breaker | Permanently restores `orig_ppaddr` after threshold; zero thrashing |
| **T1.1** | Pattern A `$sum += $i` (`OPf_STACKED`) AND `$sum = $sum + $i` (`OPpTARGET_MY`) overflowing `IV_MAX` mid-loop, PLUS `for my $i (IV_MAX-2 .. IV_MAX)` and `eval { for my $i (IV_MIN .. IV_MIN+3) {} }` | `ADD_I64_OVF`, `DEOPT_DEST_STACK_PAD_SV`, `hi < IV_MAX` + `lo > IV_MIN + 1024` guards, `CXt_LOOP_LAZYIV \| CXp_FOR_PAD` + `newSViv(cur_i)` rebuild | Exact parity with stock Perl on all cases (including `IV_MIN` croak); zero `-DDEBUGGING` refcount/UAF errors |
| **T1.2** | `const 0` (`READONLY|PROTECT`), `SVt_PVIV` bound (`"100" + 0`), truncated float `1.5` (`int()`), `SvIsCOW`/`SvOOK` accumulator | §3.2 verified masks + uniform `SvANY` | `const 0` & `"100"+0` hit JIT fast path; `1.5` bails cleanly; zero PV/CoW leaks |
| **T1.3** | Inter-pad alias (`for my $alias ($a) { for my $i (0..10) { $a += $alias } }`), tied scalar, overloaded object, `for my $i (0..$n) { $i = 99 }`, loop-local uninitialized `my $tmp` | `SvREFCNT == 1` aliasing guard, entry guards, `$i` immutability, `OPpLVAL_INTRO` rule | Exact parity with stock Perl (e.g., `2048`, not `12`) |
| **T1.4** | Tight Pattern A and single-stmt Pattern C loops interrupted by `alarm(1)` + `$SIG{ALRM} = sub { die "timeout" }` inside `eval` | Top-of-loop `PL_sig_pending` + direct `PERL_ASYNC_CHECK()` in trampoline | Terminates within ~1s, exact sum (zero double-executed `i`) |
| **T1.5** | `perl -d`, outer mortal preservation `consume(make_mortal_obj(), do { my $s = 0; for my $i (0..10) { $s += $i } $s })`, complex bounds `0 .. $n - 1`, and `for my $i (0 .. $sum) { $sum += $i }` | `PL_perldb`, outer `PL_tmps_floor` preservation, `POPMARK` + `PERL_RC_STACK` self-alias `SvREFCNT` parity | Zero premature `DESTROY` / stack / markstack / mortal leaks; exact parity across classic & `PERL_RC_STACK` |
| **T1.6** | `use integer` wraparound (`OP_I_ADD`), `IV_MIN / -1`, `OP_DIVIDE`, `-1 % 5`, `NaN` comparisons | Arithmetic semantics rules (§2.2, `04 §2`) | Zero `SIGFPE`, exact Perl parity on `NV` div, floor mod, and `NaN` |
| **T2.1–T2.2** | `feature 'class'` `PAD_IS_OBJECT_FIELD` mutation across method call + `PERL_RC_STACK` `DESTROY` on stack pop | `PAD_IS_OBJECT_FIELD` barrier + RC-3 | Zero stale fields, zero UAF, clean `eval` capture |
