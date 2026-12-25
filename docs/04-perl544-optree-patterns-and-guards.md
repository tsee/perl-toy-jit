# Research Artifact 04: Perl 5.44 Post-Peephole Optree Patterns & Recognizer Guard Specification (v4 — Stabilized)

> **Artifact ID:** `04-perl544-optree-patterns-and-guards.md`  
> **Builds On:** `01-core-baseline-and-rc-stack.md`, `02-prior-art-and-architecture-taxonomy.md`, `03-strategy-and-backend-selection.md`  
> **Status:** Stabilized & empirically verified against live `perl -MO=Concise`, `Devel::Peek`, and `CORE/*.h` (`07-adversarial-review-and-errata.md`).  
> **Target Version:** Perl 5.44.0 (5.38–5.45+ compatible)  
> **Stage:** Phase 1 — Optree Pattern Analysis & Frontend Recognizer Spec (No Implementation Yet)

---

## 1. Strict Whitelist Rule & Lazy Runtime Recognition

Use `PL_rpeepp` **only** to tag candidate entry ops with `jit_profile_trampoline`—run the recognizer **lazily at runtime** (`PERL_JIT_THRESHOLD`, default `50` in M1, `1` in M0/tests) after `CHECK`/`INIT` and any other XS `PL_rpeepp` chains have completed.

**Strict Opcode & Flag Whitelist (Never Blacklist):**
New Perl 5.36–5.46 opcodes (`OP_PUSHDEFER` for `feature 'defer'`, `OP_ENTERTRYCATCH` for `feature 'try'`, `OPpPAD_STATE`, etc.) carry subtle loop-exit and unwind semantics. The recognizer MUST **explicitly whitelist every accepted `op_type`, `op_flags` bit, and `op_private` bit**—rejecting any unrecognized op or flag bit cleanly without compiling.

### What `Perl_peep` / `Perl_rpeep` Already Provides
1. **Threaded CFG:** `op_next` + `cLOGOP->op_other`.
2. **Target Fusion (`OPpTARGET_MY`) vs. In-Place Mutators (`OPf_STACKED`):**
   * `$sum = $sum + $x` → `OP_ADD` with **`OPpTARGET_MY`** (`op_private`), writing directly into `PL_curpad[op->op_targ]`.
   * `$sum += $x` → `OP_ADD` with **`OPf_STACKED`** (`op_flags`), mutating stack operand 1 in place.
   * **Both forms must be distinguished** because they have different deoptimization stack contracts (`05-perl-ir-deopt-and-jmpenv-protocol.md §4.3`).
3. **Lexical Declaration Compression (`OP_PADRANGE`):** Fuses `my ($a, $b, $c)`.
4. **Super-Op Fusion:** `OP_MULTIDEREF`, `OP_AELEMFAST_LEX`, `OP_MULTICONCAT`, `OP_PADSV_STORE` (Perl 5.38+, fusing `my $tmp = expr`), and (in Perl 5.44.0 `opnames.h`) `OP_MULTIPARAM` (`426`, `UNOP_AUX`, `struct op_multiparam_aux` with `n_positional`, `slurpy`, named params, pad indices) + `OP_PARAMTEST` (`427`) / `OP_PARAMSTORE` (`428`) *(always use enum names, never hardcoded numbers)*.

---

## 2. Hot Loops (Milestone M0/M1 Correctness & Plumbing Harness)

### Pattern A: Lazy Integer Range Loop — `for my $i (0 .. $n) { ... }` *(Primary M0/M1 Target)*

**Empirically Verified Post-Peephole Chain (`perl -MO=Concise,-exec`):**
```text
[1] pushmark (s) -> lower bound (any expr) -> upper bound (any expr)
[2] enteriter (vKS/LVINTRO, OPf_STACKED, op_targ = padix of $i)   <-- DIRECT HOOK (op_ppaddr = code_fn)
        │
        ▼ (op_next -> loop latch)
[3] iter (s)
[4] and (LOGOP, vK/1) ──(false: op_next)────────────────────────► [7] leaveloop (vK/2)
        │ (true: op_other)
        ▼
[5] nextstate (COP: FREETMPS, line/hints)
    ... loop body ops ...
[6] unstack (v) ──► [3] iter
```

**Empirically Verified Child Tree of `OP_ENTERITER` (Range vs. Array vs. List):**
* **Range `for my $i (0 .. $n)`:** `enteriter` has `OPf_STACKED` (`S`) AND its child list is `ex-pushmark` → `ex-list` (`pushmark` → `lo` → `hi`) — **NO `OP_PADAV`/`OP_RV2AV`**, and **`OP_PUSHMARK` IS LIVE**!
* **Array `for my $x (@a)`:** `enteriter` ALSO has `OPf_STACKED` (`S`), with child `pushmark` → `padav`/`rv2av` (pushing 1 `AV*` above mark).
* **List `for my $i (0, $n)`:** `enteriter` does **NOT** have `OPf_STACKED` (`vK/LVINTRO`).
* **Recognizer Rule:** Require exact `enteriter->op_flags == (OPf_WANT_VOID | OPf_KIDS | OPf_STACKED)` (rejecting scalar/list/unknown context at the tail of `do {}`/`eval {}`/`sub {}`, and rejecting `OPf_PARENS` on multi-var `for my ($i, $j)`), exact `enteriter->op_private == OPpLVAL_INTRO` (loop-scoped `my $i`, never outer lexical), `enteriter->op_targ != 0` (lexical, not package glob), exact `iter->op_targ == 0 && iter->op_private == 0` (rejects n-at-a-time `how_many - 1`, `OPpITER_REFALIAS`, `OPpITER_REVERSED`, `OPpITER_INDEXED`), `(leaveloop->op_flags & OPf_WANT) == OPf_WANT_VOID`, child list structure with live `OP_PUSHMARK` and 2 bound subtrees (not `OP_PADAV`/`OP_RV2AV`), and verify at runtime `(PL_stack_sp - (PL_stack_base + TOPMARK)) == 2`.

**Locked Peek-Before-Pop Entry Protocol:**
1. Check `PL_perldb == 0`, `PL_tainting == 0` (`U8`), `jit_disabled_threads == 0`, clean `PERL_RC_STACK` (`AvREAL(PL_curstack) && si_stack_nonrc_base == 0`).
2. Verify `(PL_stack_sp - (PL_stack_base + TOPMARK)) == 2`; peek `sv_lo = PL_stack_sp[-1]`, `sv_hi = PL_stack_sp[0]`.
3. Guard `sv_lo` and `sv_hi` with `JIT_SV_READ_BOUND_IV_*` (public `SVf_IOK`, no `SVf_NOK`, no `SVf_IVisUV`, no `SVf_ROK`, no `SVs_GMG`, no `SVs_OBJECT`, no `SVs_RMG` — **allows `SVf_READONLY` constants and CoW `PVIV` dualvars**, while preventing `rpp_popfree_2_NN()` from firing `DESTROY`/`svt_free` and matching `S_outside_integer` on `NV` dualvars).
4. Unbox `lo` and `hi` uniformly via `SvANY(sv) + JIT_OFF_XPVIV_IV`; **guard `lo > IV_MIN + 1024 && hi > IV_MIN + 1024 && hi < IV_MAX`**. On 64-bit Perl (`!NV_PRESERVES_UV`), `pp_enteriter` only takes its fast integer path for `lo >= 0 && hi >= 0` and otherwise calls `S_outside_integer()` (which dies on `[IV_MIN, IV_MIN + 512]` due to `double` rounding); guarding `lo > IV_MIN + 1024` preserves exact parity for negative ranges, while `hi < IV_MAX` ensures `lazyiv.cur = cur_i + 1` never wraps signed `IV_MAX` on deopt!
5. Guard every promoted lexical in `PL_curpad[]` (for written `PAD_PRIVATE_LEXICAL` accumulators: exact `SvFLAGS(sv) == (SVt_IV | SVf_IOK | SVp_IOK)` AND **`SvREFCNT(sv) == 1`** — or `1 + (sv_lo == sv) + (sv_hi == sv)` pre-pop under `PERL_RC_STACK` — to prove zero inter-pad or external `\$var` aliasing!).
6. **If ANY entry guard fails:** Call cold `jit_entry_bailout(aTHX_ reg)` (increments `deopt_count`, permanently de-installs at threshold 16, tail-calls `orig_ppaddr(aTHX)`) with stack and markstack **100% untouched**.
7. **If ALL entry guards pass:** Call `jit_enteriter_pop_2_clean_ivs(aTHX)` (`POPMARK` + `#ifdef PERL_RC_STACK`-safe pop of the 2 guarded non-ROK/non-OBJECT/non-RMG `SVf_IOK` bounds — cannot trigger `DESTROY` or `svt_free`).

### Pattern B: Array Iteration Loop — `for my $x (@arr) { ... }` *(M2 Target)*
* `OP_ITER` aliases `$x` directly to `AvARRAY(av)[ix]`; mutating `@arr` can reallocate `AvARRAY(av)` mid-loop. Only unbox `$x` in M2 if static analysis proves `$x` is read-only and `@arr` never mutates or escapes.

### Pattern C: C-Style `for` & `while` Loops — `for (my $i = 0; $i < $n; $i++) { ... }`
Require `(enterloop->op_flags & OPf_WANT) == OPf_WANT_VOID` and `(leaveloop->op_flags & OPf_WANT) == OPf_WANT_VOID`.
**Two Empirical `perl -MO=Concise` Findings to Handle Explicitly:**
1. **Single-statement body nulls `OP_NEXTSTATE` (`ex-nextstate`):** `enterloop -> padsv($i) -> padsv($n) -> lt -> and(other->e) -> [ex-nextstate] -> padsv($sum) -> padsv($i) -> add -> padsv($i) -> preinc -> unstack -> padsv($i)`. Signal deopt therefore **cannot** rely on resuming at a live `OP_NEXTSTATE`—instead, `jit_deopt_materialize` invokes `PERL_ASYNC_CHECK()` directly once state is materialized (`05 §4.3`).
2. **Multi-statement body wraps statements in `OP_ENTER` ... `OP_LEAVE`:** Whitelist a matched inner `OP_ENTER`/`OP_LEAVE` pair in Pattern C only when the body contains no `local`, `defer`, `eval`, or uninitialized `OPpLVAL_INTRO` lexicals; on mid-body deopt inside a multi-statement Pattern C loop, rebuild the elided `CXt_BLOCK` via `cx_pushblock`.

### Perl Arithmetic Semantics Traps (Must Distinguish in Recognizer)
| Perl Op / Context | Exact Perl Semantics | Perl-IR Lowering & Required Guards |
| :--- | :--- | :--- |
| **`OP_ADD`, `OP_SUBTRACT`, `OP_MULTIPLY`, `OP_PREINC`** (default) | Signed 64-bit overflow promotes seamlessly to IEEE-754 `NV` *(note: `pp_add` on `NV+NV` also uses `lossless_NV_to_IV` to preserve 64-bit `IV` precision above `2^53`; M1 `NV` mode must guard or reject exact-integer `NV`s > `2^53`)* | `ADD_I64_OVF` / `SUB_I64_OVF` / `MUL_I64_OVF` / `INC_I64_OVF` → cold side-exit to overflowing op |
| **`OP_I_ADD`, `OP_I_SUBTRACT`, `OP_I_MULTIPLY`** (`use integer`) | Truncates `NV` inputs to `IV`; wraps on 64-bit overflow (no `NV` promotion) | Guard `SVf_IOK` inputs, lower to `ADD_I64_WRAP` / `SUB_I64_WRAP` / `MUL_I64_WRAP` |
| **`OP_DIVIDE`** (default) | **ALWAYS floating-point `NV`**, never truncating integer division | Guard divisor `!= 0.0` → `DIV_F64` (never integer `sdiv`!) |
| **`OP_I_DIVIDE`, `OP_I_MODULO`** (`use integer`) | Truncating signed integer division/remainder; **`IV_MIN / -1` traps `SIGFPE` on `x86_64` `idiv`!** | Guard `b != 0 && !(a == IV_MIN && b == -1)` → side-exit before hardware `idiv` |
| **`OP_MODULO`** (default) | Floor / unsigned modulo (`-1 % 5 == 4`, NOT C's `-1`) | **Never** lower to raw signed C `%`; either bail out or emit exact floor-mod sequence |
| **`CMP_F64`** (`<`, `<=`, `>`, `>=`, `==`, `!=`) | IEEE-754 `NaN` is unordered (`NaN < x` and `NaN >= x` are BOTH false) | Preserve exact ordered/unordered condition codes; never invert `!(a < b)` to `a >= b` |

### M1 Recognizer Checklist (Complete)
* **Strict whitelist** on all op types, `op_flags`, and `op_private` bits.
* **Pattern A:** Require exact `enteriter->op_flags == (OPf_WANT_VOID | OPf_KIDS | OPf_STACKED)`, `OPpLVAL_INTRO` (loop-scoped `my $i`), `enteriter->op_targ != 0`, `iter->op_targ == 0 && iter->op_private == 0`, `(leaveloop->op_flags & OPf_WANT) == OPf_WANT_VOID`, live `OP_PUSHMARK` + 2 bound subtrees (not `AV`), reject `OPpITER_REVERSED`/`OPpITER_DEF`/`OPpITER_REFALIAS`/`OPpITER_INDEXED`/multi-var `foreach`, and **forbid any write or `\$i` targeting `$i`** inside the body.
* **Loop-local `my $tmp` (`OPpLVAL_INTRO` inside body, including `OP_PADSV_STORE` on Perl 5.38+):** Allow **only** if `$tmp` is definitely assigned before any read on every path through the body (dead at backedge, never written back on exit); otherwise reject (preserves Perl's per-iteration `SAVECLEARSV` reset to `undef`).
* **Escapes & non-local control flow:** Reject outer-label `next`/`last`/`redo`, `OP_GOTO`, `OP_ENTEREVAL`, `OP_ANONCODE`, `OP_SREFGEN` (`\$var`), `OP_PUSHDEFER`, `OP_ENTERTRYCATCH`, `OPpPAD_STATE`, and `OPpTARGET_MY` targeting outer captured lexicals in M1.

---

## 3. `OP_MULTIDEREF` (Milestone M2 — Priority 1: Blessed-Hash OO & Arrays)

`Perl_peep` collapses almost every array/hash dereference chain into `OP_MULTIDEREF`, and existing CPAN OO (`Moo`, `Moose`, plain blessed hashes) overwhelmingly executes `$self->{const_key}`. **Constant-key `HV` reads are M2 Priority 1** (ahead of `feature 'class'`).

### M2 Fast-Path Subset (Rvalue Only, Lexical Roots & Const/Lexical Indices)
1. Require `(!(op->op_flags & OPf_MOD) || (op->op_private & OPpLVAL_DEFER))` and `!(op->op_private & (OPpLVAL_INTRO | OPpMULTIDEREF_EXISTS | OPpMULTIDEREF_DELETE))`.
2. **RV Deref (`*_rv2hv_*` / `*_rv2av_*`):** Guard `SvROK(sv)` + `!SvAMAGIC(sv)` (i.e., `!SvOBJECT(rv)` or `!HvAMAGIC(SvSTASH(rv))`) + `!SvMAGICAL(sv)` → `target = SvRV(sv)`.
3. **HV Indexing (`$self->{const_key}` — Priority 1):** Guard `SvTYPE(hv) == SVt_PVHV`, `!SvRMAGICAL(hv)`, `HvSHAREKEYS(hv)`, and `HvARRAY(hv) != NULL`. Index `HvARRAY(hv)[SvSHARED_HASH(key_sv) & HvMAX(hv)]`, walk short `HE*` chain comparing shared `HEK` pointer equality (`HeKEY_hek(he) == key_hek`), load `val = HeVAL(he)`, and guard `val != NULL && val != &PL_sv_undef` (under `OPpLVAL_DEFER`, `pp_multideref` constructs an `SVt_PVLV` proxy even on a hit to `&PL_sv_undef`). On miss or `&PL_sv_undef`: **always bail out to `pp_multideref`** (never yield `&PL_sv_undef` directly due to `HEK_FLAGS` encoding-insensitive lookup rules in `hv.c`).
4. **AV Indexing (`$arr[$i]` / `$aref->[$i]` / `OP_AELEMFAST_LEX` — Priority 2):** Guard `SvTYPE(av) == SVt_PVAV`, `!SvRMAGICAL(av)`, single unsigned bounds check `(UV)idx <= (UV)AvFILLp(av)`, load `elem = AvARRAY(av)[idx]`, guard `elem != NULL`.

---

## 4. `feature 'class'` (`SVt_PVOBJ`, M2 Priority 3) & `feature 'signatures'` (`OP_MULTIPARAM`, M3)

* **`feature 'class'` (`OP_METHSTART`):** Validates `$self` (`SVt_PVOBJ`), shifts `$self` into pad slot 1, and **aliases `PL_curpad[padix] = ObjectFIELDS(self_obj)[fieldix]`** for every accessed field (body uses ordinary `OP_PADSV`). Skip internal `OPpINITFIELDS` / `OP_INITFIELD` CVs.
  * **Aliasing Rule:** Mark aliased pad slots `PAD_IS_OBJECT_FIELD` (shared heap state: allowed in registers across pure non-escaping blocks/loops, **MUST flush before any escaping callout/bailout/return and reload after**). Isolate aux parsing behind `jit_extract_methstart_fields()` for future `blead` changes (issue `#24393`).
  * **Runtime Guards:** `SvROK(invocant)`, `SvTYPE(SvRV) == SVt_PVOBJ`, `SvOBJECT`, `SvSTASH == cached_stash`, `mro_meta->pkg_gen == cached_gen`, `fieldix <= ObjectMAXFIELD(obj)`, `ObjectFIELDS(obj)[fieldix] != NULL`.
* **`feature 'signatures'` (`OP_MULTIPARAM`, `OP_PARAMTEST`, `OP_PARAMSTORE`):** Copies positional args by value (no `@_` aliasing).
  * **M3 v1 Pure-Leaf Scope:** Restrict initial M3 inlining strictly to **pure leaf subs and `class`/hash getters** (positional-only `slurpy == 0`, no named params, no `@_`, no `caller()`, no `wantarray` unless folded, no escaping calls, no `die` on fast path) so any guard failure inside the inlined body occurs before observable mutation and side-exits cleanly back to the caller's `OP_ENTERSUB` without synthesizing a `CXt_SUB` frame.
