# Research Artifact 07: Adversarial Design Review & Stabilization Log (Rounds 1–3 — Final)

> **Artifact ID:** `07-adversarial-review-and-errata.md`  
> **Scope:** Three adversarial + empirical verification rounds against live `perl -MO=Concise`, `Devel::Peek`, and `CORE/*.h` (`sv.h`, `inline.h`, `cop.h`, `intrpvar.h`, `op.h`, `perl.h`).  
> **Status:** **STABILIZED (v4).** All verified defects and regressions caught during review have been patched directly into `AGENTS.md`, `INDEX.md`, and Artifacts `01`–`06`. Zero known open bugs remain prior to M0.1.

---

## 1. Round 1 Findings (Conceptual Audit — Patched in v2, Retained in v4)

1. **Bug R1.1 (`SvIVX` offset on `SVt_PVIV`/`SVt_PVNV`):** v1 read `sv_u.svu_iv` on any `SVf_IOK` SV, reading a `char*` pointer on `SVt_PVIV`. **Fix:** Uniform `SvANY(sv) + JIT_OFF_XPVIV_IV` (expanded in Round 2/3 to ALL IV & NV reads/writes).
2. **Bug R1.2 (Pattern A stack contract):** Locked hook point to `OP_ENTERITER` with peek-before-pop guards and `#ifdef PERL_RC_STACK`-safe popping.
3. **Bug R1.3 (Mid-loop deopt):** Added `DEOPT_DEST_STACK_PAD_SV` for `OP_ADD | OPf_STACKED` (`$sum += $i`); moved `PL_sig_pending` check to top of `bb_loop` before body mutation; forbade Pattern A mutations to `$i` and restricted M1 to loop-scoped `my $i`.
4. **Bug R1.4 (Lifecycle):** Added `PL_opfreehook` eviction (`L-1`), `CLONE` thread fail-safe (`L-2`), and shared bump-allocated executable arenas (`L-3`).
5. **Strategic R1.5:** Split `OP_I_ADD` (`WRAP`) from `OP_ADD` (`OVF`), moved lazy tiering into M1, made blessed-hash `$self->{const_key}` `OP_MULTIDEREF` M2 Priority 1, and corrected `vnmakarov/mir`'s non-SSA optimizer notes.

---

## 2. Round 2 & Round 3 Findings (Empirical Verification Against `perl` & `CORE/*.h` — Patched in v4)

### Regression Caught & Reverted Before Shipping
* **Pattern A `OP_PUSHMARK` / `POPMARK`:** An intermediate Round 2 draft assumed `OP_FLOP`-optimized ranges had no live mark and proposed removing `POPMARK`. Running `perl -MO=Concise,-exec` on `for my $i (0 .. $n)` proved **`OP_PUSHMARK` IS live** (`pushmark -> lo -> hi -> enteriter vKS/LVINTRO`), confirming `TOPMARK` check + `POPMARK` is mandatory—and that checking `sp - (sbase + mark) == 2` plus inspecting `OP_ENTERITER`'s child tree cleanly distinguishes range loops from `OPf_STACKED` array loops.

### Critical Showstoppers Caught by Reading `CORE/*.h` & `Devel::Peek`
1. **`SVf_THINKFIRST` in READ masks broke 100% of `OP_CONST` literals (`sv.h:433` + `Devel::Peek`):** `SVf_THINKFIRST` contains `SVf_READONLY | SVf_PROTECT | SVf_IsCOW`, and `const[IV 0]` ALWAYS has `(IOK, READONLY, PROTECT, pIOK)`. **Fix:** `JIT_SV_READ_IV_MASK = (SVf_IOK | SVf_IVisUV | SVf_ROK | SVs_GMG) == SVf_IOK` (verified against `sv.h:1042` `SvIOK_nog` and `Devel::Peek` across `SVt_IV`, `const 0`, `SVt_PVIV` CoW dualvar, and truncated `1.5` float).
2. **`SVf_AMAGIC` is stash-only (`sv.h:447`):** On scalar SVs, bit `0x10000000` is `SVf_IsCOW`; `SVf_ROK == 0` already guarantees `!SvAMAGIC(sv)` on scalars. Removed `SVf_AMAGIC` from scalar masks and tightened `JIT_SV_WRITE_MASK` to `(SVTYPEMASK | SVf_OK | SVf_IVisUV | SVf_OOK | SVf_THINKFIRST | SVs_GMG | SVs_SMG) == (SVt_IV | SVf_IOK | SVp_IOK)` (so inline writes need zero flag updates).
3. **`Perl_cx_poploop` UAF hazard on `CXt_LOOP_LAZYIV` rebuild (`inline.h:3079`):** `Perl_cx_poploop` restores `*svp = cx->blk_loop.itersave` and calls `SvREFCNT_dec(cursv)` on `*svp`. **Fix:** `jit_deopt_materialize` MUST replace `PL_curpad[loop_iter_padix]` with a fresh refcnt=1 `newSViv(cur_i)`, set `PL_op = (OP*)snap->loop_op` before `cx_pushloop_for`, push `CXt_LOOP_LAZYIV | CXp_FOR_PAD` BEFORE pushing mid-expression stack operands (for exact `blk_oldsp`), and guard `hi < IV_MAX` at loop entry so `lazyiv.cur = cur_i + 1` never wraps signed `IV_MAX`.
4. **Exact `intrpvar.h` field widths (`intrpvar.h:48,74,472,517`):** `PL_tainting` is 1-byte `bool` (`U8`), `PL_perldb` is 4-byte `U32`, `PL_sig_pending` is 4-byte `int`, and `PL_tmps_ix`/`floor` are 8-byte `SSize_t` (`I64`). Added mandatory `_Static_assert` guards in `jit_perl_offsets.h`.
5. **Pattern C `ex-nextstate` & `OP_ENTER`/`OP_LEAVE` (`perl -MO=Concise`):** Single-statement Pattern C nulls `OP_NEXTSTATE` (so `jit_deopt_materialize` calls `PERL_ASYNC_CHECK()` directly when `snap->check_signals` is set), and multi-statement Pattern C wraps the body in `OP_ENTER`..`OP_LEAVE` (explicitly handled in Artifacts 04 & 05).
6. **Inter-pad & external aliasing (`sv_a == sv_b`):** Added `SvREFCNT(sv) == 1` entry guard on written `PAD_PRIVATE_LEXICAL` slots to rule out `for my $alias ($a)` and external `\$a` aliasing in 1 instruction.
7. **Direct `op_ppaddr = code_fn` dispatch + `deopt_count` circuit-breaker:** Removed hot-path hash-table lookup, split `bb_entry_bail_raw` (for threads/debugger/taint, zero counter writes) from `bb_entry_bail` (`deopt_count` threshold → permanent restore of `orig_ppaddr`), and replaced silent `!cand` skip with `Perl_croak`.
8. **Remaining safety & operational hardening:** Added `!MULTIPLICITY` `LOAD_PL_FIELD` support, `PL_tainting` (`-T`) guard, normal-exit `MAYBE_FREE_TMPS` (strictly after `STORE_SV_*`, setting `PL_curcop`/`PL_op`), ARM64 W^X zero-throw window (`W-1`: `unprotect`..`ir_mem_flush`..`protect`), `Perl_call_atexit` teardown restoring all `op_ppaddr` before unmapping arenas (`L-4`, never unmap in `END`), 32 MB code-cache cap (`L-3`), strict opcode/flag whitelisting, loop-local `my $tmp` definitely-assigned rule, and Perl arithmetic edge cases (`OP_DIVIDE` always `NV`, `IV_MIN / -1` `SIGFPE` guard, floor `OP_MODULO`, `NaN` comparisons).
9. **Strategic streamlining:** Dropped dual-backend M0 spike in favor of **`dstogov/ir` only** (`vnmakarov/mir` Plan B), moved lazy runtime compilation out of `PL_rpeep` (`PERL_JIT_THRESHOLD=50`), added real-world macro-benchmark suite at M0.5, and scoped M3 v1 inlining to pure leaf subs/getters (no `CXt_SUB` synthesis).

---

## 3. Core-Header Items Already Verified vs. Remaining M0.1 Target Checks

* **Already verified empirically:** `si_stack_nonrc_base == 0` clean sentinel, `OP_MULTIPARAM` (433) / `OP_PARAMTEST` (434) / `OP_PARAMSTORE` (435), `SvIVX`/`SvNVX` uniform `SvANY` layout, `SVf_IOK` vs `SVp_IOK`, `SVf_THINKFIRST`/`SVf_AMAGIC` bits, `Perl_cx_pushblock` / `Perl_cx_pushloop_for` / `Perl_cx_poploop`, `intrpvar.h` field widths, and Pattern A/C `B::Concise` trees.
* **Confirm on target Perl 5.44 binary in `t/00-abi-offsets.t`:** Run `jit_verify_perl_abi(aTHX)` + `_Static_assert`s on your exact local Perl 5.44 threaded, `-DPERL_RC_STACK -DDEBUGGING`, and `!MULTIPLICITY` builds before starting M0.2.
