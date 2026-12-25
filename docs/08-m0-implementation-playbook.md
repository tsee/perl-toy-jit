# Research Artifact 08: M0 Implementation Playbook (`dstogov/ir` Vendoring, `pp_enteriter`/`pp_iter` Audit, 3-Build CI Matrix & Macro-Benchmark Opcode Profile)

> **Artifact ID:** `08-m0-implementation-playbook.md`  
> **Builds On:** `04-perl544-optree-patterns-and-guards.md`, `05-perl-ir-deopt-and-jmpenv-protocol.md`, `06-backend-api-and-m0-spike-spec.md`  
> **Purpose:** Concrete build, API, verification, and benchmark reference so Antigravity can execute M0.1–M0.5 with zero guesswork or API hallucination.

---

## 1. `dstogov/ir` Exact Vendoring & Build Playbook

### 1.1 Critical Build Discovery: Compile `minilua.c` at Build Time (Do NOT Pre-Generate a Single `ir_emit_x86.h`)
Inspecting `php-src/ext/opcache/config.m4` and `dstogov/ir` uncovered an important portability trap in earlier drafts:
* **`ir_emit_x86.h` is OS/ABI-specific, not just CPU-specific.** Pre-generating a single Linux `ir_emit_x86.h` breaks macOS and Windows builds because `dynasm` takes OS-specific flags:
  * **Linux `x86_64`:** `-D X64=1` (against `ir_x86.dasc`, `IR_TARGET_X64`)
  * **macOS `x86_64`:** `-D X64APPLE=1 -D X64=1` (against `ir_x86.dasc`, `IR_TARGET_X64`)
  * **Windows `x86_64`:** `-D X64=1 -D X64WIN=1` (against `ir_x86.dasc`, `IR_TARGET_X64`)
  * **`AArch64` (Linux / Apple Silicon):** against `ir_aarch64.dasc` (`IR_TARGET_AARCH64`; check `dstogov/ir/Makefile` for any Apple-specific flag on `ir_aarch64.dasc` during M0.3)
* **Zero external Lua dependency anyway:** `dstogov/ir` ships **`dynasm/minilua.c`** (a tiny single-file pure-C Lua subset) inside the repository. `Makefile.PL` simply adds a `postamble` rule that compiles `minilua` using Perl's own `$Config{cc}` (plus `-lm` on Unix) and runs:
  ```sh
  ./minilua vendor/ir/dynasm/dynasm.lua $DASM_FLAGS -o vendor/ir/ir_emit_x86.h vendor/ir/ir_x86.dasc
  ```
  (or `ir_emit_aarch64.h` from `ir_aarch64.dasc` on ARM64). This keeps the toolchain **100% pure C** with zero external dependencies while generating the exact ABI emitter for every OS/arch.

### 1.2 Exact `dstogov/ir` Core C Source List (PHP 8.4/8.5 Subset)
When vendoring a pinned commit of `github.com/dstogov/ir` into `vendor/ir/`, you do **not** need its CLI, LLVM emitter, or test suite—only these core files:

| Role | Files in `vendor/ir/` |
| :--- | :--- |
| **Public Headers** | `ir.h`, `ir_builder.h` |
| **Internal Headers** | `ir_private.h`, `ir_fold.h`, `ir_x86.h`, `ir_aarch64.h`, `ir_elf.h` (+ build-generated `ir_emit_x86.h` or `ir_emit_aarch64.h`) |
| **Core C Sources (Mandatory)** | `ir.c`, `ir_strtab.c`, `ir_cfg.c`, `ir_sccp.c`, `ir_gcm.c`, `ir_ra.c`, `ir_emit.c`, `ir_patch.c`, `ir_check.c` *(also include `ir_ra_simple.c` if present in your pinned 2026 commit)* |
| **Debug / Profiling Sources (Recommended)** | `ir_dump.c`, `ir_save.c`, `ir_gdb.c`, `ir_perf.c`, `ir_cpuinfo.c` (skip `ir_disasm.c` unless `libcapstone` is detected; set `-DHAVE_CAPSTONE_CAPSTONE_H=0`) |
| **Build-Time Emitter Generator** | `dynasm/minilua.c`, `dynasm/dynasm.lua`, `dynasm/dasm_*.lua`, `ir_x86.dasc`, `ir_aarch64.dasc` |

### 1.3 Verified `dstogov/ir` C-API Idioms for `src/jit_codegen_ir.c`
* **Target Macro:** Pass `-DIR_TARGET_X64` on `x86_64` or `-DIR_TARGET_AARCH64` on `arm64`/`aarch64`.
* **Context Lifecycle & Arena Attachment:**
  ```c
  ir_ctx ctx;
  ir_init(&ctx, IR_OPT_FOLDING | IR_OPT_CFG | IR_OPT_CODEGEN, 64, 256);
  ctx.ret_type = IR_ADDR;
  ctx.code_buffer = &g_jit_code_arena; /* ir_code_buffer { start, end, pos } */
  ```
* **W^X Executable Memory Sequence (Enforces Rule W-1):**
  1. Allocate 1–4 MB arena chunks once via `void *p = ir_mem_mmap(chunk_size);` (check total bytes against `PERL_JIT_MAX_CODE_MB`, default 32 MB).
  2. Run ALL Perl optree inspection, Perl-IR construction, and `ir_build_cfg` / `ir_sccp` / `ir_gcm` / `ir_schedule` / `ir_match` / `ir_assign_virtual_registers` / `ir_compute_dessa_moves` / `ir_reg_alloc` on normal heap memory while the executable arena remains **RX (protected)**.
  3. **Zero-Throw W^X Emit Window:**
     ```c
     ir_mem_unprotect(arena_base, arena_size);
     size_t code_size = 0;
     void *entry = ir_emit_code(&ctx, &code_size);
     if (entry) {
         ir_mem_flush(entry, code_size); /* mandatory ARM64 I-cache invalidation */
     }
     ir_mem_protect(arena_base, arena_size);
     ir_free(&ctx);
     ```
     Never invoke any Perl API function (`Newx`, `Perl_croak`, `Perl_warn`) inside `ir_mem_unprotect`..`ir_mem_protect`.
* **Verified Builder Macros (`ir_builder.h`):**
  * Entry/params: `ir_START()`, `ir_PARAM(IR_ADDR, "thx", 1)` (omit under `!MULTIPLICITY`).
  * Memory & offsets: `ir_LOAD_A(addr)`, `ir_LOAD_I64(addr)`, `ir_LOAD_U32(addr)`, `ir_LOAD_U8(addr)`, `ir_ADD_OFFSET(base, off)`, `ir_STORE(addr, val)`.
  * Loops & PHIs: `ir_LOOP_BEGIN(ir_END())`, `ir_PHI_2(IR_I64, init, IR_UNUSED)`, `ir_LOOP_END()` (then patch back-edge operand via `ir_PHI_SET_OP(phi, 2, next_val)` — verify exact helper name in pinned `ir_builder.h`).
  * Checked 64-bit overflow: `IR_ADD_OV` / `IR_SUB_OV` / `IR_MUL_OV` paired with `IR_OVERFLOW` projection feeding `ir_IF(ovf)` → **`ir_IF_TRUE_cold(if_ovf)`** (verified in PHP 8.4/8.5 `zend_jit_ir.c`) → `ir_CALL_N(...)` → `ir_RETURN(op)`.
  * Note on `ir_emit.c` + UBSan: PHP issue `#20992` (Jan 2026) noted minor `-fsanitize=undefined` link quirks with `minilua`; always compile `minilua` **without** sanitizer flags (it's a build-time host tool only), and apply `-fsanitize=address` only to the XS module + vendored `ir_*.c` objects.

---

## 2. Exact Perl 5.44 `PP(pp_enteriter)` & `PP(pp_iter)` Verification Checklist

Before finalizing `jit_deopt_materialize` in Step M0.2, run one quick grep on your local Perl 5.44 source tree to confirm the exact `lazyiv.cur` pre/post-increment convention:

```sh
git -C /path/to/perl5 grep -n -A 40 'CXt_LOOP_LAZYIV' pp_ctl.c pp_hot.c
```

### Already Empirically Verified (Confirmed in `CORE/opcode.h`, `CORE/inline.h`, & Live `perl`)
1. **`OP_ENTERITER` allowed `op_private` bits (`opcode.h:3237`):** `(OPpITER_REVERSED | OPpITER_DEF | OPpOUR_INTRO | OPpLVAL_INTRO)`.
   * **Important catch:** Notice **`OPpOUR_INTRO`** (`for our $i (0 .. $n)`). Our strict whitelist accepts ONLY `op_private == OPpLVAL_INTRO` (rejecting `OPpOUR_INTRO`, `OPpITER_REVERSED`, and `OPpITER_DEF`).
2. **Range edge cases verified against `v5.44.0` (`pp_ctl.c`, `pp_hot.c`) & live `perl`:**
   * `for my $i (IV_MAX - 2 .. IV_MAX)` uses `CXt_LOOP_LAZYIV` and runs 3 iterations (`pp_iter` sets `lazyiv.end = IV_MIN` when `cur == IV_MAX`) → guarding `hi < IV_MAX` keeps `lazyiv.cur = cur_i + 1` free of signed wraparound on deopt.
   * On 64-bit Perl (`!NV_PRESERVES_UV`), `pp_enteriter` only takes its fast integer path for `lo >= 0 && hi >= 0`, otherwise calling `S_outside_integer()` which dies on `[IV_MIN, IV_MIN + 512]` due to `double` rounding → guarding `lo > IV_MIN + 1024 && hi > IV_MIN + 1024` (and excluding `SVf_NOK` on bounds) preserves exact parity.
   * `for my $i (5 .. 3)` runs 0 iterations → confirms `CMP_I64_LE(lo, hi)` → `bb_exit_unchanged`.
3. **`Perl_cx_poploop` refcount contract (`inline.h:3079`):** Restores `*svp = cx->blk_loop.itersave` and executes `SvREFCNT_dec(cursv)` on `*svp`, confirming `PL_curpad[loop_iter_padix] = newSViv(cur_i)` is mandatory during `CXt_LOOP_LAZYIV | CXp_FOR_PAD` rebuild.

### Exact 3 Lines to Confirm Against Local 5.44 `pp_ctl.c` / `pp_hot.c` in M0.2
* [ ] Confirm in `PP(pp_iter)` whether `CXt_LOOP_LAZYIV` checks `if (cx->blk_loop.state_u.lazyiv.cur > cx->blk_loop.state_u.lazyiv.end) RETPUSHNO;` followed by `sv_setiv(*itervar, cx->blk_loop.state_u.lazyiv.cur++);` — if so, setting `lazyiv.cur = cur_i + 1` in `jit_deopt_materialize` is exact (verify with `t/03-deopt-overflow.t` asserting exact iteration count when overflowing mid-loop!).
* [ ] Confirm `PP(pp_enteriter)` under `#ifdef PERL_RC_STACK` uses `rpp_popfree_to` / `POPMARK` identically to `jit_enteriter_pop_2_clean_ivs`.
* [ ] Confirm `cx_pushblock` `saveix` (`PL_savestack_ix`) matches `pp_enteriter` (no extra `ENTER`/`SAVETMPS` frame mismatched with `OP_LEAVELOOP`).

---

## 3. 3-Build Perl 5.44 Dev & CI Matrix Playbook

Build all three target Perl 5.44 (or `blead`) binaries once in `~/perls/` from a local `Perl/perl5` checkout (plus an ASan build for memory-safety testing):

```sh
# 1. Classic threaded (default shipping Perl 5.44)
./Configure -des -Dprefix=$HOME/perls/5.44-thr -Dusethreads -Dusedevel
make -j$(nproc) && make install

# 2. PERL_RC_STACK + DEBUGGING (catches refcount / stack / cx_poploop assertions immediately)
./Configure -des -Dprefix=$HOME/perls/5.44-rc-dbg -Dusethreads -Dusedevel \
  -DDEBUGGING -Accflags='-DPERL_RC_STACK'
make -j$(nproc) && make install

# 3. Non-threaded (!MULTIPLICITY)
./Configure -des -Dprefix=$HOME/perls/5.44-nothr -Uusethreads -Dusedevel
make -j$(nproc) && make install

# 4. ASan build (Linux/macOS; pair with LSAN_OPTIONS=detect_leaks=0 if Perl global allocs noise)
./Configure -des -Dprefix=$HOME/perls/5.44-asan -Dusethreads -Dusedevel -DDEBUGGING \
  -Accflags='-fsanitize=address -fno-omit-frame-pointer -g' \
  -Aldflags='-fsanitize=address' -Alddlflags='-shared -fsanitize=address'
make -j$(nproc) && make install
```

**Local Matrix Runner (`tools/test-matrix.sh`):**
```sh
#!/usr/bin/env bash
set -euo pipefail
PERLS=(
  "$HOME/perls/5.44-thr/bin/perl"
  "$HOME/perls/5.44-rc-dbg/bin/perl"
  "$HOME/perls/5.44-nothr/bin/perl"
  "$HOME/perls/5.44-asan/bin/perl"
)
for p in "${PERLS[@]}"; do
  echo "=== Testing with $p ==="
  make realclean >/dev/null 2>&1 || true
  "$p" Makefile.PL
  make -j"$(nproc)"
  PERL_JIT_THRESHOLD=1 make test
done
```

---

## 4. Empirical Opcode Profile of Candidate Macro-Benchmarks (Critical M2 Findings)

Running `perl -MO=Concise,-exec` against four realistic Perl workloads surfaced **three concrete findings** that directly sharpen M2/M3 priorities:

| Benchmark Pattern | Key Post-Peephole Ops Observed | Implication for M2 & M3 |
| :--- | :--- | :--- |
| **1. Blessed-Hash Method (`Point::norm2`)**<br>`my ($self) = @_; $self->{x}*$self->{x} + $self->{y}*$self->{y}` | `padrange[$self]` → `aassign` → 4× **`multideref($self->{"x"/"y"}) sK`** → `multiply`/`add` → `leavesub` | Pure rvalue constant-key `HV` reads (`sK`). Also shows **redundant `multideref($self->{"x"})`** inside the same expression—M2 Dominator GVN can cache the loaded `SV*` (and unboxed `NV`/`IV`) across both `$self->{x}` reads when no escaping call intervenes! |
| **2. Recursive Tree Walk (`sum_tree`)**<br>`$node->{val} + sum_tree($node->{left}) + sum_tree($node->{right})` | **`multideref($node->{"left"}) sKM/LVDEFER`** → `gv[*sum_tree] s/EARLYCV` → `entersub sKS/TARG` | **CRITICAL M2 CATCH:** Passing `$node->{left}` as a subroutine argument sets **`OPf_MOD` (`M`) + `OPpLVAL_DEFER` (`0x40` in `opcode.h:2352`)** because Perl passes `@_` args in deferred-lvalue context! On a **key hit** with a defined value (99% case), `pp_multideref` simply returns the existing `HeVAL(he)` with zero autovivification—but on a miss **or when `HeVAL(he) == &PL_sv_undef`** (`pp_hot.c:356`), it constructs an `SVt_PVLV` proxy. **M2 Rule:** Allow `OPf_MOD` on `OP_MULTIDEREF` when `OPpLVAL_DEFER` is set (and `EXISTS`/`DELETE`/`LVAL_INTRO` are 0); fast-path only when `val != NULL && val != &PL_sv_undef`, and always bail out to `pp_multideref` otherwise! |
| **3. Direct Hash-OO Loop (`@objs`)**<br>`for my $o (@objs) { $sum += $o->{x}*$o->{y} if $o->{active} }` | `pushmark sM` → `padav[@objs]` → **`enteriter vKS/LVINTRO`** → `iter` → `multideref($o->{"active"/"x"/"y"}) sK` → `add vKS/2` | Real OO loops use **Pattern B (`for my $o (@objs)`)** far more than Pattern A (`0 .. $n`). Moving Pattern B array-element `SV*` iteration (`AvARRAY(av)[ix]` with `AvFILLp` bounds guard, no unboxing of `$o` itself) right alongside M2 `OP_MULTIDEREF` unlocks real OO loop speedups immediately. |
| **4. Dynamic-Key Hash Scan (`count_keys`)**<br>`for my $r (@$rows) { $n++ if defined $r->{$key} && $r->{$key} > 10 }` | `padsv($rows) sM/DREFAV` → `rv2av` → `enteriter` → 2× **`multideref($r->{$key}) sK`** (`MDEREF_INDEX_padsv`) → `defined` → `gt` → `preinc` | Uses **`MDEREF_INDEX_padsv`** (`$key` is a loop-invariant lexical string!). Computing/guarding `SvSHARED_HASH($key)` (or `PERL_HASH`) once in the loop preheader and caching the first `$r->{$key}` lookup across the `defined` + `> 10` check turns a 2-lookup hash scan into 1 fast probe. |
