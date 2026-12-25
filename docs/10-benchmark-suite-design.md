# Research Artifact 10: Statistical Benchmark Suite & Anti-Regression Harness Design

> **Artifact ID:** `10-benchmark-suite-design.md`  
> **Builds On:** `03-strategy-and-backend-selection.md`, `08-m0-implementation-playbook.md`, `09-hermetic-test-environment.md`  
> **Status:** Clean raw Markdown (v7), all embedded Perl scripts syntax-verified with `perl -c` (`v5.36+`).  
> **Purpose:** Statistically rigorous, reproducible benchmark suite and milestone gating specification covering synthetic loop harnesses (M0–M1), data-structure/OO micro-kernels (M2–M3), real-world vendored CPAN macro-benchmarks (M2–M4), and cold-startup/deopt anti-regression guardrails.

---

## 1. Measurement Methodology & Statistical Principles

Standard `Benchmark.pm` (`cmpthese`) is **not sufficient** for evaluating a JIT compiler: it reports unguarded means without uncertainty intervals, blends JIT compilation time into steady-state execution, and silently absorbs OS scheduling jitter and laptop thermal drift. This suite enforces six empirical rules:

1. **Separate Cold/Compile Latency From Steady-State Throughput:**
   * **Cold / Startup (`kind => "startup"` / `kind => "oneshot"`):** `startup` measures fresh-process startup (`perl -MPerl::JIT -e 1` vs `perl -e 1`) directly from `run-benchmarks.pl` without loading the benchmark harness inside the timed child; `oneshot` times the **first** `$run->($setup)` invocation directly (zero pre-timing warmup) for cold-script overhead (`PERL_JIT_THRESHOLD=50`, 0 regions compiled) and single-region JIT compilation latency (budget: **< 2 ms** per loop/sub).
   * **Steady-State (`kind => "steady"`):** Uses **`Dumbbench` v6+** (`estimator => 'median'`, `target_rel_precision => 0.01`, `initial_runs => 20`, leaving `Dumbbench` v6's modern bootstrap CI and autocorrelation/multimodality diagnostics enabled) to perform warmup, reject outliers, and stop only when relative uncertainty converges. *(Falls back cleanly to a `Time::HiRes` median/MAD loop in M0.0 before `Dumbbench` is vendored.)*
2. **Fresh Process Per Configuration, CPU Pinning & Interleaved A/B Blocks:**
   * Never benchmark stock Perl and `Perl::JIT` inside the same interpreter process (allocator fragmentation, SV arena warming, and `PL_sub_generation` mutations bias whichever runs second).
   * Pin workers to a single P-core on Linux (`taskset -c 0` by default when `taskset` is present, configurable via `--pin-cpu`) to eliminate hybrid P/E-core scheduling jitter.
   * Run interleaved A/B blocks (`stock, jit` on odd blocks; `jit, stock` on even blocks) across `N >= 3` blocks to cancel thermal throttling and background load drift.
3. **Mandatory Output Correctness Digest Before Recording Results:**
   * Every benchmark returns a deterministic result value (numeric sum, record count, or SHA-256 of rendered output). `bench/bench-worker.pl` hashes the result (`SHA-256`), and `bench/run-benchmarks.pl` **aborts immediately on any digest mismatch between `stock` and `jit`**. You can never accidentally record a speedup from a miscompilation.
4. **Hermetic Environment & Offline Fixtures:**
   * Reuses Artifact 09's `%ENV` allowlist scrubbing, pinned Perl binaries, vendored `vendor/cpan/` offline mirror, and deterministic checked-in input fixtures (`bench/fixtures/`).
5. **Memory, Arena & Deopt Telemetry Alongside Speed:**
   * Every run captures peak RSS (`VmHWM` / `max_rss_kb`) and `Perl::JIT::stats()` (compiled regions, executable arena bytes used, entry bailouts, mid-loop deopts, permanently disabled polymorphic regions).
6. **Uncertainty-Aware Regression Gating (`bench/compare-results.pl`):**
   * Reports per-benchmark speedup ratios with log-scale 95% confidence bounds (`exp(log(r) +/- 1.96 * se_log)`, guaranteed positive) and per-tier **geometric means** (never arithmetic mean of ratios). Flags a regression only when a slowdown exceeds the threshold (default **3%**) *and* lies outside the log-ratio `1.96 * rel_err` uncertainty band.

---

## 2. Five-Tier Benchmark Taxonomy (Mapped to Milestones M0–M4)

To prevent the "numeric-loop microbenchmark mirage" (Artifact 03), benchmarks are partitioned into five tiers—each with a distinct engineering role:

### Tier A — Synthetic Plumbing & Numeric Loop Kernels *(M0–M1 Correctness/Plumbing Gate)*
| Benchmark ID | Script (`bench/kernels/`) | Workload | Primary JIT Paths Tested |
| :--- | :--- | :--- | :--- |
| `a_pattern_a_sum_100k` | `a_pattern_a_sum.pl` | `for my $i (0 .. 100_000) { $sum += $i }` (also parameterized at `1_000` and `10_000_000`) | `OP_ENTERITER` peek/pop, `OP_ADD \| OPf_STACKED`, `IR_ADD_OV`, top-of-loop `PL_sig_pending` |
| `a_pattern_c_multi_var` | `a_pattern_c_for.pl` | C-style `for (my $i=0; $i<$n; $i++)` updating 4 accumulators (`OPpTARGET_MY` + `OPf_STACKED`) | Register allocation across 5+ live lexicals, single-stmt `ex-nextstate`, `OP_PREINC` |
| `a_fp_horner_mandelbrot` | `a_fp_mandelbrot.pl` | `NV` (`double`) Mandelbrot / Horner polynomial evaluation | Uniform `SvANY` `NV` reads/writes, `ADD_F64`/`MUL_F64`, `NaN`-safe `CMP_F64` |
| `a_use_integer_fnv1a` | `a_integer_hash.pl` | `use integer` wrapping integer mixing loop (`OP_I_ADD`, `OP_I_MULTIPLY`) | `ADD_I64_WRAP`/`MUL_I64_WRAP` (no overflow bailouts) |
| `a_deopt_late_overflow` | `a_late_overflow.pl` | Pattern A loop overflowing `IV_MAX` at iteration 99,900 of 100,000 | Mid-loop `jit_deopt_materialize` + `CXt_LOOP_LAZYIV` rebuild cost & exact parity |

### Tier B — Data Structure & OO Accessor Micro-Kernels *(M2 Gate)*
| Benchmark ID | Script (`bench/kernels/`) | Workload | Primary JIT Paths Tested |
| :--- | :--- | :--- | :--- |
| `b_hash_oo_norm2` | `b_hash_oo_norm2.pl` | Pattern B `for my $o (@objs)` computing `$o->{x}*$o->{x} + $o->{y}*$o->{y}` if `$o->{active}` | **M2 P1:** `OP_MULTIDEREF` constant-key `HV` (shared `HEK`), Dominator GVN, Pattern B `AvARRAY` loop |
| `b_array_2d_matmul` | `b_array_matmul.pl` | Dense `$a->[$i][$k] * $b->[$k][$j]` matrix multiply (64×64) | **M2 P2:** Chained `OP_MULTIDEREF` `AV` indexing, single-branch `(UV)idx <= (UV)AvFILLp`, unboxed inner loop |
| `b_dynamic_key_scan` | `b_dyn_key_scan.pl` | `for my $r (@$rows) { $n++ if defined $r->{$key} && $r->{$key} > 10 }` | Loop-invariant `MDEREF_INDEX_padsv` hash probe + GVN across `defined` and `>` |
| `b_class_pvobj_fields` | `b_class_fields.pl` | Perl 5.44 `feature 'class'` method looping over `SVt_PVOBJ` `field $x, $y` | **M2 P3:** `OP_METHSTART` `PAD_IS_OBJECT_FIELD` register promotion & flush barriers |

### Tier C — Call & Method Dispatch Kernels *(M3 Gate)*
| Benchmark ID | Script (`bench/kernels/`) | Workload | Primary JIT Paths Tested |
| :--- | :--- | :--- | :--- |
| `c_leaf_signatures` | `c_leaf_sigs.pl` | Hot loop invoking small monomorphic `feature 'signatures'` leaf subs (`OP_MULTIPARAM`) | M3 pure-leaf inlining, `PL_sub_generation` guard, zero `CXt_SUB` overhead |
| `c_getter_dispatch` | `c_getters.pl` | Tight loop calling blessed-hash (`Moo`-style) and `feature 'class'` 1-line getters | `OP_METHOD_NAMED` + `SvSTASH`/`mro_meta->pkg_gen` guard → direct `HV`/`ObjectFIELDS` load |
| `c_recursive_tree_sum` | `c_tree_walk.pl` | Recursive binary tree traversal (`sum_tree($node->{left}) + sum_tree($node->{right})`) | `OP_MULTIDEREF` with `OPf_MOD \| OPpLVAL_DEFER` on `@_` args |

### Tier D — Real-World Vendored CPAN Macro-Benchmarks *(M2–M4 North Star)*
All inputs are deterministic, checked-in files under `bench/fixtures/` and all modules come strictly from `vendor/cpan/` (Artifact 09):

| Benchmark ID | Script (`bench/macro/`) | Fixture & Workload | Output Parity Digest |
| :--- | :--- | :--- | :--- |
| `d_json_pp_decode` | `d_json_pp.pl` | `JSON::PP::decode_json` on fixed 250 KB nested API payload (`fixtures/api_payload.json`) | Canonical key/element count + numeric sum |
| `d_moo_pipeline` | `d_moo_oo.pl` | Instantiate & aggregate 50,000 `Moo` objects with defaults, `Sub::Quote` accessors, and predicates | Aggregate checksum over transformed records |
| `d_tt_render` | `d_template_tt.pl` | `Template::Toolkit` (pure-Perl stash) rendering a 2,000-row report (`fixtures/report.tt`) | `sha256_hex` of rendered HTML |
| `d_yaml_pp_parse` | `d_yaml_pp.pl` | `YAML::PP::Load` on fixed 100 KB OpenAPI/config document (`fixtures/config.yaml`) | Recursive node/scalar digest |

### Tier E — Startup, Cold-Code & Anti-Regression Guardrails *(Mandatory on Every Milestone)*
| Benchmark ID | Script (`bench/guardrails/`) | Workload | Hard Pass Ceiling |
| :--- | :--- | :--- | :--- |
| `e_cold_startup` | `e_startup.pl` (`startup`) | `perl -MPerl::JIT -e 1` vs `perl -e 1` (`BOOT:` ABI self-test + hooks) | **< +5 ms** absolute delta |
| `e_cold_oneshot_loops` | `e_cold_loops.pl` (`oneshot`) | 200 distinct loops executed **once** each (`PERL_JIT_THRESHOLD=50` → 0 compiles) | **≤ 1.02×** of stock Perl |
| `e_eval_churn` | `e_eval_churn.pl` | 2,000 `eval STRING` loops exercising `PL_opfreehook` & 32 MB arena cap | **≤ 1.05×** of stock Perl, bounded RSS |
| `e_polymorphic_breaker` | `e_poly_breaker.pl` | Hot loop fed alternating int/string/tied scalars 10,000× | **≤ 1.05×** of stock Perl (`deopt_count` permanently restores `orig_ppaddr`) |

---

## 3. Milestone Gating Criteria (Go / No-Go Thresholds)

| Milestone | Target Tier Speedup Gates | Mandatory Anti-Regression & Resource Ceilings |
| :--- | :--- | :--- |
| **M0.5** | `a_pattern_a_sum_100k` **≥ 5.0×** (95% CI lower bound > 4.5×); single-loop compile latency **< 2.0 ms**; Tier D baseline JSON captured | 100% output digest parity; `e_cold_startup` < +5 ms |
| **M1** | Tier A geomean **≥ 3.5×** (excluding `a_deopt_late_overflow`, which must be ≥ 2.5×) | `e_cold_oneshot_loops` ≤ 1.02×; `e_polymorphic_breaker` ≤ 1.05×; peak RSS delta < 16 MB |
| **M2** | Tier B geomean **≥ 1.8×** (`b_hash_oo_norm2` ≥ 2.0×); measurable win on `d_moo_pipeline` / `d_json_pp_decode` | Zero statistically significant regression (> 3%) on any Tier D or Tier E benchmark |
| **M3** | Tier C geomean **≥ 2.0×**; **Tier D real-world CPAN geomean ≥ 1.25×** | Compile latency < 5 ms/sub; executable code arena < 32 MB |
| **M4** | Opt-in typed variants of Tier A/B show statistically significant additional win over untyped JIT | Zero tax (≤ 1.01×) on untyped callers |

---

## 4. Directory Layout & Benchmark Contract

```text
perl5-jit-xs/
└── bench/
    ├── suite-manifest.json          # Canonical registry of Tiers A–E (id, tier, milestone, kind, script)
    ├── run-benchmarks.pl            # Interleaved A/B multi-process orchestrator (JSON output)
    ├── bench-worker.pl              # Isolated child worker (Dumbbench + SHA-256 parity + RSS + stats)
    ├── compare-results.pl           # Statistical A/B comparator & CI regression gate (Markdown table)
    ├── fixtures/
    │   ├── api_payload.json         # Deterministic 250 KB JSON fixture
    │   ├── report.tt                # Deterministic Template::Toolkit template
    │   └── config.yaml              # Deterministic 100 KB YAML fixture
    ├── kernels/                     # Tier A, B, C benchmark modules (return { name, setup, run })
    ├── macro/                       # Tier D real-world CPAN macro scripts
    ├── guardrails/                  # Tier E startup, cold-loop, eval-churn & breaker scripts
    └── results/                     # Git-ignored local JSON snapshots (CI uploads as build artifacts)
```

### Standard Benchmark Script Contract
Every script in `bench/kernels/`, `bench/macro/`, and `bench/guardrails/` returns a plain hashref:
```perl
use v5.36;
use strict;
use warnings;

{
    name  => 'a_pattern_a_sum_100k',
    setup => sub { return 100_000; },
    run   => sub ($n) {
        my $sum = 0;
        for my $i (0 .. $n) {
            $sum += $i;
        }
        return $sum;   # Hashed by bench-worker.pl to enforce 100% stock-vs-JIT parity
    },
};
```

### Example `bench/suite-manifest.json`
```json
[
  { "id": "a_pattern_a_sum_100k",  "tier": "A", "milestone": "M0", "kind": "steady",  "script": "bench/kernels/a_pattern_a_sum.pl" },
  { "id": "b_hash_oo_norm2",       "tier": "B", "milestone": "M2", "kind": "steady",  "script": "bench/kernels/b_hash_oo_norm2.pl" },
  { "id": "c_leaf_signatures",     "tier": "C", "milestone": "M3", "kind": "steady",  "script": "bench/kernels/c_leaf_sigs.pl" },
  { "id": "d_json_pp_decode",      "tier": "D", "milestone": "M2", "kind": "steady",  "script": "bench/macro/d_json_pp.pl" },
  { "id": "e_cold_oneshot_loops",  "tier": "E", "milestone": "M1", "kind": "oneshot", "script": "bench/guardrails/e_cold_loops.pl" }
]
```

---

## 5. Pure-Perl Interleaved A/B Runner (`bench/run-benchmarks.pl`)

*Verified syntax-clean with `perl -c` (`v5.36+`, core-only orchestrator):*

```perl
#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Config ();
use Digest::SHA qw(sha256_hex);
use File::Basename qw(dirname);
use File::Path qw(make_path);
use File::Spec;
use File::Temp qw(tempdir);
use Getopt::Long qw(GetOptions);
use JSON::PP ();
use POSIX qw(strftime);
use Time::HiRes qw(gettimeofday tv_interval);

my $perl_bin     = $^X;
my $local_lib    = '';
my $tier_filter  = 'all';
my $threshold    = 50;
my $ab_blocks    = 3;
my $rel_prec     = 0.01;
my $initial_runs = 20;
my $json_out     = '';
my $modes_str    = 'stock,jit';
my $pin_cpu      = ($^O eq 'linux' && grep { -x "$_/taskset" } split(/:/, $ENV{PATH} // '')) ? 0 : -1;

GetOptions(
    'perl=s'         => \$perl_bin,
    'local-lib=s'    => \$local_lib,
    'tier=s'         => \$tier_filter,
    'threshold=i'    => \$threshold,
    'ab-blocks=i'    => \$ab_blocks,
    'rel-prec=f'     => \$rel_prec,
    'initial-runs=i' => \$initial_runs,
    'modes=s'        => \$modes_str,
    'pin-cpu=i'      => \$pin_cpu,
    'json-out=s'     => \$json_out,
) or die "Usage: $0 [--perl BIN] [--local-lib DIR] [--tier A|B|C|D|E|all] [--threshold N] [--ab-blocks N] [--pin-cpu N] [--json-out FILE]\n";

die "Perl binary not executable: $perl_bin\n" unless -x $perl_bin;

my @modes = split /,/, $modes_str;
my $repo_root = File::Spec->rel2abs('.');
my $manifest_path = File::Spec->catfile($repo_root, 'bench', 'suite-manifest.json');
die "Missing benchmark manifest: $manifest_path\n" unless -f $manifest_path;

open my $mfh, '<', $manifest_path or die "Cannot read $manifest_path: $!";
local $/;
my $suite = JSON::PP->new->decode(<$mfh>);
close $mfh;

my @selected = grep {
    $tier_filter eq 'all' || lc($_->{tier}) eq lc($tier_filter)
} @$suite;
die "No benchmarks matched --tier $tier_filter\n" unless @selected;

my $tmp_home = tempdir('perljit-bench-XXXXXX', TMPDIR => 1, CLEANUP => 1);
my $meta     = collect_metadata($perl_bin, $repo_root);
my %by_id;

# Interleaved A/B blocks neutralize laptop thermal drift & background load
for my $block (1 .. $ab_blocks) {
    for my $bench (@selected) {
        my @order = ($block % 2 == 1) ? @modes : reverse(@modes);
        for my $mode (@order) {
            my $sample = ($bench->{kind} // '') eq 'startup'
                ? run_startup_child(
                    perl_bin  => $perl_bin,
                    repo_root => $repo_root,
                    tmp_home  => $tmp_home,
                    mode      => $mode,
                    threshold => $threshold,
                    pin_cpu   => $pin_cpu,
                )
                : run_single_child(
                    perl_bin     => $perl_bin,
                    repo_root    => $repo_root,
                    local_lib    => $local_lib,
                    tmp_home     => $tmp_home,
                    bench        => $bench,
                    mode         => $mode,
                    threshold    => $threshold,
                    rel_prec     => $rel_prec,
                    initial_runs => $initial_runs,
                    pin_cpu      => $pin_cpu,
                );
            push @{ $by_id{$bench->{id}}{$mode} }, $sample;
        }
    }
}

my @report_items;
for my $bench (@selected) {
    my $id = $bench->{id};
    my %agg;
    my $expected_digest;

    for my $mode (@modes) {
        my $runs = $by_id{$id}{$mode} // [];
        die "No samples collected for $id ($mode)\n" unless @$runs;

        # Enforce strict output correctness parity across every run and mode
        for my $r (@$runs) {
            if (!defined $expected_digest) {
                $expected_digest = $r->{output_digest};
            } elsif ($r->{output_digest} ne $expected_digest) {
                die "CORRECTNESS MISMATCH in $id ($mode): expected digest $expected_digest, got $r->{output_digest}\n";
            }
        }
        $agg{$mode} = aggregate_blocks($runs);
    }

    my $speedup;
    if ($agg{stock} && $agg{jit} && $agg{jit}{median_s} > 0 && $agg{stock}{median_s} > 0) {
        my $s_val  = $agg{stock}{median_s} / $agg{jit}{median_s};
        my $rel_a  = ($agg{stock}{err_s} // 0) / $agg{stock}{median_s};
        my $rel_b  = ($agg{jit}{err_s}   // 0) / $agg{jit}{median_s};
        my $se_log = sqrt($rel_a * $rel_a + $rel_b * $rel_b);
        $speedup = {
            ratio   => $s_val,
            rel_err => $se_log,
            ci_low  => $s_val * exp(-1.96 * $se_log),
            ci_high => $s_val * exp(+1.96 * $se_log),
        };
    }

    push @report_items, {
        id            => $id,
        tier          => $bench->{tier},
        milestone     => $bench->{milestone},
        output_digest => $expected_digest,
        modes         => \%agg,
        speedup       => $speedup,
    };
}

my $payload = {
    schema_version => 1,
    metadata       => $meta,
    config         => {
        tier         => $tier_filter,
        threshold    => $threshold,
        ab_blocks    => $ab_blocks,
        rel_prec     => $rel_prec,
        initial_runs => $initial_runs,
    },
    benchmarks     => \@report_items,
};

my $json = JSON::PP->new->canonical->pretty->encode($payload);
if ($json_out) {
    make_path(dirname($json_out));
    open my $ofh, '>', $json_out or die "Cannot write $json_out: $!";
    print {$ofh} $json;
    close $ofh;
} else {
    print $json;
}

sub run_single_child {
    my (%args) = @_;
    my $perl  = $args{perl_bin};
    my $bench = $args{bench};
    my $mode  = $args{mode};

    my @path_dirs = (dirname($perl), '/usr/bin', '/bin');
    for my $extra ('/usr/local/bin', '/opt/homebrew/bin') {
        push @path_dirs, $extra if -d $extra;
    }

    my %env = (
        PATH                 => join(':', @path_dirs),
        HOME                 => $args{tmp_home},
        TMPDIR               => $args{tmp_home},
        LC_ALL               => 'C',
        NO_COLOR             => '1',
        PERL_JIT_MAX_CODE_MB => '32',
        PERL_JIT_DISABLE     => ($mode eq 'stock' ? '1' : '0'),
        PERL_JIT_THRESHOLD   => ($mode eq 'jit_eager' ? '1' : "$args{threshold}"),
    );

    my $blib_l = File::Spec->catdir($args{repo_root}, 'blib', 'lib');
    my $blib_a = File::Spec->catdir($args{repo_root}, 'blib', 'arch');
    my @cmd    = ($perl, "-I$blib_l", "-I$blib_a");
    if ($args{local_lib}) {
        my $ll = File::Spec->catdir($args{local_lib}, 'lib', 'perl5');
        push @cmd, "-I$ll" if -d $ll;
    }
    push @cmd, '-MPerl::JIT' if $mode ne 'stock';
    push @cmd, File::Spec->catfile($args{repo_root}, 'bench', 'bench-worker.pl'),
               '--script',       File::Spec->catfile($args{repo_root}, $bench->{script}),
               '--mode',         $mode,
               '--kind',         ($bench->{kind} // 'steady'),
               '--rel-prec',     $args{rel_prec},
               '--initial-runs', $args{initial_runs};
    unshift @cmd, ('taskset', '-c', "$args{pin_cpu}") if defined($args{pin_cpu}) && $args{pin_cpu} >= 0;

    my $out_file = File::Spec->catfile($args{tmp_home}, "worker-$$-$mode.json");
    my $err_file = File::Spec->catfile($args{tmp_home}, "worker-$$-$mode.err");

    my $pid = fork();
    die "fork failed: $!" unless defined $pid;
    if ($pid == 0) {
        chdir $args{repo_root} or die "chdir failed: $!";
        open STDOUT, '>', $out_file or die "open $out_file: $!";
        open STDERR, '>', $err_file or die "open $err_file: $!";
        %ENV = %env;
        exec { $cmd[0] } @cmd or die "exec failed: $!";
    }
    waitpid($pid, 0);
    my $status = $?;
    if ($status != 0) {
        open my $efh, '<', $err_file;
        my $err = $efh ? do { local $/; <$efh> } : '';
        die "Benchmark worker failed for $bench->{id} ($mode), rc=" . ($status >> 8) . "\n$err\n";
    }

    open my $rfh, '<', $out_file or die "Cannot read $out_file: $!";
    local $/;
    my $decoded = JSON::PP->new->decode(<$rfh>);
    close $rfh;
    unlink $out_file, $err_file;
    return $decoded;
}

sub run_startup_child {
    my (%args) = @_;
    my $perl   = $args{perl_bin};
    my $mode   = $args{mode};
    my $blib_l = File::Spec->catdir($args{repo_root}, 'blib', 'lib');
    my $blib_a = File::Spec->catdir($args{repo_root}, 'blib', 'arch');
    my @cmd    = ($perl, "-I$blib_l", "-I$blib_a");
    push @cmd, '-MPerl::JIT' if $mode ne 'stock';
    push @cmd, '-e', '1';
    unshift @cmd, ('taskset', '-c', "$args{pin_cpu}") if defined($args{pin_cpu}) && $args{pin_cpu} >= 0;

    my @samples;
    for (1 .. 10) {
        my $t0  = [gettimeofday()];
        my $pid = fork();
        die "fork failed: $!" unless defined $pid;
        if ($pid == 0) {
            open STDOUT, '>', '/dev/null';
            open STDERR, '>', '/dev/null';
            exec { $cmd[0] } @cmd or die "exec failed: $!";
        }
        waitpid($pid, 0);
        die "Startup child failed ($mode)\n" if $? != 0;
        push @samples, tv_interval($t0);
    }
    @samples = sort { $a <=> $b } @samples;
    my $mid = int(@samples / 2);
    my $med = (@samples % 2) ? $samples[$mid] : ($samples[$mid - 1] + $samples[$mid]) / 2.0;
    my @dev = sort { $a <=> $b } map { abs($_ - $med) } @samples;
    my $mad = (@dev % 2) ? $dev[$mid] : ($dev[$mid - 1] + $dev[$mid]) / 2.0;
    return {
        mode          => $mode,
        output_digest => 'startup-ok',
        median_s      => $med,
        err_s         => 1.4826 * $mad / sqrt(scalar(@samples)),
        samples       => scalar(@samples),
        max_rss_kb    => 0,
        jit_stats     => undef,
    };
}

sub aggregate_blocks {
    my ($runs) = @_;
    my @meds = sort { $a <=> $b } map { $_->{median_s} } @$runs;
    my $n    = scalar(@meds);
    my $mid  = int($n / 2);
    my $med  = ($n % 2) ? $meds[$mid] : ($meds[$mid - 1] + $meds[$mid]) / 2.0;

    my @devs    = sort { $a <=> $b } map { abs($_ - $med) } @meds;
    my $mad     = ($n % 2) ? $devs[$mid] : ($devs[$mid - 1] + $devs[$mid]) / 2.0;
    my $between = ($n > 1) ? (1.4826 * $mad / sqrt($n)) : 0.0;
    my $within2 = 0.0;
    for my $r (@$runs) {
        my $e = $r->{err_s} // 0.0;
        $within2 += $e * $e;
    }
    my $within  = sqrt($within2) / $n;
    my $err_s   = sqrt($between * $between + $within * $within);

    my $max_rss = 0;
    for my $r (@$runs) {
        $max_rss = $r->{max_rss_kb} if ($r->{max_rss_kb} // 0) > $max_rss;
    }
    return {
        median_s   => $med,
        err_s      => $err_s,
        blocks     => $n,
        max_rss_kb => $max_rss,
        jit_stats  => $runs->[-1]{jit_stats},
    };
}

sub collect_metadata {
    my ($perl, $root) = @_;
    my $git_sha = 'unknown';
    if (open my $gfh, '-|', 'git', '-C', $root, 'rev-parse', '--short', 'HEAD') {
        my $line = <$gfh>;
        close $gfh;
        if (defined $line && $? == 0) {
            chomp $line;
            $git_sha = $line;
        }
    }
    open my $pfh, '-|', $perl, '-MConfig', '-e',
        'print join("|", $], $Config{archname}, ($Config{usethreads}//"undef"), (eval { Internals::stack_refcounted() } // 0))'
        or die "Failed to query $perl metadata: $!";
    my $perl_info = <$pfh> // '';
    close $pfh;
    chomp $perl_info;
    my ($ver, $arch, $thr, $rc) = split /\|/, $perl_info;
    return {
        timestamp_utc => strftime('%Y-%m-%dT%H:%M:%SZ', gmtime()),
        git_sha       => $git_sha,
        perl_bin      => $perl,
        perl_version  => $ver,
        archname      => $arch,
        usethreads    => $thr,
        rc_stack      => $rc ? JSON::PP::true : JSON::PP::false,
    };
}
```

---

## 6. Isolated Child Worker (`bench/bench-worker.pl`)

*Verified syntax-clean with `perl -c` (`v5.36+`; uses vendored `Dumbbench` when available, with automatic `Time::HiRes` median/MAD fallback for M0.0):*

```perl
#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Digest::SHA qw(sha256_hex);
use Getopt::Long qw(GetOptions);
use JSON::PP ();
use Time::HiRes qw(gettimeofday tv_interval);

my ($script, $mode, $kind, $rel_prec, $initial_runs);
GetOptions(
    'script=s'       => \$script,
    'mode=s'         => \$mode,
    'kind=s'         => \$kind,
    'rel-prec=f'     => \$rel_prec,
    'initial-runs=i' => \$initial_runs,
) or die "Invalid worker arguments\n";

my $spec = do $script;
die "Failed to load benchmark $script: " . ($@ || $!) unless ref($spec) eq 'HASH';

my $setup = $spec->{setup} ? $spec->{setup}->() : undef;
my $run   = $spec->{run}   or die "$script missing run coderef\n";

my ($median_s, $err_s, $samples_n, $digest);
if ($kind eq 'oneshot') {
    my $t0  = [gettimeofday()];
    my $out = $run->($setup);
    $median_s  = tv_interval($t0);
    $err_s     = 0.0;
    $samples_n = 1;
    $digest    = sha256_hex(defined($out) ? "$out" : '<undef>');
} else {
    # 1. Correctness digest before timing (also primes lazy-compiled JIT regions for steady mode)
    my $first_out = $run->($setup);
    $digest       = sha256_hex(defined($first_out) ? "$first_out" : '<undef>');

    if (eval { require Dumbbench; 1 }) {
        my $bench = Dumbbench->new(
            target_rel_precision => $rel_prec,
            initial_runs         => $initial_runs,
            estimator            => 'median',
        );
        $bench->add_instances(
            Dumbbench::Instance::PerlSub->new(
                name => $spec->{name} // $script,
                code => sub { $run->($setup) },
            )
        );
        $bench->run();
        my ($inst) = $bench->instances();
        my $res    = $inst->result();
        $median_s  = $res->can('median') ? $res->median() : $res->raw_number();
        my $ci     = $res->can('ci') ? $res->ci() : undef;
        $err_s     = ($ci && defined $ci->{ci_high} && defined $ci->{ci_low})
                   ? (($ci->{ci_high} - $ci->{ci_low}) / (2.0 * 1.96))
                   : ($res->raw_error()->[0] // 0.0);
        $samples_n = $res->can('sample_count') ? $res->sample_count() : scalar(@{ $inst->timings() });
    } else {
        # Zero-dependency fallback for M0.0 before Dumbbench is vendored
        $run->($setup) for 1 .. 5; # warmup
        my @t;
        for (1 .. $initial_runs) {
            my $t0 = [gettimeofday()];
            $run->($setup);
            push @t, tv_interval($t0);
        }
        @t = sort { $a <=> $b } @t;
        my $mid = int(@t / 2);
        $median_s  = (@t % 2) ? $t[$mid] : ($t[$mid - 1] + $t[$mid]) / 2.0;
        my @d      = sort { $a <=> $b } map { abs($_ - $median_s) } @t;
        my $mad    = (@d % 2) ? $d[$mid] : ($d[$mid - 1] + $d[$mid]) / 2.0;
        $err_s     = 1.4826 * $mad / sqrt(scalar(@t));
        $samples_n = scalar(@t);
    }
}

my $jit_stats = (eval { Perl::JIT->can('stats') }) ? Perl::JIT::stats() : undef;

print JSON::PP->new->canonical->encode({
    mode          => $mode,
    output_digest => $digest,
    median_s      => $median_s,
    err_s         => $err_s,
    samples       => $samples_n,
    max_rss_kb    => read_max_rss_kb(),
    jit_stats     => $jit_stats,
});

sub read_max_rss_kb {
    if (-r '/proc/self/status' && open my $fh, '<', '/proc/self/status') {
        while (<$fh>) {
            return int($1) if /^VmHWM:\s+(\d+)\s+kB/;
        }
    }
    return 0;
}
```

---

## 7. Statistical Regression Comparator (`bench/compare-results.pl`)

*Verified syntax-clean with `perl -c` (`v5.36+`, outputs Markdown tables + per-tier geometric means and exits non-zero on statistically significant regressions):*

```perl
#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Getopt::Long qw(GetOptions);
use JSON::PP ();

my $max_regress = 0.03; # 3% regression threshold outside uncertainty
GetOptions('max-regress=f' => \$max_regress)
    or die "Usage: $0 [--max-regress 0.03] BASELINE.json CANDIDATE.json\n";

my ($base_file, $cand_file) = @ARGV;
die "Usage: $0 BASELINE.json CANDIDATE.json\n" unless $base_file && $cand_file;

my $base = load_json($base_file);
my $cand = load_json($cand_file);

my %base_map = map { $_->{id} => $_ } @{ $base->{benchmarks} };
my %tier_ratios;
my $regressions = 0;

say "| Benchmark | Tier | Baseline JIT (ms) | Candidate JIT (ms) | Delta (Cand vs Base) | Status |";
say "| :--- | :---: | ---: | ---: | ---: | :---: |";

for my $c (@{ $cand->{benchmarks} }) {
    my $id = $c->{id};
    my $b  = $base_map{$id} or next;

    my $b_t = $b->{modes}{jit}{median_s} // $b->{modes}{stock}{median_s};
    my $c_t = $c->{modes}{jit}{median_s} // $c->{modes}{stock}{median_s};
    next unless $b_t && $c_t;

    my $speedup = $b_t / $c_t;
    my $rel_a   = ($b->{modes}{jit}{err_s} // 0) / $b_t;
    my $rel_b   = ($c->{modes}{jit}{err_s} // 0) / $c_t;
    my $se_log  = sqrt($rel_a * $rel_a + $rel_b * $rel_b);
    push @{ $tier_ratios{ $c->{tier} } }, $speedup;

    my $status = 'OK';
    if ($speedup < (1.0 - $max_regress) && log($speedup) < -(1.96 * $se_log)) {
        $status = 'REGRESSION';
        $regressions++;
    } elsif ($speedup > (1.0 + $max_regress) && log($speedup) > (1.96 * $se_log)) {
        $status = 'FASTER';
    }

    say sprintf("| `%s` | %s | %.3f | %.3f | %.3fx | %s |",
        $id, $c->{tier}, $b_t * 1000, $c_t * 1000, $speedup, $status);
}

say "";
for my $tier (sort keys %tier_ratios) {
    my @vals = @{ $tier_ratios{$tier} };
    my $log_sum = 0;
    $log_sum += log($_) for @vals;
    my $geomean = exp($log_sum / scalar(@vals));
    say sprintf("- **Tier %s Geomean:** %.3fx (%d benchmarks)", $tier, $geomean, scalar(@vals));
}

exit($regressions ? 1 : 0);

sub load_json {
    my ($path) = @_;
    open my $fh, '<', $path or die "Cannot read $path: $!";
    local $/;
    my $data = JSON::PP->new->decode(<$fh>);
    close $fh;
    return $data;
}
```

---

## 8. Typical Usage in Local Dev & CI

```sh
# 1. Run M0.5 gate on threaded Perl 5.44 (interleaved 3x A/B blocks)
~/perls/5.44-thr/bin/perl bench/run-benchmarks.pl     --perl ~/perls/5.44-thr/bin/perl     --local-lib vendor/cpan/local-thr     --tier A --threshold 1 --ab-blocks 3     --json-out bench/results/m0-thr.json

# 2. Run full suite (Tiers A–E) on both classic and PERL_RC_STACK builds
~/perls/5.44-rc-dbg/bin/perl bench/run-benchmarks.pl     --perl ~/perls/5.44-rc-dbg/bin/perl     --local-lib vendor/cpan/local-rc     --tier all --threshold 50 --ab-blocks 5     --json-out bench/results/full-rc.json

# 3. Compare a feature branch against saved main baseline (fails CI on >3% significant regression)
perl bench/compare-results.pl bench/results/main-thr.json bench/results/branch-thr.json
```
