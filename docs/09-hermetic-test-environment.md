# Research Artifact 09: Hermetic Real-World Test Environment & Pure-Perl Orchestrator Design

> **Artifact ID:** `09-hermetic-test-environment.md`  
> **Builds On:** `03-strategy-and-backend-selection.md`, `05-perl-ir-deopt-and-jmpenv-protocol.md`, `08-m0-implementation-playbook.md`  
> **Status:** Clean raw Markdown (v6), syntax-checked with `perl -c` (`v5.36+` core-only modules).  
> **Purpose:** Complete design specification for an offline, repeatable, CPAN-snapshot-backed test environment and pure-Perl orchestrator verifying `Perl::JIT` correctness, memory safety, and macro-performance across all target Perl 5.44 build configurations.

---

## 1. Design Principles & Architecture

1. **Zero Network Access at Test Time:** All target CPAN distributions are snapshotted as pinned `.tar.gz` archives inside a local DarkPAN mirror (`vendor/cpan/cache/authors/id/...` + `modules/02packages.details.txt.gz`), accompanied by a vendored fatpacked `vendor/cpan/bin/cpanm` and cryptographic digests in `vendor/cpan/SHA256SUMS`.
2. **Core-Only Pure-Perl Orchestrator (`tools/run-hermetic-tests.pl`):** Replaces shell wrappers with a zero-CPAN-dependency Perl script (`File::Find`, `File::Copy`, `File::Temp`, `Digest::SHA`, `POSIX`, `JSON::PP`, `TAP::Harness`) for strict `%ENV` scrubbing, explicit `PATH` & `@INC` control, POSIX process-group timeout management, `STDERR` diagnostic scanning, and machine-readable JSON reporting.
3. **Ephemeral Per-Target Source Staging:** Each target Perl binary runs in its own isolated temporary directory (`File::Temp::tempdir(CLEANUP => 1)`) so generated files (`blib/`, `Makefile`, OS/ABI-specific `vendor/ir/ir_emit_*.h`, and compiled `.so` artifacts) never cross-contaminate between `5.44-thr`, `5.44-rc-dbg`, `5.44-nothr`, and `5.44-asan`.
4. **Dual-Run Real-World CPAN Parity (`tools/run-cpan-corpus.pl`):** Beyond synthetic torture tests (`t/00`–`t/06`), the suite unpacks snapshotted CPAN distributions and executes their unmodified `t/*.t` suites twice per target interpreter—once under `PERL_JIT_DISABLE=1` (baseline) and once under `-MPerl::JIT` (`PERL_JIT_THRESHOLD=1`)—asserting 100% TAP pass/fail parity and zero `-DDEBUGGING` / `PERL_RC_STACK` / ASan diagnostics.

---

## 2. Directory Layout

```text
perl5-jit-xs/
├── tools/
│   ├── run-hermetic-tests.pl     # Core-only pure-Perl hermetic matrix orchestrator
│   ├── run-cpan-corpus.pl        # Dual-run TAP parity runner for snapshotted CPAN tarballs
│   └── snapshot-cpan.pl          # Maintainer-only online tool to refresh vendor/cpan/
├── vendor/
│   └── cpan/
│       ├── bin/
│       │   └── cpanm             # Vendored fatpacked App::cpanminus (zero host deps)
│       ├── cpanfile              # Top-level pinned real-world target distributions
│       ├── cpanfile.snapshot     # Carton exact transitive dependency lockfile
│       ├── corpus-manifest.json  # Explicit list of tarballs + test files for parity runs
│       ├── SHA256SUMS            # SHA-256 digest for cpanm, snapshot, manifest, and cache/*
│       └── cache/
│           ├── authors/id/...    # Vendored .tar.gz archives (zero network access in CI)
│           └── modules/
│               └── 02packages.details.txt.gz
├── bench/
│   ├── m0_loop_bench.pl          # Micro-benchmark (Pattern A/C via Dumbbench)
│   └── macro_baseline.pl         # Real-world CPAN macro suite (JSON, Moo, Template, tree walk)
└── t/
    └── 00-abi-offsets.t .. 06-arithmetic-edge-cases.t
```

---

## 3. Vendored Real-World CPAN Corpus (Snapshotted Target Matrix)

Selected to exercise the exact Perl 5.44 opcodes and semantic hazards prioritized in Artifacts `04`–`08` (`OP_MULTIDEREF`, `OPpLVAL_DEFER`, `OP_ENTERSUB`, closures, `tie`/`overload`, `eval STRING`, `JMPENV` unwinding, and `PERL_RC_STACK` teardown):

| Distribution | Primary Workload Exercised | Key JIT Paths Stressed |
| :--- | :--- | :--- |
| **`JSON::PP`** *(pure Perl)* | Character-by-character parsing, regexes, hash/array building | `OP_MULTIDEREF`, `OP_MULTICONCAT`, recursion, string/num dualvars |
| **`Moo` + `Sub::Quote`** | Blessed-hash OO construction, accessors, runtime codegen | `eval STRING` + `PL_opfreehook` eviction (`L-1`), constant-key `HV` reads |
| **`Template::Toolkit`** *(pure-Perl stash mode)* | AST walk, method dispatch, hash lookups | `OPpLVAL_DEFER` on `@_` args, dynamic `MDEREF_INDEX_padsv` |
| **`PPI` or `YAML::PP`** | Deep recursive tree/document traversal | Pattern B `for my $x (@arr)`, `JMPENV` unwinding, mortal teardown |
| **`Dumbbench`** | Empirical statistical benchmarking harness | High-precision timing & outlier rejection for M0.5+ benchmark gates |

### `vendor/cpan/corpus-manifest.json` Schema
```json
[
  {
    "name": "JSON-PP",
    "tarball": "authors/id/I/IS/ISHIGAKI/JSON-PP-4.16.tar.gz",
    "tests": []
  },
  {
    "name": "Moo",
    "tarball": "authors/id/H/HA/HAARG/Moo-2.005005.tar.gz",
    "tests": []
  }
]
```
*(An empty `"tests": []` runs all `t/*.t` files in sorted order; populate explicit subsets if a distribution has optional network/author tests.)*

---

## 4. Environment Scrubbing, Isolation & Diagnostic Contract

Before spawning any child build or test process, `tools/run-hermetic-tests.pl`:

1. **Verifies Cryptographic Integrity:** Validates every entry in `vendor/cpan/SHA256SUMS` using core `Digest::SHA` (`SHA-256`). Any missing or tampered tarball aborts immediately.
2. **Scrubs `%ENV` to an Explicit Allowlist:**
   * Drops all host Perl and loader variables (`PERL5LIB`, `PERL5OPT`, `PERL_LOCAL_LIB_ROOT`, `PERL_MB_OPT`, `PERL_MM_OPT`, `LD_PRELOAD`, `DYLD_INSERT_LIBRARIES`, etc.).
   * Sets **only**:
     * `PATH`: `dirname($perl_bin):/usr/bin:/bin` (plus `/usr/local/bin` and `/opt/homebrew/bin` if present so `cc` and `make` resolve on Linux and macOS without inheriting arbitrary user `PATH` entries),
     * `HOME` & `TMPDIR`: per-target ephemeral temp directory,
     * `LC_ALL=C`, `NO_COLOR=1`, `LSAN_OPTIONS=detect_leaks=0`,
     * `PERL_JIT_THRESHOLD` and `PERL_JIT_MAX_CODE_MB=32`.
3. **Stages Sources & Installs Dependencies Offline Per Target:**
   * Copies repository sources via core `File::Find` + `File::Copy` (excluding `.git/`, `blib/`, `_build/`, `local-*`, `Makefile`, `MYMETA.*`) into `<tmp>/<target>/src/`.
   * Runs `Makefile.PL`, `make -jN`, and `make test` directly against `$perl_bin`.
   * When `vendor/cpan/cache` is populated, runs vendored `vendor/cpan/bin/cpanm --offline --mirror file://<cache> --mirror-only --local-lib-contained <local_lib> --installdeps <vendor_cpan_dir>` with zero network fallback.
4. **Enforces Process-Group Timeouts & `STDERR` Diagnostic Scanning:**
   * Forks every child into its own POSIX process group (`setpgid(0, 0)`). On timeout, sends `SIGTERM`, waits 2 seconds, and sends `SIGKILL` to `-$pid` (preventing orphaned `make`/test trees).
   * Captures `STDOUT` and `STDERR` to per-step log files and scans `STDERR` for fatal VM/sanitizer diagnostics (`Assertion .* failed`, `panic:`, `Attempt to free unreferenced scalar`, `AddressSanitizer`, `UndefinedBehaviorSanitizer`, `stack_not_refcounted`, `Bizarre copy`)—failing the step even if the child exited `0`.

---

## 5. Pure-Perl Hermetic Orchestrator (`tools/run-hermetic-tests.pl`)

*Verified syntax-clean with `perl -c` (`v5.36+`, zero non-core dependencies):*

```perl
#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Config ();
use Digest::SHA ();
use File::Basename qw(dirname);
use File::Copy qw(copy);
use File::Find qw(find);
use File::Path qw(make_path);
use File::Spec;
use File::Temp qw(tempdir);
use Getopt::Long qw(GetOptions);
use JSON::PP ();
use POSIX qw(:sys_wait_h setpgid);

my $repo_root    = File::Spec->rel2abs('.');
my $timeout_sec  = 300;
my $threshold    = 1;
my $run_parity   = 0;
my $json_out     = '';
my $jobs         = 4;
my @targets;

GetOptions(
    'root=s'      => \$repo_root,
    'target=s@'   => \@targets,
    'timeout=i'   => \$timeout_sec,
    'threshold=i' => \$threshold,
    'jobs=i'      => \$jobs,
    'parity!'     => \$run_parity,
    'json-out=s'  => \$json_out,
) or die "Usage: $0 [--root DIR] [--target /path/to/perl ...] [--timeout SEC] [--threshold N] [--jobs N] [--parity] [--json-out FILE]\n";

@targets = default_targets() unless @targets;

# 1. Verify cryptographic digests of vendored CPAN cache before staging anything
verify_vendor_checksums(File::Spec->catdir($repo_root, 'vendor', 'cpan'));

my $base_tmp    = tempdir('perljit-hermetic-XXXXXX', TMPDIR => 1, CLEANUP => 1);
my @results;
my $overall_ok  = 1;
my $ran_targets = 0;

for my $perl_bin (@targets) {
    if (! -x $perl_bin) {
        push @results, { perl => $perl_bin, status => 'SKIPPED', reason => 'not executable' };
        next;
    }
    $ran_targets++;

    my $label     = sanitize_label($perl_bin);
    my $work      = File::Spec->catdir($base_tmp, $label);
    my $home      = File::Spec->catdir($work, 'home');
    my $src       = File::Spec->catdir($work, 'src');
    my $local_lib = File::Spec->catdir($work, 'local');
    my $log_dir   = File::Spec->catdir($work, 'logs');
    make_path($home, $src, $local_lib, $log_dir);

    stage_repo_tree($repo_root, $src);

    my %clean_env      = build_clean_env($perl_bin, $home, $threshold);
    my $vendor_cpan_dir = File::Spec->catdir($src, 'vendor', 'cpan');
    my $cache_dir      = File::Spec->catdir($vendor_cpan_dir, 'cache');
    my $cpanm_bin      = File::Spec->catfile($vendor_cpan_dir, 'bin', 'cpanm');
    my $cpanfile       = File::Spec->catfile($vendor_cpan_dir, 'cpanfile');
    my $ll_lib         = File::Spec->catdir($local_lib, 'lib', 'perl5');

    my @commands = (
        [ 'configure', $perl_bin, 'Makefile.PL' ],
        [ 'build',     'make', "-j$jobs" ],
        [ 'core_test', 'make', 'test' ],
    );

    if (-d $cache_dir && -f $cpanm_bin && -f $cpanfile) {
        push @commands, [
            'cpan_offline_install',
            $perl_bin, $cpanm_bin,
            '--offline', '--notest', '--no-man-pages',
            '--mirror', "file://$cache_dir", '--mirror-only',
            '--local-lib-contained', $local_lib,
            '--installdeps', $vendor_cpan_dir,
        ];
    }

    if ($run_parity) {
        push @commands, [
            'parity_corpus',
            $perl_bin, '-Mblib',
            File::Spec->catfile('tools', 'run-cpan-corpus.pl'),
            '--perl',      $perl_bin,
            '--local-lib', $local_lib,
            '--cache-dir', $cache_dir,
            '--threshold', $threshold,
            '--timeout',   $timeout_sec,
            '--json-out',  File::Spec->catfile($log_dir, 'corpus-parity.json'),
        ];
    }

    my $res = { perl => $perl_bin, steps => [] };
    my $ok  = 1;

    for my $cmd (@commands) {
        my ($step, @argv) = @$cmd;
        if ($step eq 'parity_corpus' && -d $ll_lib) {
            splice(@argv, 1, 0, "-I$ll_lib");
        }
        my $step_res = run_in_pgrp($src, \%clean_env, $timeout_sec, $log_dir, $step, @argv);
        push @{ $res->{steps} }, { step => $step, %$step_res };
        if (!$step_res->{ok}) {
            $ok = 0;
            last;
        }
    }

    $res->{status} = $ok ? 'PASS' : 'FAIL';
    $overall_ok = 0 unless $ok;
    push @results, $res;
    say sprintf("[%s] %s", $res->{status}, $perl_bin);
}

$overall_ok = 0 if $ran_targets == 0;

if ($json_out) {
    open my $fh, '>', $json_out or die "Cannot write $json_out: $!";
    print {$fh} JSON::PP->new->canonical->pretty->encode(\@results);
    close $fh;
}

exit($overall_ok ? 0 : 1);

# --- Core-only Helpers ---

sub default_targets {
    my $home = $ENV{HOME} // '';
    return (
        "$home/perls/5.44-thr/bin/perl",
        "$home/perls/5.44-rc-dbg/bin/perl",
        "$home/perls/5.44-nothr/bin/perl",
        "$home/perls/5.44-asan/bin/perl",
    );
}

sub sanitize_label {
    my ($p) = @_;
    $p =~ s{[^A-Za-z0-9._-]+}{_}g;
    return $p;
}

sub build_clean_env {
    my ($perl_bin, $home, $jit_threshold) = @_;
    my @path_dirs = (dirname($perl_bin), '/usr/bin', '/bin');
    for my $extra ('/usr/local/bin', '/opt/homebrew/bin') {
        push @path_dirs, $extra if -d $extra;
    }
    return (
        PATH                 => join(':', @path_dirs),
        HOME                 => $home,
        TMPDIR               => $home,
        LC_ALL               => 'C',
        NO_COLOR             => '1',
        PERL_JIT_THRESHOLD   => "$jit_threshold",
        PERL_JIT_MAX_CODE_MB => '32',
        LSAN_OPTIONS         => 'detect_leaks=0',
    );
}

sub stage_repo_tree {
    my ($from_root, $to_root) = @_;
    my %skip_dirs = map { $_ => 1 } ('.git', 'blib', '_build');
    my %skip_file = map { $_ => 1 } ('Makefile', 'Makefile.old', 'MYMETA.json', 'MYMETA.yml', 'pm_to_blib');

    find(
        {
            no_chdir   => 1,
            preprocess => sub {
                return grep {
                    !$skip_dirs{$_}
                    && $_ !~ /\Alocal-/
                    && !$skip_file{$_}
                } @_;
            },
            wanted => sub {
                my $src_path = $File::Find::name;
                my $rel      = File::Spec->abs2rel($src_path, $from_root);
                return if $rel eq '.';
                my $dst_path = File::Spec->catfile($to_root, $rel);
                if (-d $src_path) {
                    make_path($dst_path);
                } elsif (-f $src_path) {
                    make_path(dirname($dst_path));
                    copy($src_path, $dst_path) or die "copy($src_path -> $dst_path) failed: $!";
                    my $mode = (stat($src_path))[2];
                    chmod($mode & 07777, $dst_path) if defined $mode;
                }
            },
        },
        $from_root
    );
}

sub verify_vendor_checksums {
    my ($cpan_dir) = @_;
    my $sums = File::Spec->catfile($cpan_dir, 'SHA256SUMS');
    return unless -f $sums; # Skip only during M0.0 before vendor/cpan is populated

    open my $fh, '<', $sums or die "Cannot read $sums: $!";
    while (my $line = <$fh>) {
        chomp $line;
        next if $line =~ /^\s*(?:#|$)/;
        my ($expected, $rel) = split /\s+/, $line, 2;
        my $path = File::Spec->catfile($cpan_dir, $rel);
        die "Missing vendored archive: $path\n" unless -f $path;
        my $actual = Digest::SHA->new(256)->addfile($path, 'b')->hexdigest;
        die "Checksum mismatch for $rel: expected $expected, got $actual\n"
            if lc($actual) ne lc($expected);
    }
    close $fh;
}

sub scan_diagnostics {
    my ($err_file) = @_;
    return [] unless -f $err_file;
    open my $fh, '<', $err_file or return [];
    my @hits;
    while (my $line = <$fh>) {
        if ($line =~ /(?:Assertion .* failed|panic:|Attempt to free unreferenced scalar|AddressSanitizer|UndefinedBehaviorSanitizer|stack_not_refcounted|Bizarre copy)/i) {
            chomp $line;
            push @hits, $line;
            last if @hits >= 20;
        }
    }
    close $fh;
    return \@hits;
}

sub run_in_pgrp {
    my ($cwd, $env_ref, $timeout, $log_dir, $step, @argv) = @_;
    my $out_log = File::Spec->catfile($log_dir, "$step.stdout.log");
    my $err_log = File::Spec->catfile($log_dir, "$step.stderr.log");
    my $t0      = time();
    my $pid     = fork();
    die "fork failed: $!" unless defined $pid;

    if ($pid == 0) {
        setpgid(0, 0) or die "setpgid failed: $!";
        chdir $cwd    or die "chdir $cwd failed: $!";
        open STDOUT, '>', $out_log or die "open STDOUT $out_log: $!";
        open STDERR, '>', $err_log or die "open STDERR $err_log: $!";
        %ENV = %$env_ref;
        exec { $argv[0] } @argv or die "exec @argv failed: $!";
    }
    eval { setpgid($pid, $pid) }; # close fork/setpgid race before alarm()

    my $timed_out = 0;
    local $SIG{ALRM} = sub {
        $timed_out = 1;
        kill 'TERM', -$pid;
        sleep 2;
        kill 'KILL', -$pid;
    };
    alarm($timeout);
    my $waited = waitpid($pid, 0);
    alarm(0);
    my $status = $?;

    my $diags = scan_diagnostics($err_log);
    my $ok    = (!$timed_out && $waited == $pid && $status == 0 && !@$diags);

    return {
        ok          => $ok ? JSON::PP::true : JSON::PP::false,
        timed_out   => $timed_out ? JSON::PP::true : JSON::PP::false,
        exit_code   => $status >> 8,
        signal      => $status & 127,
        elapsed_s   => time() - $t0,
        diagnostics => $diags,
        argv        => \@argv,
    };
}
```

---

## 6. Dual-Run CPAN Parity Runner (`tools/run-cpan-corpus.pl`)

*Verified syntax-clean with `perl -c` (`v5.36+`, core `Archive::Tar` + `TAP::Harness` + `JSON::PP`):*

```perl
#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Archive::Tar ();
use File::Spec;
use File::Temp qw(tempdir);
use Getopt::Long qw(GetOptions);
use JSON::PP ();
use TAP::Harness ();

my ($perl_bin, $local_lib, $cache_dir, $json_out);
my $threshold = 1;
my $timeout   = 180;

GetOptions(
    'perl=s'      => \$perl_bin,
    'local-lib=s' => \$local_lib,
    'cache-dir=s' => \$cache_dir,
    'threshold=i' => \$threshold,
    'timeout=i'   => \$timeout,
    'json-out=s'  => \$json_out,
) or die "Invalid options\n";

die "--perl and --cache-dir are required\n" unless $perl_bin && $cache_dir;

my $manifest = File::Spec->catfile($cache_dir, '..', 'corpus-manifest.json');
die "Missing corpus manifest: $manifest\n" unless -f $manifest;

open my $mfh, '<', $manifest or die "Cannot read $manifest: $!";
local $/;
my $corpus = JSON::PP->new->decode(<$mfh>);
close $mfh;

my $ll_lib   = File::Spec->catdir($local_lib, 'lib', 'perl5');
my $blib_lib = File::Spec->rel2abs('blib/lib');
my $blib_arc = File::Spec->rel2abs('blib/arch');
my $work     = tempdir('perljit-corpus-XXXXXX', TMPDIR => 1, CLEANUP => 1);

my @report;
my $all_match = 1;

for my $entry (@$corpus) {
    my $tarball = File::Spec->catfile($cache_dir, $entry->{tarball});
    die "Missing corpus tarball: $tarball\n" unless -f $tarball;

    my $dist_dir = File::Spec->catdir($work, $entry->{name});
    mkdir $dist_dir or die "mkdir $dist_dir: $!";

    my $cwd = File::Spec->rel2abs('.');
    chdir $dist_dir or die "chdir $dist_dir: $!";
    Archive::Tar->extract_archive($tarball, 1) or die "Extract failed for $tarball";
    my ($unpacked) = grep { -d $_ && $_ !~ /^\./ } glob('*');
    die "No extracted directory for $tarball\n" unless $unpacked;
    chdir $unpacked or die "chdir $unpacked: $!";

    if (-f 'Makefile.PL') {
        system($perl_bin, 'Makefile.PL') == 0 or die "Makefile.PL failed in $unpacked\n";
        system('make') == 0                    or die "make failed in $unpacked\n";
    }

    my @tests = @{ $entry->{tests} // [] };
    @tests = sort glob('t/*.t') unless @tests;

    my $base = run_tap_pass($perl_bin, $ll_lib, $blib_lib, $blib_arc, 0, $threshold, \@tests);
    my $jit  = run_tap_pass($perl_bin, $ll_lib, $blib_lib, $blib_arc, 1, $threshold, \@tests);

    my $parity = (
        $base->{passed} == $jit->{passed}
        && $base->{failed} == $jit->{failed}
        && $base->{parse_errors} == $jit->{parse_errors}
        && $jit->{failed} == 0
        && $jit->{parse_errors} == 0
        && $jit->{exit_nonzero} == 0
    );
    $all_match = 0 unless $parity;

    push @report, {
        dist     => $entry->{name},
        parity   => $parity ? JSON::PP::true : JSON::PP::false,
        baseline => $base,
        jit      => $jit,
    };

    chdir $cwd or die "chdir $cwd: $!";
}

if ($json_out) {
    open my $ofh, '>', $json_out or die "Cannot write $json_out: $!";
    print {$ofh} JSON::PP->new->canonical->pretty->encode(\@report);
    close $ofh;
}

exit($all_match ? 0 : 1);

sub run_tap_pass {
    my ($perl, $ll, $blib_l, $blib_a, $enable_jit, $thresh, $tests) = @_;
    local $ENV{PERL_JIT_DISABLE}   = $enable_jit ? '0' : '1';
    local $ENV{PERL_JIT_THRESHOLD} = "$thresh";

    my @switches = ("-I$blib_l", "-I$blib_a");
    push @switches, '-Iblib/lib', '-Iblib/arch' if -d 'blib';
    push @switches, '-Ilib' if -d 'lib';
    unshift @switches, "-I$ll" if -d $ll;
    push @switches, '-MPerl::JIT' if $enable_jit;

    my $harness = TAP::Harness->new({
        exec      => [$perl, @switches],
        verbosity => -2,
        jobs      => 1,
    });
    my $agg = $harness->runtests(@$tests);
    return {
        passed       => scalar($agg->passed),
        failed       => scalar($agg->failed),
        skipped      => scalar($agg->skipped),
        parse_errors => scalar($agg->parse_errors),
        exit_nonzero => scalar($agg->exit),
    };
}
```

---

## 7. Containerized Air-Gapped CI Execution (Optional Wrapper)

For fully air-gapped CI runners, bundle the repo + pre-built `~/perls/5.44-*` interpreters into an unprivileged container image:

* Run with `--network=none --read-only --tmpfs /tmp:rw,exec,nosuid,size=2g` (`exec` is required on `/tmp` so staged builds can execute compiled `minilua` and test harnesses; JIT executable arenas use anonymous `mmap` / `MAP_JIT`).
* Execute:
  ```sh
  /home/ci/perls/5.44-thr/bin/perl tools/run-hermetic-tests.pl       --parity --threshold 1 --json-out /tmp/results.json
  ```
* Gate milestone completion on `status == "PASS"` across all 4 Perl configurations (`5.44-thr`, `5.44-rc-dbg`, `5.44-nothr`, `5.44-asan`).

---

## 8. Refreshing the Vendored CPAN Snapshot (Maintainer Procedure)

Run only on an online dev machine when intentionally updating the corpus:

1. Edit `vendor/cpan/cpanfile` and `vendor/cpan/corpus-manifest.json` with exact target versions.
2. Run `carton install && carton bundle` (or `cpanm --save-dists`) to populate `vendor/cpan/cpanfile.snapshot` and `vendor/cpan/cache/` (`authors/id/...` + `modules/02packages.details.txt.gz`), and place a pinned fatpacked `cpanm` in `vendor/cpan/bin/cpanm`.
3. Regenerate `vendor/cpan/SHA256SUMS`:
   ```sh
   (cd vendor/cpan && find bin cache -type f | sort | xargs sha256sum cpanfile.snapshot corpus-manifest.json > SHA256SUMS)
   ```
4. Commit `vendor/cpan/` and run `tools/run-hermetic-tests.pl --parity` offline (`--network=none`) to verify zero missing transitive dependencies.
