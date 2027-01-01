#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Cwd qw(abs_path);
use File::Basename qw(dirname);
use File::Spec;
use Getopt::Long qw(GetOptions);
use Time::HiRes qw(gettimeofday tv_interval);

my $repo_root   = abs_path(File::Spec->catdir(dirname(__FILE__), '..'));
my $default_thr = File::Spec->catfile(dirname($repo_root), 'perl5-builds', '5.44-thr', 'bin', 'perl');
my $perl_bin    = (-x $default_thr) ? $default_thr : $^X;

my $do_fast     = 0;
my $do_clang    = 0;
my $do_hermetic = 0;
my $do_valgrind = 0;
my $do_full     = 0;
my $clean       = 0;
my $jobs        = 8;
my $vg_jobs     = 4;
my $threshold;

GetOptions(
    'perl=s'      => \$perl_bin,
    'fast!'       => \$do_fast,
    'clang!'      => \$do_clang,
    'hermetic!'   => \$do_hermetic,
    'valgrind!'   => \$do_valgrind,
    'full!'       => \$do_full,
    'clean!'      => \$clean,
    'jobs=i'      => \$jobs,
    'vg-jobs=i'   => \$vg_jobs,
    'threshold=i' => \$threshold,
) or die join("\n",
    "Usage: $0 [modes] [options] [t/foo.t ...]",
    "  Modes (default: --fast):",
    "    --fast        Incremental strict-gcc build + load check + prove (default & threshold=1)",
    "    --clang       Incremental strict-clang build + tests in isolated cache dir",
    "    --hermetic    4-Perl incremental hermetic matrix (thr, rc-dbg, nothr, asan)",
    "    --valgrind    Valgrind memory-safety check (default: all t/*.t or given files)",
    "    --full        Run --fast, --clang, --hermetic, and --valgrind in sequence",
    "  Options:",
    "    --perl PATH   Primary Perl binary (default: ../perl5-builds/5.44-thr/bin/perl)",
    "    --jobs N      Build/test parallelism (default: 8)",
    "    --vg-jobs N   Valgrind parallelism (default: 4)",
    "    --threshold N Run only a single PERL_JIT_THRESHOLD in --fast / --valgrind",
    "    --clean       Force clean reconfigure / wipe hermetic cache",
    ""
);

$jobs    = 1 if $jobs < 1;
$vg_jobs = 1 if $vg_jobs < 1;
die "Perl binary not executable: $perl_bin\n" unless -x $perl_bin;

if ($do_full) {
    $do_fast = $do_clang = $do_hermetic = $do_valgrind = 1;
}
if (!$do_fast && !$do_clang && !$do_hermetic && !$do_valgrind) {
    $do_fast = 1;
}

my @tests = @ARGV;
my @summary;
my $t_all = [gettimeofday];

chdir $repo_root or die "chdir $repo_root: $!";

sub run_stage ($name, $code) {
    say "=== [$name] ===";
    my $t0 = [gettimeofday];
    my $ok = $code->();
    my $dt = tv_interval($t0);
    push @summary, { name => $name, ok => $ok, elapsed => $dt };
    if (!$ok) {
        say sprintf("=== [%s] FAILED (%.1fs) ===", $name, $dt);
        print_summary();
        exit 1;
    }
    say sprintf("=== [%s] PASS (%.1fs) ===\n", $name, $dt);
}

sub print_summary () {
    say "Summary:";
    for my $s (@summary) {
        printf "  %-14s %-4s (%5.1fs)\n", $s->{name}, ($s->{ok} ? 'PASS' : 'FAIL'), $s->{elapsed};
    }
    printf "  %-14s      (%5.1fs)\n", 'TOTAL', tv_interval($t_all);
}

sub query_strict_ccflags ($p) {
    open my $fh, '-|', $p, '-MConfig', '-e', 'print $Config::Config{ccflags} // ""'
        or die "Failed to query ccflags from $p: $!";
    my $ccflags = <$fh> // '';
    close $fh;
    chomp $ccflags;
    return "$ccflags -Wall -Wextra -Werror -Wno-unused-parameter";
}

sub capture_merged (@cmd) {
    my $pid = open(my $fh, '-|');
    die "fork failed: $!" unless defined $pid;
    if ($pid == 0) {
        open STDERR, '>&', \*STDOUT or die "dup stderr: $!";
        exec { $cmd[0] } @cmd or die "exec @cmd: $!";
    }
    local $/;
    my $out = <$fh> // '';
    close $fh;
    return ($?, $out);
}

sub run_prove ($p, $thresh, @files) {
    local $ENV{PERL_JIT_THRESHOLD};
    if (defined $thresh) {
        $ENV{PERL_JIT_THRESHOLD} = "$thresh";
    } else {
        delete $ENV{PERL_JIT_THRESHOLD};
    }
    my @args = @files ? @files : ('t/');
    my $label = defined($thresh) ? "threshold=$thresh" : "threshold=default";
    say "Running prove ($label, -j$jobs): @args";
    my $rc = system(
        $p, '-MApp::Prove', '-e',
        'my $a = App::Prove->new; $a->process_args(@ARGV); exit($a->run ? 0 : 1);',
        '--', "-j$jobs", '--exec', "$p -Mblib", @args
    );
    return $rc == 0;
}

if ($do_fast) {
    run_stage('fast', sub {
        my $ccflags = query_strict_ccflags($perl_bin);
        my $need_cfg = $clean || !-f 'Makefile' || ((-M 'Makefile.PL') < (-M 'Makefile'));
        if ($clean && -f 'Makefile') {
            system('make', 'realclean');
        }
        if ($need_cfg) {
            say "Configuring with $perl_bin ...";
            system($perl_bin, 'Makefile.PL', "CCFLAGS=$ccflags", 'OPTIMIZE=-O2 -g') == 0
                or return 0;
        }
        say "Building (make -j$jobs, strict -Werror) ...";
        system('make', "-j$jobs", "CCFLAGS=$ccflags", 'OPTIMIZE=-O2 -g') == 0
            or return 0;

        say "Checking load-time warnings ...";
        my ($lrc, $warn_out) = capture_merged($perl_bin, '-w', '-Mblib', '-e', 'require Perl::JIT');
        if ($lrc != 0 || $warn_out ne '') {
            warn "Unexpected load-time output/warning (rc=$lrc):\n$warn_out\n";
            return 0;
        }

        if (defined $threshold) {
            return run_prove($perl_bin, $threshold, @tests);
        }
        return run_prove($perl_bin, undef, @tests)
            && run_prove($perl_bin, 1, @tests);
    });
}

if ($do_clang) {
    run_stage('clang', sub {
        my @cmd = (
            $perl_bin,
            File::Spec->catfile($repo_root, 'tools', 'run-hermetic-tests.pl'),
            '--target', $perl_bin,
            '--cc', 'clang',
            '--jobs', $jobs,
            '--parallel', 1,
            ($clean ? ('--clean') : ()),
            (defined($threshold) ? ('--threshold', $threshold) : ('--both-thresholds')),
            (@tests ? ('--tests', join(',', @tests)) : ()),
        );
        return system(@cmd) == 0;
    });
}

if ($do_hermetic) {
    run_stage('hermetic', sub {
        my @cmd = (
            $perl_bin,
            File::Spec->catfile($repo_root, 'tools', 'run-hermetic-tests.pl'),
            '--jobs', $jobs,
            '--parallel', 4,
            ($clean ? ('--clean') : ()),
            (defined($threshold) ? ('--threshold', $threshold) : ('--both-thresholds')),
            (@tests ? ('--tests', join(',', @tests)) : ()),
        );
        return system(@cmd) == 0;
    });
}

if ($do_valgrind) {
    run_stage('valgrind', sub {
        my $vg_thresh = defined($threshold) ? $threshold : 1;
        my @cmd = (
            $perl_bin,
            File::Spec->catfile($repo_root, 'tools', 'run-valgrind.pl'),
            '--perl', $perl_bin,
            '--jobs', $vg_jobs,
            '--threshold', $vg_thresh,
            @tests,
        );
        return system(@cmd) == 0;
    });
}

print_summary();
exit 0;
