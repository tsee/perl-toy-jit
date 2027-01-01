#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Cwd qw(abs_path);
use Digest::SHA ();
use File::Basename qw(dirname);
use File::Copy qw(copy);
use File::Find qw(find);
use File::Path qw(make_path remove_tree);
use File::Spec;
use File::Temp qw(tempdir);
use Getopt::Long qw(GetOptions);
use JSON::PP ();
use POSIX qw(setpgid _exit);

my $repo_root       = File::Spec->rel2abs('.');
my $timeout_sec     = 300;
my $threshold       = 1;
my $both_thresholds = 0;
my $run_parity      = 0;
my $json_out        = '';
my $jobs            = 8;
my $parallel        = 4;
my $cache_dir       = ($ENV{XDG_CACHE_HOME} // "$ENV{HOME}/.cache") . '/perljit-hermetic';
my $use_cache       = 1;
my $clean           = 0;
my $cc              = '';
my @targets;
my @test_specs;

GetOptions(
    'root=s'           => \$repo_root,
    'target=s@'        => \@targets,
    'timeout=i'        => \$timeout_sec,
    'threshold=i'      => \$threshold,
    'both-thresholds!' => \$both_thresholds,
    'tests=s@'         => \@test_specs,
    'jobs=i'           => \$jobs,
    'parallel=i'       => \$parallel,
    'parity!'          => \$run_parity,
    'cache-dir=s'      => \$cache_dir,
    'cache!'           => \$use_cache,
    'clean!'           => \$clean,
    'cc=s'             => \$cc,
    'json-out=s'       => \$json_out,
) or die join(' ',
    "Usage: $0 [--root DIR] [--target /path/to/perl ...] [--cc COMPILER]",
    "[--timeout SEC] [--threshold N | --both-thresholds] [--tests FILE[,FILE]]",
    "[--jobs N] [--parallel N] [--cache-dir DIR] [--no-cache] [--clean]",
    "[--parity] [--json-out FILE]\n"
);

$parallel  = 1 if $parallel < 1;
$jobs      = 1 if $jobs < 1;
$repo_root = File::Spec->rel2abs($repo_root);

my @test_files;
for my $spec (@test_specs) {
    for my $part (split /[\s,]+/, $spec) {
        next if $part eq '';
        push @test_files, $part;
    }
}

@targets = default_targets() unless @targets;

verify_vendor_checksums(File::Spec->catdir($repo_root, 'vendor', 'cpan'));

my $base_tmp;
if ($use_cache) {
    make_path($cache_dir);
} else {
    $base_tmp = tempdir('perljit-hermetic-XXXXXX', TMPDIR => 1, CLEANUP => 1);
}

my @results;
my $overall_ok  = 1;
my $ran_targets = 0;

my $active_cap = ($parallel < scalar(@targets)) ? $parallel : scalar(@targets);
$active_cap = 1 if $active_cap < 1;
my $make_jobs = int($jobs / $active_cap);
$make_jobs = 1 if $make_jobs < 1;

my @work_items;
my %running;

for my $idx (0 .. $#targets) {
    my $perl_bin = (-e $targets[$idx] ? (abs_path($targets[$idx]) // $targets[$idx]) : $targets[$idx]);
    if (! -x $perl_bin) {
        $work_items[$idx] = { skipped => 1, result => { perl => $perl_bin, status => 'SKIPPED', reason => 'not executable' } };
        next;
    }
    $ran_targets++;

    while (scalar(keys %running) >= $parallel) {
        my $done_pid = waitpid(-1, 0);
        last if $done_pid <= 0;
        delete $running{$done_pid};
    }

    my $label = sanitize_label($perl_bin . ($cc ne '' ? "_cc_$cc" : ''));
    my $work  = $use_cache
        ? File::Spec->catdir($cache_dir, $label)
        : File::Spec->catdir($base_tmp, sprintf('%02d-%s', $idx, $label));
    if ($clean && -d $work) {
        remove_tree($work);
    }
    make_path($work);
    my $result_file = File::Spec->catfile($work, 'result.json');
    $work_items[$idx] = { skipped => 0, perl => $perl_bin, work => $work, result_file => $result_file };

    my $pid = fork();
    die "fork failed: $!" unless defined $pid;
    if ($pid == 0) {
        my $t0        = time();
        my $home      = File::Spec->catdir($work, 'home');
        my $src       = File::Spec->catdir($work, 'src');
        my $local_lib = File::Spec->catdir($work, 'local');
        my $log_dir   = File::Spec->catdir($work, 'logs');
        make_path($home, $src, $local_lib, $log_dir);

        sync_repo_tree($repo_root, $src);

        my %clean_env       = build_clean_env($perl_bin, $home, $threshold, $make_jobs);
        my $vendor_cpan_dir = File::Spec->catdir($src, 'vendor', 'cpan');
        my $cpan_cache_dir  = File::Spec->catdir($vendor_cpan_dir, 'cache');
        my $cpanm_bin       = File::Spec->catfile($vendor_cpan_dir, 'bin', 'cpanm');
        my $cpanfile        = File::Spec->catfile($vendor_cpan_dir, 'cpanfile');

        my $strict_ccflags = query_strict_ccflags($perl_bin);
        my @cc_args = $cc ne '' ? ("CC=$cc", "LD=$cc") : ();

        my $cfg_sig_file = File::Spec->catfile($src, '.configure.sig');
        my $want_cfg_sig = compute_configure_sig($perl_bin, $cc, $strict_ccflags, $src);
        my $have_cfg_sig = read_text_file($cfg_sig_file);
        my $need_cfg     = (! -f File::Spec->catfile($src, 'Makefile') || $have_cfg_sig ne $want_cfg_sig);

        my @commands;
        if ($need_cfg) {
            push @commands, [
                'configure', undef,
                $perl_bin, 'Makefile.PL', @cc_args, "CCFLAGS=$strict_ccflags", 'OPTIMIZE=-O2 -g',
            ];
        }
        push @commands, [
            'build', undef,
            'make', "-j$make_jobs", @cc_args, "CCFLAGS=$strict_ccflags", 'OPTIMIZE=-O2 -g',
        ];
        push @commands, [
            'load_check', undef,
            $perl_bin, '-w', '-Mblib', '-e', 'require Perl::JIT',
        ];

        my @prove_base = (
            $perl_bin, '-MApp::Prove', '-e',
            'my $a = App::Prove->new; $a->process_args(@ARGV); exit($a->run ? 0 : 1);',
            '--', "-j$make_jobs", '--exec', "$perl_bin -Mblib",
            (@test_files ? @test_files : ('t/')),
        );

        if ($both_thresholds) {
            push @commands, [ 'core_test_default', { PERL_JIT_THRESHOLD => undef }, @prove_base ];
            push @commands, [ 'core_test_t1',      { PERL_JIT_THRESHOLD => '1' },   @prove_base ];
        } else {
            push @commands, [ 'core_test', { PERL_JIT_THRESHOLD => "$threshold" }, @prove_base ];
        }

        if (-d $cpan_cache_dir && -f $cpanm_bin && -f $cpanfile) {
            my $cpan_sig_file = File::Spec->catfile($local_lib, '.cpan-installed.sig');
            my $want_cpan_sig = compute_cpan_sig($perl_bin, $vendor_cpan_dir);
            if (read_text_file($cpan_sig_file) ne $want_cpan_sig) {
                push @commands, [
                    'cpan_offline_install', undef,
                    $perl_bin, $cpanm_bin,
                    '--offline', '--notest', '--no-man-pages',
                    '--mirror', "file://$cpan_cache_dir", '--mirror-only',
                    '--local-lib-contained', $local_lib,
                    '--installdeps', $vendor_cpan_dir,
                ];
            }
        }

        if ($run_parity && -f File::Spec->catfile($src, 'tools', 'run-cpan-corpus.pl')) {
            my $manifest = File::Spec->catfile($src, 'tools', 'cpan-corpus.json');
            if (-f $manifest) {
                push @commands, [
                    'parity_corpus', undef,
                    $perl_bin,
                    File::Spec->catfile('tools', 'run-cpan-corpus.pl'),
                    '--perl',      $perl_bin,
                    '--jit-root',  $src,
                    '--manifest',  $manifest,
                    '--threshold', $threshold,
                    '--timeout',   $timeout_sec,
                    '--json-out',  File::Spec->catfile($log_dir, 'corpus-parity.json'),
                ];
            }
        }

        my $res = { perl => $perl_bin, cc => ($cc || 'default'), steps => [], log_dir => $log_dir };
        my $ok  = 1;

        for my $cmd (@commands) {
            my ($step, $env_override, @argv) = @$cmd;
            my %step_env = %clean_env;
            if ($env_override) {
                for my $k (keys %$env_override) {
                    if (defined $env_override->{$k}) {
                        $step_env{$k} = $env_override->{$k};
                    } else {
                        delete $step_env{$k};
                    }
                }
            }
            my $step_res = run_in_pgrp($src, \%step_env, $timeout_sec, $log_dir, $step, @argv);
            if ($step eq 'load_check' && $step_res->{ok}) {
                my $err_log = File::Spec->catfile($log_dir, "$step.stderr.log");
                my $out_log = File::Spec->catfile($log_dir, "$step.stdout.log");
                if ((-s $err_log // 0) > 0 || (-s $out_log // 0) > 0) {
                    $step_res->{ok} = JSON::PP::false;
                    push @{ $step_res->{diagnostics} }, 'Unexpected output/warnings during require Perl::JIT';
                }
            }
            push @{ $res->{steps} }, { step => $step, %$step_res };
            if (!$step_res->{ok}) {
                $ok = 0;
                last;
            }
            if ($step eq 'configure') {
                write_text_file($cfg_sig_file, $want_cfg_sig);
            } elsif ($step eq 'cpan_offline_install') {
                my $cpan_sig_file = File::Spec->catfile($local_lib, '.cpan-installed.sig');
                write_text_file($cpan_sig_file, compute_cpan_sig($perl_bin, $vendor_cpan_dir));
            }
        }

        $res->{status}    = $ok ? 'PASS' : 'FAIL';
        $res->{elapsed_s} = time() - $t0;
        open my $rfh, '>', $result_file or die "Cannot write $result_file: $!";
        print {$rfh} JSON::PP->new->canonical->encode($res);
        close $rfh;
        POSIX::_exit(0);
    }
    $running{$pid} = $idx;
}

while (%running) {
    my $done_pid = waitpid(-1, 0);
    last if $done_pid <= 0;
    delete $running{$done_pid};
}

for my $item (@work_items) {
    if ($item->{skipped}) {
        push @results, $item->{result};
        say sprintf("[SKIPPED] %s (%s)", $item->{result}{perl}, $item->{result}{reason});
        next;
    }
    my $res;
    if (-f $item->{result_file} && open my $rfh, '<', $item->{result_file}) {
        local $/;
        $res = eval { JSON::PP->new->decode(<$rfh>) };
        close $rfh;
    }
    if (!$res) {
        $res = { perl => $item->{perl}, status => 'FAIL', elapsed_s => 0, steps => [] };
    }
    $overall_ok = 0 if ($res->{status} // '') ne 'PASS';
    push @results, $res;
    my $cc_tag = ($res->{cc} && $res->{cc} ne 'default') ? " [cc=$res->{cc}]" : '';
    if (($res->{status} // '') eq 'PASS') {
        say sprintf("[PASS] %s%s (%ds)", $res->{perl}, $cc_tag, $res->{elapsed_s} // 0);
    } else {
        my $fail_step = ($res->{steps} && @{ $res->{steps} }) ? $res->{steps}[-1] : {};
        say sprintf("[FAIL] %s%s (step=%s, rc=%s, sig=%s)",
            $res->{perl},
            $cc_tag,
            $fail_step->{step} // 'unknown',
            $fail_step->{exit_code} // '?',
            $fail_step->{signal} // '?');
        if ($res->{log_dir} && $fail_step->{step}) {
            for my $ext ('stderr.log', 'stdout.log') {
                my $lf = File::Spec->catfile($res->{log_dir}, "$fail_step->{step}.$ext");
                if (-f $lf && open my $lfh, '<', $lf) {
                    my @lines = <$lfh>;
                    close $lfh;
                    if (@lines) {
                        my $start = @lines > 40 ? @lines - 40 : 0;
                        say "--- $fail_step->{step}.$ext (tail) ---";
                        print @lines[$start .. $#lines];
                    }
                }
            }
        }
    }
}

$overall_ok = 0 if $ran_targets == 0;

if ($json_out) {
    make_path(dirname($json_out));
    open my $fh, '>', $json_out or die "Cannot write $json_out: $!";
    print {$fh} JSON::PP->new->canonical->pretty->encode(\@results);
    close $fh;
}

exit($overall_ok ? 0 : 1);

sub default_targets {
    return (
        '/home/steffenm/src/perl5-builds/5.44-thr/bin/perl',
        '/home/steffenm/src/perl5-builds/5.44-rc-dbg/bin/perl',
        '/home/steffenm/src/perl5-builds/5.44-nothr/bin/perl',
        '/home/steffenm/src/perl5-builds/5.44-asan/bin/perl',
    );
}

sub query_strict_ccflags {
    my ($perl_bin) = @_;
    local $ENV{ASAN_OPTIONS} = 'detect_leaks=0';
    local $ENV{LSAN_OPTIONS} = 'detect_leaks=0';
    open my $fh, '-|', $perl_bin, '-MConfig', '-e', 'print $Config::Config{ccflags} // ""'
        or die "Failed to query ccflags from $perl_bin: $!";
    my $ccflags = <$fh> // '';
    close $fh;
    chomp $ccflags;
    return "$ccflags -Wall -Wextra -Werror -Wno-unused-parameter";
}

sub sanitize_label {
    my ($p) = @_;
    $p =~ s{[^A-Za-z0-9._-]+}{_}g;
    return $p;
}

sub build_clean_env {
    my ($perl_bin, $home, $jit_threshold, $j) = @_;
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
        HARNESS_OPTIONS      => "j$j",
        PERL_JIT_THRESHOLD   => "$jit_threshold",
        PERL_JIT_MAX_CODE_MB => '32',
        ASAN_OPTIONS         => 'detect_leaks=0',
        LSAN_OPTIONS         => 'detect_leaks=0',
    );
}

sub is_generated_rel {
    my ($rel) = @_;
    return 1 if $rel =~ m{\A(?:blib|_build)(?:/|\z)};
    return 1 if $rel =~ m{\A(?:Makefile|Makefile\.old|MYMETA\.json|MYMETA\.yml|pm_to_blib|JIT\.c|JIT\.bs|JIT\.xsc|minilua|gen_ir_fold_hash|\.configure\.sig)\z};
    return 1 if $rel =~ m{\.(?:o|so|bundle|dll)\z};
    return 1 if $rel =~ m{\Avendor/ir/(?:ir_emit_[^/]+\.h|ir_fold_hash\.h)\z};
    return 0;
}

sub files_identical {
    my ($a, $b) = @_;
    return 0 unless -f $a && -f $b;
    return 0 if (-s $a) != (-s $b);
    open my $fa, '<:raw', $a or return 0;
    open my $fb, '<:raw', $b or return 0;
    my ($ba, $bb);
    while (1) {
        my $na = read($fa, $ba, 65536);
        my $nb = read($fb, $bb, 65536);
        return 0 if !defined($na) || !defined($nb) || $na != $nb || $ba ne $bb;
        last if $na == 0;
    }
    return 1;
}

sub sync_repo_tree {
    my ($from_root, $to_root) = @_;
    my %skip_dirs = map { $_ => 1 } ('.git', 'blib', '_build');
    my %wanted_src;

    find(
        {
            no_chdir   => 1,
            preprocess => sub {
                return grep {
                    !$skip_dirs{$_}
                    && $_ !~ /\Alocal-/
                } @_;
            },
            wanted => sub {
                my $src_path = $File::Find::name;
                my $rel      = File::Spec->abs2rel($src_path, $from_root);
                return if $rel eq '.';
                if (is_generated_rel($rel)) {
                    $File::Find::prune = 1 if -d $src_path;
                    return;
                }
                my $dst_path = File::Spec->catfile($to_root, $rel);
                if (-d $src_path) {
                    $wanted_src{$rel} = 'd';
                    make_path($dst_path) unless -d $dst_path;
                } elsif (-f $src_path) {
                    $wanted_src{$rel} = 'f';
                    if (!files_identical($src_path, $dst_path)) {
                        make_path(dirname($dst_path));
                        copy($src_path, $dst_path) or die "copy($src_path -> $dst_path) failed: $!";
                        my $mode = (stat($src_path))[2];
                        chmod($mode & 07777, $dst_path) if defined $mode;
                    }
                }
            },
        },
        $from_root
    );

    # Remove stale non-generated files in $to_root that disappeared from $from_root
    my @stale_files;
    find(
        {
            no_chdir => 1,
            wanted   => sub {
                my $dst_path = $File::Find::name;
                my $rel      = File::Spec->abs2rel($dst_path, $to_root);
                return if $rel eq '.';
                if (is_generated_rel($rel)) {
                    $File::Find::prune = 1 if -d $dst_path;
                    return;
                }
                if (-f $dst_path && !$wanted_src{$rel}) {
                    push @stale_files, $dst_path;
                }
            },
        },
        $to_root
    );
    unlink $_ for @stale_files;
}

sub compute_configure_sig {
    my ($perl_bin, $cc_name, $ccflags, $src) = @_;
    my $sha = Digest::SHA->new(256);
    $sha->add("perl=$perl_bin\ncc=$cc_name\nccflags=$ccflags\n");
    for my $f ('Makefile.PL', 'typemap') {
        my $p = File::Spec->catfile($src, $f);
        $sha->addfile($p, 'b') if -f $p;
    }
    return $sha->hexdigest;
}

sub compute_cpan_sig {
    my ($perl_bin, $vendor_cpan_dir) = @_;
    my $sha = Digest::SHA->new(256);
    $sha->add("perl=$perl_bin\n");
    for my $f ('cpanfile', 'SHA256SUMS') {
        my $p = File::Spec->catfile($vendor_cpan_dir, $f);
        $sha->addfile($p, 'b') if -f $p;
    }
    return $sha->hexdigest;
}

sub read_text_file {
    my ($path) = @_;
    return '' unless -f $path;
    open my $fh, '<', $path or return '';
    local $/;
    my $s = <$fh> // '';
    close $fh;
    return $s;
}

sub write_text_file {
    my ($path, $content) = @_;
    make_path(dirname($path));
    open my $fh, '>', $path or die "Cannot write $path: $!";
    print {$fh} $content;
    close $fh;
}

sub verify_vendor_checksums {
    my ($cpan_dir) = @_;
    my $sums = File::Spec->catfile($cpan_dir, 'SHA256SUMS');
    return unless -f $sums;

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
    eval { setpgid($pid, $pid) };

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
