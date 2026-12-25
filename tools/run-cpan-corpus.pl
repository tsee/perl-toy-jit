#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Cwd qw(abs_path getcwd);
use File::Basename qw(basename dirname);
use File::Copy qw(copy);
use File::Find qw(find);
use File::Path qw(make_path);
use File::Spec;
use File::Temp qw(tempdir);
use Getopt::Long qw(GetOptions);
use JSON::PP ();
use POSIX qw(:sys_wait_h setpgid);
use Time::HiRes qw(gettimeofday tv_interval);

my $perl_bin  = '/home/steffenm/src/perl5-builds/5.44-thr/bin/perl';
my $jit_root  = File::Spec->rel2abs('.');
my $threshold = 1;
my $timeout   = 120;
my $profile   = 0;
my $test_pat  = '';
my $fetch     = 0;
my $json_out  = '';

GetOptions(
    'perl=s'      => \$perl_bin,
    'jit-root=s'  => \$jit_root,
    'threshold=i' => \$threshold,
    'timeout=i'   => \$timeout,
    'profile!'    => \$profile,
    'test=s'      => \$test_pat,
    'fetch!'      => \$fetch,
    'json-out=s'  => \$json_out,
) or die "Usage: $0 [options] <dir|tarball|dist>...\n";

$jit_root = File::Spec->rel2abs($jit_root);
die "Perl binary not executable: $perl_bin\n" unless -x $perl_bin;
my $jit_so = File::Spec->catfile($jit_root, 'blib', 'arch', 'auto', 'Perl', 'JIT', 'JIT.so');
die "Built Perl::JIT not found at $jit_so (run make first)\n" unless -f $jit_so;
die "Specify at least one target directory, tarball, or dist name.\n" unless @ARGV;

my $diag_re = qr/(?:Assertion .* failed|panic:|Attempt to free unreferenced scalar|AddressSanitizer|UndefinedBehaviorSanitizer|Bizarre copy|Segmentation fault)/;

sub build_clean_env (%extra) {
    my @path_dirs = (dirname($perl_bin));
    for my $d ('/usr/local/bin', '/usr/bin', '/bin', '/opt/homebrew/bin') {
        push @path_dirs, $d if -d $d;
    }
    my %env = (
        PATH               => join(':', @path_dirs),
        LC_ALL             => 'C',
        NO_COLOR           => '1',
        PERL_MM_USE_DEFAULT => '1',
        AUTOMATED_TESTING  => '0',
        %extra,
    );
    return \%env;
}

sub run_cmd_timeout ($cmd, $cwd, $env, $timeout_sec) {
    my $t0 = [gettimeofday];
    pipe(my $out_r, my $out_w) or die "pipe: $!";
    pipe(my $err_r, my $err_w) or die "pipe: $!";

    my $pid = fork();
    die "fork failed: $!" unless defined $pid;
    if ($pid == 0) {
        close $out_r;
        close $err_r;
        setpgid(0, 0);
        open STDOUT, '>&', $out_w or POSIX::_exit(127);
        open STDERR, '>&', $err_w or POSIX::_exit(127);
        chdir $cwd or POSIX::_exit(127);
        %ENV = %$env;
        { no warnings 'exec'; exec { $cmd->[0] } @$cmd; }
        POSIX::_exit(127);
    }

    close $out_w;
    close $err_w;
    setpgid($pid, $pid);

    my $timed_out = 0;
    my $status = 0;
    my $deadline = time() + $timeout_sec;
    while (1) {
        my $res = waitpid($pid, WNOHANG);
        if ($res == $pid) {
            $status = $?;
            last;
        }
        if (time() >= $deadline) {
            $timed_out = 1;
            kill 'TERM', -$pid;
            select(undef, undef, undef, 0.5);
            kill 'KILL', -$pid;
            waitpid($pid, 0);
            $status = $?;
            last;
        }
        select(undef, undef, undef, 0.05);
    }

    local $/;
    my $stdout = <$out_r> // '';
    my $stderr = <$err_r> // '';
    close $out_r;
    close $err_r;

    return {
        exit_code => $timed_out ? -1 : ($status >> 8),
        signal    => $timed_out ? 9  : ($status & 127),
        timed_out => $timed_out,
        elapsed_s => tv_interval($t0),
        stdout    => $stdout,
        stderr    => $stderr,
    };
}

sub copy_tree_clean ($src, $dst) {
    make_path($dst);
    find({
        no_chdir => 1,
        wanted   => sub {
            my $p = $File::Find::name;
            my $rel = File::Spec->abs2rel($p, $src);
            return if $rel eq '.';
            if ($rel =~ m{(?:^|/)(?:\.git|blib|_build|local-[^/]+)(?:/|$)}) {
                $File::Find::prune = 1 if -d $p;
                return;
            }
            if (-f $p && $rel =~ m{^(?:Makefile(?:\.old)?|MYMETA\..*|pm_to_blib(?:\.ts)?)$}) {
                return;
            }
            my $target = File::Spec->catfile($dst, $rel);
            if (-d $p) {
                make_path($target);
            } elsif (-f $p) {
                make_path(dirname($target));
                copy($p, $target) or die "copy $p -> $target: $!";
            }
        },
    }, $src);
}

sub stage_target ($target, $stage_root) {
    if (-d $target) {
        my $abs = abs_path($target);
        my $dst = File::Spec->catdir($stage_root, 'dist');
        make_path($dst);
        if (-d File::Spec->catdir($abs, '.git')) {
            my $cmd = sprintf('git -C %s archive HEAD | tar -xf - -C %s',
                quotemeta($abs), quotemeta($dst));
            if (system($cmd) == 0) {
                return $dst;
            }
        }
        copy_tree_clean($abs, $dst);
        return $dst;
    }
    elsif (-f $target && $target =~ /\.tar\.gz$|\.tgz$/i) {
        my $abs = abs_path($target);
        my $unpacked = File::Spec->catdir($stage_root, 'unpacked');
        make_path($unpacked);
        system('tar', '-xzf', $abs, '-C', $unpacked) == 0
            or die "Failed to extract $abs\n";
        opendir my $dh, $unpacked or die "opendir $unpacked: $!";
        my @dirs = grep { $_ !~ /^\./ && -d File::Spec->catdir($unpacked, $_) } readdir($dh);
        closedir $dh;
        die "Expected 1 top directory in $abs, found " . scalar(@dirs) . "\n" unless @dirs == 1;
        return File::Spec->catdir($unpacked, $dirs[0]);
    }
    elsif ($fetch) {
        my $look = File::Spec->catdir($stage_root, 'look');
        make_path($look);
        my $env = build_clean_env(HOME => $stage_root, TMPDIR => $stage_root);
        my $res = run_cmd_timeout(['cpanm', '--look', $target], $look, $env, 120);
        die "cpanm --look $target failed: $res->{stderr}\n" unless $res->{exit_code} == 0;
        opendir my $dh, $look or die "opendir $look: $!";
        my @dirs = grep { $_ !~ /^\./ && -d File::Spec->catdir($look, $_) } readdir($dh);
        closedir $dh;
        die "No unpacked directory from cpanm --look $target\n" unless @dirs;
        return File::Spec->catdir($look, $dirs[0]);
    }
    die "Unknown target (not a dir/tarball; pass --fetch for CPAN dists): $target\n";
}

sub build_dist ($dist_dir, $home) {
    my $env = build_clean_env(HOME => $home, TMPDIR => $home);
    if (-f File::Spec->catfile($dist_dir, 'Makefile.PL')) {
        my $r1 = run_cmd_timeout([$perl_bin, 'Makefile.PL'], $dist_dir, $env, $timeout);
        return (0, "Makefile.PL failed:\n$r1->{stdout}\n$r1->{stderr}") unless $r1->{exit_code} == 0;
        my $r2 = run_cmd_timeout(['make', '-j4'], $dist_dir, $env, $timeout);
        return (0, "make failed:\n$r2->{stdout}\n$r2->{stderr}") unless $r2->{exit_code} == 0;
        return (1, '');
    }
    elsif (-f File::Spec->catfile($dist_dir, 'Build.PL')) {
        my $r1 = run_cmd_timeout([$perl_bin, 'Build.PL'], $dist_dir, $env, $timeout);
        return (0, "Build.PL failed:\n$r1->{stdout}\n$r1->{stderr}") unless $r1->{exit_code} == 0;
        my $r2 = run_cmd_timeout([$perl_bin, 'Build'], $dist_dir, $env, $timeout);
        return (0, "./Build failed:\n$r2->{stdout}\n$r2->{stderr}") unless $r2->{exit_code} == 0;
        return (1, '');
    }
    return (0, "No Makefile.PL or Build.PL found in $dist_dir");
}

sub collect_tests ($dist_dir, $pat) {
    my $t_dir = File::Spec->catdir($dist_dir, 't');
    return () unless -d $t_dir;
    my @tests;
    find({
        no_chdir => 1,
        wanted   => sub {
            return unless -f $_ && $_ =~ /\.t$/;
            my $rel = File::Spec->abs2rel($_, $dist_dir);
            return if $pat ne '' && index($rel, $pat) < 0;
            push @tests, $rel;
        },
    }, $t_dir);
    return sort @tests;
}

sub aggregate_profile ($prof_dir) {
    my %totals = (
        candidates_registered => 0,
        regions_compiled      => 0,
        regions_rejected      => 0,
        regions_disabled      => 0,
        entry_bailouts        => 0,
        mid_deopts            => 0,
    );
    my %rej_buckets;
    opendir my $dh, $prof_dir or return (\%totals, []);
    while (my $f = readdir($dh)) {
        next unless $f =~ /^jit-\d+\.json$/;
        my $p = File::Spec->catfile($prof_dir, $f);
        open my $fh, '<', $p or next;
        local $/;
        my $raw = <$fh>;
        close $fh;
        my $data = eval { JSON::PP::decode_json($raw) } or next;
        for my $k (keys %totals) {
            $totals{$k} += ($data->{stats}{$k} // 0);
        }
        for my $r (@{ $data->{rejections} // [] }) {
            my $key = join("\0", $r->{stage} // '', $r->{reason} // '', $r->{op} // '');
            if (!$rej_buckets{$key}) {
                $rej_buckets{$key} = {
                    stage  => $r->{stage} // '',
                    reason => $r->{reason} // '',
                    op     => $r->{op} // '',
                    count  => 0,
                    file   => $r->{file} // '',
                    line   => $r->{line} // 0,
                };
            }
            $rej_buckets{$key}{count} += ($r->{count} // 0);
        }
    }
    closedir $dh;
    my @sorted = sort { $b->{count} <=> $a->{count} } values %rej_buckets;
    return (\%totals, \@sorted);
}

my $overall_regressions = 0;
my @all_reports;

for my $target (@ARGV) {
    my $tmp = tempdir('perljit-cpan-XXXXXX', TMPDIR => 1, CLEANUP => 1);
    my $home = File::Spec->catdir($tmp, 'home');
    make_path($home);

    my $dist_dir = eval { stage_target($target, $tmp) };
    if ($@) {
        warn "[ERROR] $target: $@\n";
        $overall_regressions++;
        next;
    }

    my ($ok, $err) = build_dist($dist_dir, $home);
    if (!$ok) {
        warn "[BUILD FAIL] $target: $err\n";
        $overall_regressions++;
        next;
    }

    my @tests = collect_tests($dist_dir, $test_pat);
    my $blib_lib  = File::Spec->catdir($dist_dir, 'blib', 'lib');
    my $blib_arch = File::Spec->catdir($dist_dir, 'blib', 'arch');
    my $jit_lib   = File::Spec->catdir($jit_root, 'blib', 'lib');
    my $jit_arch  = File::Spec->catdir($jit_root, 'blib', 'arch');

    my $prof_dir = File::Spec->catdir($tmp, 'profile');
    make_path($prof_dir) if $profile;

    my ($stock_pass, $stock_fail, $jit_pass, $jit_fail, $regressions) = (0, 0, 0, 0, 0);
    my ($stock_s, $jit_s) = (0.0, 0.0);
    my @reg_details;

    for my $t (@tests) {
        my $s_env = build_clean_env(
            HOME             => $home,
            TMPDIR           => $home,
            PERL5LIB         => "$blib_arch:$blib_lib",
            PERL_JIT_DISABLE => '1',
        );
        my $sr = run_cmd_timeout([$perl_bin, $t], $dist_dir, $s_env, $timeout);
        $stock_s += $sr->{elapsed_s};
        my $s_ok = (!$sr->{timed_out} && $sr->{exit_code} == 0 && $sr->{signal} == 0
                    && $sr->{stderr} !~ $diag_re);
        $s_ok ? $stock_pass++ : $stock_fail++;

        my %j_extra = (
            HOME                 => $home,
            TMPDIR               => $home,
            PERL5LIB             => "$blib_arch:$blib_lib:$jit_arch:$jit_lib",
            PERL5OPT             => '-MPerl::JIT',
            PERL_JIT_THRESHOLD   => "$threshold",
            PERL_JIT_MAX_CODE_MB => '32',
        );
        $j_extra{PERL_JIT_PROFILE_DIR} = $prof_dir if $profile;
        my $j_env = build_clean_env(%j_extra);
        my $jr = run_cmd_timeout([$perl_bin, $t], $dist_dir, $j_env, $timeout);
        $jit_s += $jr->{elapsed_s};
        my $j_ok = (!$jr->{timed_out} && $jr->{exit_code} == 0 && $jr->{signal} == 0
                    && $jr->{stderr} !~ $diag_re);
        $j_ok ? $jit_pass++ : $jit_fail++;

        if ($s_ok && !$j_ok) {
            $regressions++;
            $overall_regressions++;
            push @reg_details, {
                test      => $t,
                exit_code => $jr->{exit_code},
                signal    => $jr->{signal},
                timed_out => $jr->{timed_out},
                stderr    => substr($jr->{stderr}, 0, 500),
            };
        }
    }

    my ($stats, $rejs) = $profile ? aggregate_profile($prof_dir) : (undef, undef);
    printf "=== %s (%d tests) ===\n", basename($target), scalar(@tests);
    printf "  stock: %d pass, %d fail (%.2fs)\n", $stock_pass, $stock_fail, $stock_s;
    printf "  jit:   %d pass, %d fail (%.2fs) | regressions=%d\n",
        $jit_pass, $jit_fail, $jit_s, $regressions;
    for my $rd (@reg_details) {
        printf "  [REGRESSION] %s (exit=%d sig=%d timeout=%d)\n%s\n",
            $rd->{test}, $rd->{exit_code}, $rd->{signal}, $rd->{timed_out}, $rd->{stderr};
    }
    if ($profile && $stats) {
        printf "  profile: cand=%d comp=%d rej=%d dis=%d bail=%d mid=%d\n",
            $stats->{candidates_registered}, $stats->{regions_compiled},
            $stats->{regions_rejected}, $stats->{regions_disabled},
            $stats->{entry_bailouts}, $stats->{mid_deopts};
        my $limit = @$rejs > 15 ? 15 : @$rejs;
        for my $i (0 .. $limit - 1) {
            my $r = $rejs->[$i];
            printf "    %-5d %-10s %-22s op=%-14s %s:%d\n",
                $r->{count}, $r->{stage}, $r->{reason}, ($r->{op} || '-'),
                $r->{file}, $r->{line};
        }
    }

    push @all_reports, {
        target      => $target,
        tests       => scalar(@tests),
        stock_pass  => $stock_pass,
        stock_fail  => $stock_fail,
        stock_s     => $stock_s,
        jit_pass    => $jit_pass,
        jit_fail    => $jit_fail,
        jit_s       => $jit_s,
        regressions => $regressions,
        ($profile ? (profile => { stats => $stats, rejections => $rejs }) : ()),
    };
}

if ($json_out ne '') {
    open my $jfh, '>', $json_out or die "Cannot write $json_out: $!";
    print {$jfh} JSON::PP->new->utf8->canonical->pretty->encode(\@all_reports);
    close $jfh;
}

exit($overall_regressions ? 1 : 0);
