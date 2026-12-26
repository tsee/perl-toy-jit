#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Config ();
use Cwd qw(abs_path);
use File::Basename qw(basename dirname);
use File::Copy qw(copy);
use File::Find qw(find);
use File::Path qw(make_path);
use File::Spec;
use File::Temp qw(tempdir tempfile);
use Getopt::Long qw(GetOptions);
use JSON::PP ();
use POSIX qw(:sys_wait_h setpgid);
use Time::HiRes qw(gettimeofday tv_interval);

my $perl_bin    = '/home/steffenm/src/perl5-builds/5.44-thr/bin/perl';
my $jit_root    = File::Spec->rel2abs('.');
my $threshold   = 1;
my $timeout     = 120;
my $profile     = 0;
my $test_pat    = '';
my $fetch       = 0;
my $manifest    = '';
my $cache_dir   = ($ENV{XDG_CACHE_HOME} // "$ENV{HOME}/.cache") . '/perljit-cpan';
my $installdeps = undef;
my $max_tests   = 0;
my $jobs        = 4;
my $json_out    = '';

GetOptions(
    'perl=s'        => \$perl_bin,
    'jit-root=s'    => \$jit_root,
    'threshold=i'   => \$threshold,
    'timeout=i'     => \$timeout,
    'profile!'      => \$profile,
    'test=s'        => \$test_pat,
    'fetch!'        => \$fetch,
    'manifest=s'    => \$manifest,
    'cache-dir=s'   => \$cache_dir,
    'installdeps!'  => \$installdeps,
    'max-tests=i'   => \$max_tests,
    'jobs=i'        => \$jobs,
    'json-out=s'    => \$json_out,
) or die "Usage: $0 [options] [<dir|tarball|dist>...]\n";
$jobs = 1 if $jobs < 1;

$jit_root = File::Spec->rel2abs($jit_root);
die "Perl binary not executable: $perl_bin\n" unless -x $perl_bin;
my $jit_so = File::Spec->catfile($jit_root, 'blib', 'arch', 'auto', 'Perl', 'JIT', 'JIT.so');
die "Built Perl::JIT not found at $jit_so (run make first)\n" unless -f $jit_so;

my @targets;
if ($manifest ne '') {
    open my $mfh, '<', $manifest or die "Cannot read $manifest: $!";
    local $/;
    my $entries = JSON::PP::decode_json(<$mfh>);
    close $mfh;
    for my $e (@$entries) {
        push @targets, {
            target => $e->{name},
            domain => $e->{domain} // '',
            tests  => $e->{tests}  // [],
            fetch  => 1,
        };
    }
    $installdeps //= 1;
}
for my $arg (@ARGV) {
    push @targets, { target => $arg, domain => '', tests => [], fetch => $fetch };
}
$installdeps //= ($fetch ? 1 : 0);
die "Specify --manifest FILE or at least one target.\n" unless @targets;

my $cpanm_cache = File::Spec->catfile($cache_dir, 'cpanm');
sub ensure_cpanm ($cache_dir_path) {
    return $cpanm_cache if -f $cpanm_cache && -s $cpanm_cache > 0;
    make_path($cache_dir_path);
    system('curl', '-fsSL', '--max-time', '30', '-o', $cpanm_cache, 'https://cpanmin.us') == 0
        or die "Failed to download standalone cpanm from https://cpanmin.us\n";
    chmod 0755, $cpanm_cache;
    return $cpanm_cache;
}

my $diag_re = qr/(?:Assertion .* failed|panic:|Attempt to free unreferenced scalar|AddressSanitizer|UndefinedBehaviorSanitizer|Bizarre copy|Segmentation fault)/;

sub build_clean_env (%extra) {
    my @path_dirs = (dirname($perl_bin));
    for my $d ('/usr/local/bin', '/usr/bin', '/bin', '/opt/homebrew/bin') {
        push @path_dirs, $d if -d $d;
    }
    return {
        PATH                => join(':', @path_dirs),
        LC_ALL              => 'C',
        NO_COLOR            => '1',
        PERL_MM_USE_DEFAULT => '1',
        AUTOMATED_TESTING   => '0',
        %extra,
    };
}

sub run_cmd_timeout ($cmd, $cwd, $env, $timeout_sec) {
    my $t0 = [gettimeofday];
    my ($out_fh, undef) = tempfile('pj-out-XXXXXX', TMPDIR => 1, UNLINK => 1);
    my ($err_fh, undef) = tempfile('pj-err-XXXXXX', TMPDIR => 1, UNLINK => 1);

    my $pid = fork();
    die "fork failed: $!" unless defined $pid;
    if ($pid == 0) {
        setpgid(0, 0);
        open STDOUT, '>&', $out_fh or POSIX::_exit(127);
        open STDERR, '>&', $err_fh or POSIX::_exit(127);
        chdir $cwd or POSIX::_exit(127);
        %ENV = %$env;
        { no warnings 'exec'; exec { $cmd->[0] } @$cmd; }
        POSIX::_exit(127);
    }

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

    seek($out_fh, 0, 0);
    seek($err_fh, 0, 0);
    local $/;
    my $stdout = <$out_fh> // '';
    my $stderr = <$err_fh> // '';
    close $out_fh;
    close $err_fh;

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

sub fetch_metacpan_tarball ($dist, $tarball_dir) {
    make_path($tarball_dir);
    my $api = "https://fastapi.metacpan.org/v1/release/$dist";
    open my $cfh, '-|', 'curl', '-fsSL', '--max-time', '30', $api
        or die "curl failed for $dist: $!\n";
    my $body = do { local $/; <$cfh> } // '';
    close $cfh;
    die "MetaCPAN API failed for $dist\n" unless $? == 0 && $body ne '';
    my $meta = JSON::PP::decode_json($body);
    my $url = $meta->{download_url} or die "No download_url for $dist\n";
    my $fname = basename($url);
    my $dest = File::Spec->catfile($tarball_dir, $fname);
    if (!-f $dest || -s $dest == 0) {
        system('curl', '-fsSL', '--max-time', '60', '-o', $dest, $url) == 0
            or die "Download failed for $url\n";
    }
    return $dest;
}

sub unpack_tarball ($tarball, $stage_root) {
    my $unpacked = File::Spec->catdir($stage_root, 'unpacked');
    make_path($unpacked);
    system('tar', '-xzf', $tarball, '-C', $unpacked) == 0
        or die "Failed to extract $tarball\n";
    opendir my $dh, $unpacked or die "opendir $unpacked: $!";
    my @dirs = grep { $_ !~ /^\./ && -d File::Spec->catdir($unpacked, $_) } readdir($dh);
    closedir $dh;
    die "Expected 1 top directory in $tarball, found " . scalar(@dirs) . "\n" unless @dirs == 1;
    return File::Spec->catdir($unpacked, $dirs[0]);
}

sub stage_target ($item, $stage_root, $tarball_dir) {
    my $target = $item->{target};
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
        return unpack_tarball(abs_path($target), $stage_root);
    }
    elsif ($item->{fetch}) {
        my $tb = fetch_metacpan_tarball($target, $tarball_dir);
        return unpack_tarball($tb, $stage_root);
    }
    die "Unknown target (not a dir/tarball; pass --fetch for CPAN dists): $target\n";
}

sub deps_perl5lib ($deps_dir) {
    my $lib  = File::Spec->catdir($deps_dir, 'lib', 'perl5');
    my $arch = File::Spec->catdir($lib, $Config::Config{archname});
    my @p;
    push @p, $arch if -d $arch;
    push @p, $lib  if -d $lib;
    return @p;
}

sub install_dist_deps ($dist_dir, $deps_dir, $home) {
    make_path($deps_dir);
    my $cpanm = ensure_cpanm($cache_dir);
    my $env = build_clean_env(
        HOME        => $home,
        TMPDIR      => $home,
        PERL5LIB    => join(':', deps_perl5lib($deps_dir)),
    );
    my $r = run_cmd_timeout(
        [$perl_bin, $cpanm, '--notest', '--quiet', '--local-lib-contained', $deps_dir, '--installdeps', '.'],
        $dist_dir, $env, 300,
    );
    return ($r->{exit_code} == 0, $r->{stderr});
}

sub build_dist ($dist_dir, $deps_dir, $home) {
    my @dlibs = deps_perl5lib($deps_dir);
    my $env = build_clean_env(
        HOME     => $home,
        TMPDIR   => $home,
        (@dlibs ? (PERL5LIB => join(':', @dlibs)) : ()),
    );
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

sub collect_tests ($dist_dir, $pat, $explicit_tests) {
    if ($explicit_tests && @$explicit_tests) {
        return grep { -f File::Spec->catfile($dist_dir, $_) } @$explicit_tests;
    }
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
    @tests = sort @tests;
    if ($max_tests > 0 && @tests > $max_tests) {
        @tests = @tests[0 .. $max_tests - 1];
    }
    return @tests;
}

sub is_module_file ($f) {
    return 0 if !$f || $f eq '';
    return 0 if $f =~ m{/lib/5\.\d+\.\d+/};
    return 0 if $f =~ m{(?:^|/)(?:Test2|Test|Exporter|Scalar/Util|List/Util|parent|base|constant|strict|warnings|overload|Carp|Encode|File/|JSON/PP|Math/BigInt)};
    return 1 if $f =~ m{(?:^|/)(?:blib/lib|lib|t)/};
    return 0;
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
    my (%all_buckets, %mod_buckets);
    opendir my $dh, $prof_dir or return (\%totals, [], []);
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
            for my $href (\%all_buckets, (is_module_file($r->{file} // '') ? \%mod_buckets : ())) {
                if (!$href->{$key}) {
                    $href->{$key} = {
                        stage  => $r->{stage} // '',
                        reason => $r->{reason} // '',
                        op     => $r->{op} // '',
                        count  => 0,
                        file   => $r->{file} // '',
                        line   => $r->{line} // 0,
                    };
                }
                $href->{$key}{count} += ($r->{count} // 0);
            }
        }
    }
    closedir $dh;
    my @all_sorted = sort { $b->{count} <=> $a->{count} } values %all_buckets;
    my @mod_sorted = sort { $b->{count} <=> $a->{count} } values %mod_buckets;
    return (\%totals, \@all_sorted, \@mod_sorted);
}

my $tarball_dir = File::Spec->catdir($cache_dir, 'tarballs');
my $overall_regressions = 0;
my @all_reports;
my %corpus_mod_rejs;

for my $item (@targets) {
    my $target = $item->{target};
    my $safe_name = basename($target);
    $safe_name =~ s/[^A-Za-z0-9._-]+/_/g;

    my $tmp = tempdir('perljit-cpan-XXXXXX', TMPDIR => 1, CLEANUP => 1);
    my $home = File::Spec->catdir($tmp, 'home');
    make_path($home);
    my $deps_dir = File::Spec->catdir($cache_dir, 'deps', $safe_name);

    my $dist_dir = eval { stage_target($item, $tmp, $tarball_dir) };
    if ($@) {
        warn "[ERROR] $target: $@\n";
        $overall_regressions++;
        next;
    }

    if ($installdeps) {
        my ($dok, $derr) = install_dist_deps($dist_dir, $deps_dir, $home);
        warn "[WARN] installdeps issues for $target:\n$derr\n" unless $dok;
    }

    my ($ok, $err) = build_dist($dist_dir, $deps_dir, $home);
    if (!$ok) {
        warn "[BUILD FAIL] $target: $err\n";
        $overall_regressions++;
        next;
    }

    my @tests = collect_tests($dist_dir, $test_pat, $item->{tests});
    my @dlibs = deps_perl5lib($deps_dir);
    my $blib_lib  = File::Spec->catdir($dist_dir, 'blib', 'lib');
    my $blib_arch = File::Spec->catdir($dist_dir, 'blib', 'arch');
    my $jit_lib   = File::Spec->catdir($jit_root, 'blib', 'lib');
    my $jit_arch  = File::Spec->catdir($jit_root, 'blib', 'arch');

    my $prof_dir = File::Spec->catdir($tmp, 'profile');
    make_path($prof_dir) if $profile;

    my ($stock_pass, $stock_fail, $jit_pass, $jit_fail, $regressions) = (0, 0, 0, 0, 0);
    my ($stock_s, $jit_s) = (0.0, 0.0);
    my @reg_details;
    my $res_dir = File::Spec->catdir($tmp, 'results');
    make_path($res_dir);

    my %active;
    my $idx = 0;
    while ($idx < @tests || %active) {
        while ($idx < @tests && scalar(keys %active) < $jobs) {
            my $cur_idx = $idx++;
            my $t = $tests[$cur_idx];
            my $pid = fork();
            die "fork failed: $!" unless defined $pid;
            if ($pid == 0) {
                my $t_home = File::Spec->catdir($tmp, "home-$cur_idx");
                make_path($t_home);
                my $s_env = build_clean_env(
                    HOME             => $t_home,
                    TMPDIR           => $t_home,
                    PERL5LIB         => join(':', $blib_arch, $blib_lib, @dlibs),
                    PERL_JIT_DISABLE => '1',
                );
                my $sr = run_cmd_timeout([$perl_bin, $t], $dist_dir, $s_env, $timeout);
                my $s_ok = (!$sr->{timed_out} && $sr->{exit_code} == 0 && $sr->{signal} == 0
                            && $sr->{stderr} !~ $diag_re) ? 1 : 0;

                my %j_extra = (
                    HOME                 => $t_home,
                    TMPDIR               => $t_home,
                    PERL5LIB             => join(':', $blib_arch, $blib_lib, @dlibs, $jit_arch, $jit_lib),
                    PERL5OPT             => '-MPerl::JIT',
                    PERL_JIT_THRESHOLD   => "$threshold",
                    PERL_JIT_MAX_CODE_MB => '32',
                );
                $j_extra{PERL_JIT_PROFILE_DIR} = $prof_dir if $profile;
                my $j_env = build_clean_env(%j_extra);
                my $jr = run_cmd_timeout([$perl_bin, $t], $dist_dir, $j_env, $timeout);
                my $j_ok = (!$jr->{timed_out} && $jr->{exit_code} == 0 && $jr->{signal} == 0
                            && $jr->{stderr} !~ $diag_re) ? 1 : 0;

                my $rec = {
                    test      => $t,
                    s_ok      => $s_ok,
                    s_s       => $sr->{elapsed_s},
                    j_ok      => $j_ok,
                    j_s       => $jr->{elapsed_s},
                    exit_code => $jr->{exit_code},
                    signal    => $jr->{signal},
                    timed_out => $jr->{timed_out},
                    stderr    => ($s_ok && !$j_ok) ? substr($jr->{stderr}, 0, 500) : '',
                };
                my $rf = File::Spec->catfile($res_dir, "res-$cur_idx.json");
                open my $rfh, '>', $rf or POSIX::_exit(1);
                print {$rfh} JSON::PP::encode_json($rec);
                close $rfh;
                POSIX::_exit(0);
            }
            $active{$pid} = 1;
        }
        my $done = waitpid(-1, 0);
        delete $active{$done} if $done > 0;
    }

    for my $i (0 .. $#tests) {
        my $rf = File::Spec->catfile($res_dir, "res-$i.json");
        open my $rfh, '<', $rf or next;
        local $/;
        my $rec = JSON::PP::decode_json(<$rfh>);
        close $rfh;
        $stock_s += $rec->{s_s};
        $jit_s   += $rec->{j_s};
        $rec->{s_ok} ? $stock_pass++ : $stock_fail++;
        $rec->{j_ok} ? $jit_pass++   : $jit_fail++;
        if ($rec->{s_ok} && !$rec->{j_ok}) {
            $regressions++;
            $overall_regressions++;
            push @reg_details, {
                test      => $rec->{test},
                exit_code => $rec->{exit_code},
                signal    => $rec->{signal},
                timed_out => $rec->{timed_out},
                stderr    => $rec->{stderr},
            };
        }
    }

    my ($stats, $all_rejs, $mod_rejs) = $profile ? aggregate_profile($prof_dir) : (undef, undef, undef);
    printf "=== %s (%d tests%s) ===\n", basename($target), scalar(@tests),
        ($item->{domain} ? " | $item->{domain}" : '');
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
        my $limit = @$mod_rejs > 12 ? 12 : @$mod_rejs;
        if ($limit > 0) {
            print "  top module-code rejections:\n";
            for my $i (0 .. $limit - 1) {
                my $r = $mod_rejs->[$i];
                printf "    %-5d %-10s %-22s op=%-14s %s:%d\n",
                    $r->{count}, $r->{stage}, $r->{reason}, ($r->{op} || '-'),
                    $r->{file}, $r->{line};
            }
        }
        for my $r (@$mod_rejs) {
            my $key = join("\0", $r->{stage}, $r->{reason}, $r->{op});
            if (!$corpus_mod_rejs{$key}) {
                $corpus_mod_rejs{$key} = { %$r, count => 0 };
            }
            $corpus_mod_rejs{$key}{count} += $r->{count};
        }
    }

    push @all_reports, {
        target      => $target,
        domain      => $item->{domain},
        tests       => scalar(@tests),
        stock_pass  => $stock_pass,
        stock_fail  => $stock_fail,
        stock_s     => $stock_s,
        jit_pass    => $jit_pass,
        jit_fail    => $jit_fail,
        jit_s       => $jit_s,
        regressions => $regressions,
        ($profile ? (profile => { stats => $stats, module_rejections => $mod_rejs, all_rejections => $all_rejs }) : ()),
    };
}

if ($profile && %corpus_mod_rejs) {
    my @top = sort { $b->{count} <=> $a->{count} } values %corpus_mod_rejs;
    my $lim = @top > 20 ? 20 : @top;
    print "\n=== CROSS-CORPUS MODULE-CODE REJECTION LEADERBOARD (TOP $lim) ===\n";
    for my $i (0 .. $lim - 1) {
        my $r = $top[$i];
        printf "  %-6d %-10s %-22s op=%-14s e.g. %s:%d\n",
            $r->{count}, $r->{stage}, $r->{reason}, ($r->{op} || '-'),
            $r->{file}, $r->{line};
    }
}

if ($json_out ne '') {
    open my $jfh, '>', $json_out or die "Cannot write $json_out: $!";
    print {$jfh} JSON::PP->new->utf8->canonical->pretty->encode(\@all_reports);
    close $jfh;
}

exit($overall_regressions ? 1 : 0);
