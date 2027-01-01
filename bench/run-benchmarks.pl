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

my $repo_root    = File::Spec->rel2abs(File::Spec->catdir(dirname($0), File::Spec->updir()));
my $default_perl = File::Spec->catfile($repo_root, File::Spec->updir(),
                                       'perl5-builds', '5.44-thr', 'bin', 'perl');
my $perl_bin     = (-x $default_perl) ? $default_perl : $^X;
my $local_lib    = '';
my $tier_filter  = 'all';
my @only_ids;
my $match_re     = '';
my $quick        = 0;
my $threshold    = 50;
my $ab_blocks    = 3;
my $rel_prec     = 0.01;
my $initial_runs = 20;
my $json_out     = '';
my $raw_json     = 0;
my $compare_base = '';
my $modes_str    = 'stock,jit';
my $pin_cpu      = ($^O eq 'linux' && grep { -x "$_/taskset" } split(/:/, $ENV{PATH} // '')) ? 0 : -1;

GetOptions(
    'perl=s'         => \$perl_bin,
    'local-lib=s'    => \$local_lib,
    'tier=s'         => \$tier_filter,
    'only=s@'        => \@only_ids,
    'match=s'        => \$match_re,
    'quick!'         => \$quick,
    'threshold=i'    => \$threshold,
    'ab-blocks=i'    => \$ab_blocks,
    'rel-prec=f'     => \$rel_prec,
    'initial-runs=i' => \$initial_runs,
    'modes=s'        => \$modes_str,
    'pin-cpu=i'      => \$pin_cpu,
    'json-out=s'     => \$json_out,
    'json!'          => \$raw_json,
    'compare=s'      => \$compare_base,
) or die "Usage: $0 [--perl BIN] [--tier A|B|C|D|E|all] [--only ID[,ID]] [--match RE] [--quick] [--threshold N] [--ab-blocks N] [--pin-cpu N] [--json-out FILE] [--json] [--compare BASE.json]\n";

if ($quick) {
    $ab_blocks    = 1 if $ab_blocks == 3;
    $rel_prec     = 0.03 if $rel_prec == 0.01;
    $initial_runs = 5 if $initial_runs == 20;
}

die "Perl binary not executable: $perl_bin\n" unless -x $perl_bin;

if ($local_lib) {
    my $ll = File::Spec->catdir($local_lib, 'lib', 'perl5');
    unshift @INC, $ll if -d $ll;
}
require Dumbbench;
require Dumbbench::Instance::Cmd;

my @modes = split /,/, $modes_str;
my $manifest_path = File::Spec->catfile($repo_root, 'bench', 'suite-manifest.json');
die "Missing benchmark manifest: $manifest_path\n" unless -f $manifest_path;

open my $mfh, '<', $manifest_path or die "Cannot read $manifest_path: $!";
my $manifest_raw = do { local $/; <$mfh> };
close $mfh;
my $suite = JSON::PP->new->decode($manifest_raw);

my %only_set = map { $_ => 1 } map { split /,/, $_ } @only_ids;
my @selected = grep {
    my $ok = ($tier_filter eq 'all' || lc($_->{tier}) eq lc($tier_filter));
    $ok &&= $only_set{$_->{id}} if %only_set;
    $ok &&= ($_->{id} =~ /$match_re/i) if $match_re ne '';
    $ok;
} @$suite;
die "No benchmarks matched filters (--tier $tier_filter)\n" unless @selected;

my $tmp_home = tempdir('perljit-bench-XXXXXX', TMPDIR => 1, CLEANUP => 1);
my $meta     = collect_metadata($perl_bin, $repo_root);
my %by_id;

# Interleaved A/B blocks neutralize thermal drift & background load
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
}

if ($raw_json) {
    print $json;
} else {
    say sprintf("%-28s %4s %9s %9s %8s  %s",
        'Benchmark', 'Tier', 'Stock(ms)', 'JIT(ms)', 'Speedup', 'comp/rej/bail/mid/cold  RSS(MB)');
    say '-' x 96;
    for my $item (@report_items) {
        my $st_ms = defined($item->{modes}{stock}) ? sprintf('%.3f', $item->{modes}{stock}{median_s} * 1000) : '-';
        my $jt_ms = defined($item->{modes}{jit})   ? sprintf('%.3f', $item->{modes}{jit}{median_s} * 1000)   : '-';
        my $sp    = $item->{speedup} ? sprintf('%.2fx', $item->{speedup}{ratio}) : '-';
        my $js    = $item->{modes}{jit} ? $item->{modes}{jit}{jit_stats} : undef;
        my $stats_s = $js
            ? sprintf('%d/%d/%d/%d/%d',
                $js->{regions_compiled} // 0, $js->{regions_rejected} // 0,
                $js->{entry_bailouts} // 0, $js->{mid_deopts} // 0, $js->{cold_exits} // 0)
            : '-';
        my $rss_s = ($item->{modes}{jit} && ($item->{modes}{jit}{max_rss_kb} // 0) > 0)
            ? sprintf('%.1f', $item->{modes}{jit}{max_rss_kb} / 1024)
            : '-';
        say sprintf("%-28s %4s %9s %9s %8s  %-22s  %s",
            $item->{id}, $item->{tier}, $st_ms, $jt_ms, $sp, $stats_s, $rss_s);
    }
    say "Saved JSON: $json_out" if $json_out;
}

if ($compare_base ne '') {
    my $cand_path = $json_out;
    if (!$cand_path) {
        $cand_path = File::Spec->catfile($tmp_home, 'cand.json');
        open my $cfh, '>', $cand_path or die "Cannot write $cand_path: $!";
        print {$cfh} $json;
        close $cfh;
    }
    say "";
    my $cmp_script = File::Spec->catfile($repo_root, 'bench', 'compare-results.pl');
    system($perl_bin, $cmp_script, $compare_base, $cand_path);
}

sub build_clean_env {
    my (%args) = @_;
    my $perl = $args{perl_bin};
    my @path_dirs = (dirname($perl), '/usr/bin', '/bin');
    for my $extra ('/usr/local/bin', '/opt/homebrew/bin') {
        push @path_dirs, $extra if -d $extra;
    }
    return (
        PATH                 => join(':', @path_dirs),
        HOME                 => $args{tmp_home},
        TMPDIR               => $args{tmp_home},
        LC_ALL               => 'C',
        NO_COLOR             => '1',
        PERL_HASH_SEED       => '0',
        PERL_PERTURB_KEYS    => '0',
        PERL_JIT_MAX_CODE_MB => '32',
        PERL_JIT_DISABLE     => ($args{mode} eq 'stock' ? '1' : '0'),
        PERL_JIT_THRESHOLD   => ($args{mode} eq 'jit_eager' ? '1' : "$args{threshold}"),
    );
}

sub run_single_child {
    my (%args) = @_;
    my $perl  = $args{perl_bin};
    my $bench = $args{bench};
    my $mode  = $args{mode};
    my %env   = build_clean_env(%args);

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
    unshift @cmd, ('taskset', '-c', "$args{pin_cpu}")
        if defined($args{pin_cpu}) && $args{pin_cpu} >= 0;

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
    my $raw = do { local $/; <$rfh> };
    close $rfh;
    unlink $out_file, $err_file;
    return JSON::PP->new->decode($raw);
}

sub run_startup_child {
    my (%args) = @_;
    my $perl   = $args{perl_bin};
    my $mode   = $args{mode};
    my %env    = build_clean_env(%args);

    my $blib_l = File::Spec->catdir($args{repo_root}, 'blib', 'lib');
    my $blib_a = File::Spec->catdir($args{repo_root}, 'blib', 'arch');
    my @cmd    = ($perl, "-I$blib_l", "-I$blib_a");
    push @cmd, '-MPerl::JIT' if $mode ne 'stock';
    push @cmd, '-e', '1';
    unshift @cmd, ('taskset', '-c', "$args{pin_cpu}")
        if defined($args{pin_cpu}) && $args{pin_cpu} >= 0;

    local %ENV = %env;
    my $bench = Dumbbench->new(
        samples            => 15,
        warmup_runs        => 1,
        warmup_seconds     => 0,
        subtract_dry_run   => 0,
        estimator          => 'median',
        check_cpu_governor => 0,
        cpu_warnings       => 0,
    );
    $bench->add_instances(
        Dumbbench::Instance::Cmd->new(
            name    => "startup-$mode",
            command => \@cmd,
        )
    );
    $bench->run();
    my ($inst) = $bench->instances();
    my $res    = $inst->result();
    my $med    = $res->median();
    my $ci     = $res->ci();
    my $err_s  = ($ci && defined $ci->{ci_high} && defined $ci->{ci_low})
               ? (($ci->{ci_high} - $ci->{ci_low}) / (2.0 * 1.96))
               : ($res->raw_error()->[0] // 0.0);
    return {
        mode          => $mode,
        output_digest => 'startup-ok',
        median_s      => $med,
        err_s         => $err_s,
        samples       => $res->sample_count(),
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
