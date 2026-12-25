#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Digest::SHA qw(sha256_hex);
use Getopt::Long qw(GetOptions);
use JSON::PP ();
use Time::HiRes ();

my ($script, $mode, $kind, $rel_prec, $initial_runs);
GetOptions(
    'script=s'       => \$script,
    'mode=s'         => \$mode,
    'kind=s'         => \$kind,
    'rel-prec=f'     => \$rel_prec,
    'initial-runs=i' => \$initial_runs,
) or die "Invalid worker arguments\n";

my $HAS_MONO = eval { defined(&Time::HiRes::CLOCK_MONOTONIC) && Time::HiRes::clock_gettime(Time::HiRes::CLOCK_MONOTONIC()); 1 } ? 1 : 0;
sub now_mono {
    return $HAS_MONO
        ? Time::HiRes::clock_gettime(Time::HiRes::CLOCK_MONOTONIC())
        : Time::HiRes::time();
}

my $spec = do $script;
die "Failed to load benchmark $script: " . ($@ || $!) unless ref($spec) eq 'HASH';

my $setup = $spec->{setup} ? $spec->{setup}->() : undef;
my $run   = $spec->{run}   or die "$script missing run coderef\n";

my ($median_s, $err_s, $samples_n, $digest);
if ($kind eq 'oneshot') {
    my $t0  = now_mono();
    my $out = $run->($setup);
    $median_s  = now_mono() - $t0;
    $err_s     = 0.0;
    $samples_n = 1;
    $digest    = sha256_hex(defined($out) ? "$out" : '<undef>');
} else {
    # 1. Correctness digest before timing (also primes lazy-compiled JIT regions)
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
        # Zero-dependency fallback with adaptive batching for sub-ms JIT kernels
        $run->($setup) for 1 .. 5;

        my $iters = 1;
        my $probe_t0 = now_mono();
        $run->($setup);
        my $probe_dt = now_mono() - $probe_t0;
        if ($probe_dt < 0.0005) {
            my $batch = 10;
            while ($batch < 10_000) {
                my $bt0 = now_mono();
                $run->($setup) for 1 .. $batch;
                my $bdt = now_mono() - $bt0;
                if ($bdt >= 0.001) {
                    $iters = $batch;
                    last;
                }
                $batch *= 5;
            }
            $iters = ($batch > 10_000 ? 10_000 : $batch) if $iters == 1;
        }

        my @t;
        for (1 .. $initial_runs) {
            my $t0 = now_mono();
            if ($iters == 1) {
                $run->($setup);
            } else {
                $run->($setup) for 1 .. $iters;
            }
            push @t, (now_mono() - $t0) / $iters;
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
