#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Digest::SHA qw(sha256_hex);
use Dumbbench;
use Dumbbench::Instance::PerlSub;
use Getopt::Long qw(GetOptions);
use JSON::PP ();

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

my ($median_s, $err_s, $samples_n, $digest, $warnings);
if ($kind eq 'oneshot') {
    # Run Dumbbench with fork isolation BEFORE calling $run->($setup) in parent
    # so each forked child observes uncompiled op_ppaddr on its first invocation.
    my $bench = Dumbbench->new(
        isolation          => 'fork',
        samples            => 10,
        warmup_runs        => 0,
        warmup_seconds     => 0,
        subtract_dry_run   => 0,
        use_xs_loop        => 0,
        estimator          => 'median',
        check_cpu_governor => 0,
        cpu_warnings       => 0,
    );
    my $inst = Dumbbench::Instance::PerlSub->new(
        name => $spec->{name} // $script,
        code => sub { $run->($setup) },
    );
    $inst->batch_fit({ batch_size => 1 });
    $bench->add_instances($inst);
    $bench->run();
    my $res    = $inst->result();
    $median_s  = $res->median();
    my $ci     = $res->ci();
    $err_s     = ($ci && defined $ci->{ci_high} && defined $ci->{ci_low})
               ? (($ci->{ci_high} - $ci->{ci_low}) / (2.0 * 1.96))
               : ($res->raw_error()->[0] // 0.0);
    $samples_n = $res->sample_count();
    $warnings  = $res->warnings();

    my $out = $run->($setup);
    $digest = sha256_hex(defined($out) ? "$out" : '<undef>');
} else {
    # 1. Correctness digest before timing (also primes lazy-compiled JIT regions)
    my $first_out = $run->($setup);
    $digest       = sha256_hex(defined($first_out) ? "$first_out" : '<undef>');

    my $bench = Dumbbench->new(
        target_rel_precision => $rel_prec,
        initial_runs         => $initial_runs,
        estimator            => 'median',
        use_xs_loop          => 1,
        check_cpu_governor   => 0,
        cpu_warnings         => 0,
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
    $median_s  = $res->median();
    my $ci     = $res->ci();
    $err_s     = ($ci && defined $ci->{ci_high} && defined $ci->{ci_low})
               ? (($ci->{ci_high} - $ci->{ci_low}) / (2.0 * 1.96))
               : ($res->raw_error()->[0] // 0.0);
    $samples_n = $res->sample_count();
    $warnings  = $res->warnings();
}

my $jit_stats = (eval { Perl::JIT->can('stats') }) ? Perl::JIT::stats() : undef;

print JSON::PP->new->canonical->encode({
    mode               => $mode,
    output_digest      => $digest,
    median_s           => $median_s,
    err_s              => $err_s,
    samples            => $samples_n,
    max_rss_kb         => read_max_rss_kb(),
    jit_stats          => $jit_stats,
    dumbbench_version  => $Dumbbench::VERSION,
    dumbbench_warnings => $warnings,
});

sub read_max_rss_kb {
    if (-r '/proc/self/status' && open my $fh, '<', '/proc/self/status') {
        while (<$fh>) {
            return int($1) if /^VmHWM:\s+(\d+)\s+kB/;
        }
    }
    return 0;
}
