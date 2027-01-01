#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Getopt::Long qw(GetOptions);
use JSON::PP ();

my $max_regress = 0.03; # 3% regression threshold outside uncertainty
my $tier_filter = 'all';
my @only_ids;
GetOptions(
    'max-regress=f' => \$max_regress,
    'tier=s'        => \$tier_filter,
    'only=s@'       => \@only_ids,
) or die "Usage: $0 [--max-regress 0.03] [--tier A|B|C|D|E|all] [--only ID[,ID]] BASELINE.json CANDIDATE.json\n";

my ($base_file, $cand_file) = @ARGV;
die "Usage: $0 BASELINE.json CANDIDATE.json\n" unless $base_file && $cand_file;

my $base = load_json($base_file);
my $cand = load_json($cand_file);

my %only_set = map { $_ => 1 } map { split /,/, $_ } @only_ids;
my %base_map = map { $_->{id} => $_ } @{ $base->{benchmarks} };
my %tier_ratios;
my $regressions = 0;
my @stat_notes;

say "| Benchmark | Tier | Baseline JIT (ms) | Candidate JIT (ms) | Delta (Cand vs Base) | Comp | Bail/Mid/Cold | Status |";
say "| :--- | :---: | ---: | ---: | ---: | :---: | :---: | :---: |";

for my $c (@{ $cand->{benchmarks} }) {
    my $id = $c->{id};
    next if $tier_filter ne 'all' && lc($c->{tier}) ne lc($tier_filter);
    next if %only_set && !$only_set{$id};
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

    my $bs = $b->{modes}{jit}{jit_stats};
    my $cs = $c->{modes}{jit}{jit_stats};
    my $comp_s = $cs ? sprintf('%d', $cs->{regions_compiled} // 0) : '-';
    my $bmc_s  = $cs ? sprintf('%d/%d/%d',
        $cs->{entry_bailouts} // 0, $cs->{mid_deopts} // 0, $cs->{cold_exits} // 0) : '-';
    if ($bs && $cs) {
        my $bc = $bs->{regions_compiled} // 0;
        my $cc = $cs->{regions_compiled} // 0;
        if ($cc < $bc) {
            push @stat_notes, sprintf("WARN %s: compiled regions dropped (%d -> %d)", $id, $bc, $cc);
        }
        my $bm = $bs->{mid_deopts} // 0;
        my $cm = $cs->{mid_deopts} // 0;
        if ($cm > $bm) {
            push @stat_notes, sprintf("WARN %s: mid_deopts increased (%d -> %d)", $id, $bm, $cm);
        }
        my $bb = $bs->{entry_bailouts} // 0;
        my $cb = $cs->{entry_bailouts} // 0;
        if ($cb > $bb) {
            push @stat_notes, sprintf("WARN %s: entry_bailouts increased (%d -> %d)", $id, $bb, $cb);
        }
    }

    say sprintf("| `%s` | %s | %.3f | %.3f | %.3fx | %s | %s | %s |",
        $id, $c->{tier}, $b_t * 1000, $c_t * 1000, $speedup, $comp_s, $bmc_s, $status);
}

say "";
for my $tier (sort keys %tier_ratios) {
    my @vals = @{ $tier_ratios{$tier} };
    my $log_sum = 0;
    $log_sum += log($_) for @vals;
    my $geomean = exp($log_sum / scalar(@vals));
    say sprintf("- **Tier %s Geomean:** %.3fx (%d benchmarks)", $tier, $geomean, scalar(@vals));
}
if (@stat_notes) {
    say "";
    say "- **JIT Stats Warnings:**";
    say "  - $_" for @stat_notes;
}

exit($regressions ? 1 : 0);

sub load_json {
    my ($path) = @_;
    open my $fh, '<', $path or die "Cannot read $path: $!";
    my $raw = do { local $/; <$fh> };
    close $fh;
    return JSON::PP->new->decode($raw);
}
