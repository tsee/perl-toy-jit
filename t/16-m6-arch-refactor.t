use strict;
use warnings;
use v5.44;
use Test::More;

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} = 1;
}

use Perl::JIT;

# 1. Single-latch canonicalization: while loops with multiple `next` backedges
{
    my $while_multi_next = sub ($n) {
        my ($i, $sum) = (0, 0);
        while ($i < $n) {
            $i += 1;
            if ($i == 3) {
                next;
            }
            if ($i == 7) {
                $sum += 100;
                next;
            }
            if ($i > 12) {
                $sum += 1;
                next;
            }
            $sum += $i;
        }
        return $sum;
    };

    my ($ei, $exp) = (0, 0);
    while ($ei < 20) {
        $ei += 1;
        if ($ei == 3) { next; }
        if ($ei == 7) { $exp += 100; next; }
        if ($ei > 12) { $exp += 1; next; }
        $exp += $ei;
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($while_multi_next->(20), $exp, 'while loop with 3 next statements matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'Multi-next while loop compiled via latch_bb');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'Multi-next while loop had 0 mid_deopts');

    # Trailing `if` at end of while loop (conditional branch targeting cond_start)
    my $while_trailing_if = sub ($n) {
        my ($i, $evens) = (0, 0);
        while ($i < $n) {
            $i += 1;
            next if $i == 5;
            if ($i > 2) {
                $evens += $i;
            }
        }
        return $evens;
    };
    my ($ti, $texp) = (0, 0);
    while ($ti < 15) {
        $ti += 1;
        next if $ti == 5;
        if ($ti > 2) { $texp += $ti; }
    }
    my $c1 = Perl::JIT::stats()->{regions_compiled};
    my $m1 = Perl::JIT::stats()->{mid_deopts};
    is($while_trailing_if->(15), $texp, 'while loop with next + trailing if matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c1, 1, 'while loop with next + trailing if compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m1, 'while loop with next + trailing if had 0 mid_deopts');
}

done_testing();
