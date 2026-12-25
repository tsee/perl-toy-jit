use v5.36;
use strict;
use warnings;

{
    name  => 'b_hash_oo_norm2',
    setup => sub {
        my @objs;
        for my $i (1 .. 10_000) {
            push @objs, bless {
                x      => ($i * 0.125),
                y      => (($i % 97) * 0.25),
                active => ($i % 5 != 0) ? 1 : 0,
            }, 'Bench::Pt';
        }
        return \@objs;
    },
    run => sub ($objs) {
        my $s = 0.0;
        for my $o (@$objs) {
            next unless $o->{active};
            $s += $o->{x} * $o->{x} + $o->{y} * $o->{y};
        }
        return sprintf('%.6f', $s);
    },
};
