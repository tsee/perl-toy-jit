use v5.36;
use strict;
use warnings;

{
    name  => 'a_pattern_a_sum_100k',
    setup => sub { return 100_000; },
    run   => sub ($n) {
        my $sum = 0;
        for my $i (0 .. $n) {
            $sum += $i;
        }
        return $sum;
    },
};
