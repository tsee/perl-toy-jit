use v5.36;
use strict;
use warnings;

my $IV_MAX = (~0) >> 1;

{
    name  => 'a_deopt_late_overflow',
    setup => sub { return 100_000; },
    run   => sub ($n) {
        my $s = $IV_MAX - 4_990_050_000;
        for my $i (0 .. $n) {
            $s += $i;
        }
        return $s;
    },
};
