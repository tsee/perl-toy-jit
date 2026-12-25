use v5.36;
use strict;
use warnings;

{
    name  => 'a_pattern_c_multi_var',
    setup => sub { return 100_000; },
    run   => sub ($n) {
        my ($a, $b, $c, $d) = (0, 0, 0, 0);
        for (my $i = 0; $i < $n; $i++) {
            $a += $i;
            $b = $b + $i * 2;
            $c -= $i;
            $d = $d + 1;
        }
        return "$a:$b:$c:$d";
    },
};
