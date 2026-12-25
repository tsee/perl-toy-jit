use v5.36;
use strict;
use warnings;
use integer;

{
    name  => 'a_use_integer_fnv1a',
    setup => sub { return 100_000; },
    run   => sub ($n) {
        my $h = 2166136261;
        for my $i (0 .. $n) {
            $h = ($h * 16777619) + $i;
        }
        return $h;
    },
};
