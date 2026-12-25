use v5.36;
use strict;
use warnings;

{
    name  => 'b_array_2d_matmul',
    setup => sub {
        my $n = 48;
        my (@a, @b);
        for my $i (0 .. $n - 1) {
            my (@ra, @rb);
            for my $j (0 .. $n - 1) {
                push @ra, (($i * 7 + $j * 3) % 19) * 0.5;
                push @rb, (($i * 5 + $j * 11) % 23) * 0.25;
            }
            push @a, \@ra;
            push @b, \@rb;
        }
        return [\@a, \@b, $n];
    },
    run => sub ($arg) {
        my ($a, $b, $n) = @$arg;
        my $total = 0.0;
        for (my $i = 0; $i < $n; $i++) {
            for (my $j = 0; $j < $n; $j++) {
                my $sum = 0.0;
                for (my $k = 0; $k < $n; $k++) {
                    $sum += $a->[$i][$k] * $b->[$k][$j];
                }
                $total += $sum;
            }
        }
        return sprintf('%.6f', $total);
    },
};
