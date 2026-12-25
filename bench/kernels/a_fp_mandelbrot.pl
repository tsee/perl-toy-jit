use v5.36;
use strict;
use warnings;

{
    name  => 'a_fp_horner_mandelbrot',
    setup => sub { return 200; },
    run   => sub ($outer) {
        my $total = 0;
        for my $k (1 .. $outer) {
            my ($zr, $zi, $cr, $ci, $iter, $max) =
                (0.0, 0.0, -0.75 + $k * 0.001, 0.1, 0, 500);
            while ($iter < $max && ($zr * $zr + $zi * $zi) <= 4.0) {
                my $nz = $zr * $zr - $zi * $zi + $cr;
                $zi = 2.0 * $zr * $zi + $ci;
                $zr = $nz;
                $iter++;
            }
            $total += $iter;
        }
        return $total;
    },
};
