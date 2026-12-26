#!/usr/bin/env perl
use strict;
use warnings;

my $iters = $ENV{PERL_JIT_BENCH_ITERS} // 50;
my @words = map { $_ % 3 == 0 ? 'alpha' : ($_ % 3 == 1 ? 'beta_long_token' : 'gamma_key') } (0..399);

sub run_kernel {
    my $hits = 0;
    my $len_sum = 0;
    my $ord_sum = 0;
    for my $rep (1..$iters) {
        for my $w (@words) {
            $len_sum += length($w);
            $ord_sum += ord($w);
            $hits++ if $w eq 'alpha' || ($w ne 'beta_long_token' && index($w, 'key') >= 0);
        }
    }
    return "$hits:$len_sum:$ord_sum";
}

print run_kernel(), "\n";
