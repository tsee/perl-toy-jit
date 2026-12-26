use v5.36;
use strict;
use warnings;

{
    name  => 'c_string_ops',
    setup => sub {
        my @words = map {
            $_ % 3 == 0 ? 'alpha' : ($_ % 3 == 1 ? 'beta_long_token' : 'gamma_key')
        } (0 .. 4_999);
        return \@words;
    },
    run   => sub ($words) {
        my $hits    = 0;
        my $len_sum = 0;
        my $ord_sum = 0;
        for my $w (@$words) {
            $len_sum += length($w);
            $ord_sum += ord($w);
            $hits++ if $w eq 'alpha' || ($w ne 'beta_long_token' && index($w, 'key') >= 0);
        }
        return "$hits:$len_sum:$ord_sum";
    },
};
