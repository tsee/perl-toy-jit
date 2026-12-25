use v5.36;
use strict;
use warnings;

{
    name  => 'b_dynamic_key_scan',
    setup => sub {
        my @rows;
        for my $i (1 .. 20_000) {
            if ($i % 5 == 0) {
                push @rows, { other => $i };
            } elsif ($i % 7 == 0) {
                push @rows, { score => undef };
            } else {
                push @rows, { score => ($i % 25) };
            }
        }
        return [\@rows, 'score'];
    },
    run => sub ($arg) {
        my ($rows, $key) = @$arg;
        my $n = 0;
        for my $r (@$rows) {
            $n++ if defined $r->{$key} && $r->{$key} > 10;
        }
        return $n;
    },
};
