use v5.36;
use strict;
use warnings;

package Bench::LeafObj {
    sub new ($class, $x, $y, $active) {
        return bless { x => $x, y => $y, active => $active }, $class;
    }
    sub active ($self) { return $self->{active}; }
    sub norm2  ($self) { return $self->{x} * $self->{x} + $self->{y} * $self->{y}; }
}

{
    name  => 'c_leaf_inlining',
    setup => sub {
        my @objs = map {
            Bench::LeafObj->new(($_ * 7) % 97, ($_ * 13) % 89, ($_ % 3 != 0) ? 1 : 0)
        } (1 .. 5_000);
        return \@objs;
    },
    run   => sub ($objs) {
        my $sum = 0;
        for my $o (@$objs) {
            $sum += $o->norm2() if $o->active();
        }
        return $sum;
    },
};
