use v5.36;
use strict;
use warnings;

package Bench::Record {
    sub new ($class, %args) {
        return bless {
            id     => $args{id}     // 0,
            x      => $args{x}      // 0,
            y      => $args{y}      // 0,
            active => $args{active} // 0,
        }, $class;
    }
    sub x      ($self) { return $self->{x}; }
    sub y      ($self) { return $self->{y}; }
    sub active ($self) { return $self->{active}; }
    sub norm2  ($self) { return $self->{x} * $self->{x} + $self->{y} * $self->{y}; }
}

{
    name  => 'd_hash_oo_pipeline',
    setup => sub { return 5_000; },
    run   => sub ($n) {
        my @objs;
        for my $i (1 .. $n) {
            push @objs, Bench::Record->new(
                id     => $i,
                x      => ($i * 7) % 97,
                y      => ($i * 13) % 89,
                active => ($i % 3 != 0) ? 1 : 0,
            );
        }
        my $sum = 0;
        for my $o (@objs) {
            $sum += $o->norm2() if $o->active();
        }
        return $sum;
    },
};
