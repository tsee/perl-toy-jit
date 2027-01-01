use v5.36;
use strict;
use warnings;

package Bench::MooObj {
    sub new {
        my ($class, $x, $y, $name) = @_;
        return bless { x => $x, y => $y, name => $name, score => 0 }, $class;
    }
    sub x {
        if (@_ > 1) {
            $_[0]->{x} = $_[1];
        }
        $_[0]->{x};
    }
    sub y {
        my $self = shift;
        return $self->{y} unless @_;
        $self->{y} = shift;
        return $self;
    }
    sub score {
        my ($self, $v) = @_;
        if (@_ > 1) {
            $self->{score} = $v;
            return $self;
        }
        return $self->{score};
    }
    sub prefix {
        my $self = shift;
        return lc(substr($self->{name}, 0, 4));
    }
}

sub find_threshold ($objs, $target) {
    for my $o (@$objs) {
        if ($o->{score} >= $target) {
            return $o->{score};
        }
    }
    return -1;
}

{
    name  => 'c_oo_accessors',
    setup => sub {
        my @objs = map {
            Bench::MooObj->new($_ % 17, ($_ * 3) % 19, "ITEM_$_")
        } 1 .. 250;
        return \@objs;
    },
    run => sub ($objs) {
        my $acc = 0;
        my $hits = 0;
        for (my $r = 0; $r < 40; $r++) {
            for my $o (@$objs) {
                my $nx = $o->x + 1;
                $o->x($nx);
                my $ny = $o->y + 2;
                $o->y($ny);
                $o->score($nx + $ny);
                $acc += $o->score;
                $hits++ if $o->prefix eq 'item';
            }
            $acc += find_threshold($objs, 100);
        }
        return $acc + $hits;
    },
};
