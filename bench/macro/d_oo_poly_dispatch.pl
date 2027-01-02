use v5.44;
use strict;
use warnings;
use Scalar::Util qw(blessed reftype);

package Bench::Poly::Node {
    sub new ($class, %args) {
        return bless {
            val   => $args{val}   // 0,
            extra => $args{extra} // 0,
            tag   => $args{tag}   // 'a',
        }, $class;
    }
}

package Bench::Poly::Builder {
    sub install_scaled_getter ($pkg, $meth, $key, $mul, $bias) {
        no strict 'refs';
        *{"${pkg}::${meth}"} = sub ($self) {
            return $self->{$key} * $mul + $bias;
        };
    }
}

package Bench::Poly::ItemA {
    our @ISA = ('Bench::Poly::Node');
    Bench::Poly::Builder::install_scaled_getter(__PACKAGE__, 'weight', 'val', 3, 5);
    sub score ($self, $factor) {
        my $w = $self->weight();
        return $w * $factor + $self->{extra};
    }
}

package Bench::Poly::ItemB {
    our @ISA = ('Bench::Poly::Node');
    Bench::Poly::Builder::install_scaled_getter(__PACKAGE__, 'weight', 'extra', 5, 2);
    sub score ($self, $factor) {
        my $w = $self->weight();
        return $w * $factor + $self->{val} * 2;
    }
}

{
    name  => 'd_oo_poly_dispatch',
    setup => sub {
        my @nodes;
        for my $i (1 .. 8_000) {
            my $cls = ($i & 1) ? 'Bench::Poly::ItemA' : 'Bench::Poly::ItemB';
            push @nodes, $cls->new(
                val   => ($i * 7) % 97,
                extra => ($i * 13) % 89,
                tag   => ($i & 1) ? 'a' : 'b',
            );
        }
        return \@nodes;
    },
    run   => sub ($nodes) {
        my $sum = 0;
        for my $n (@$nodes) {
            if ($n isa Bench::Poly::Node && defined(blessed($n)) && reftype($n) eq 'HASH') {
                $sum += $n->score(3);
            }
        }
        return $sum;
    },
};
