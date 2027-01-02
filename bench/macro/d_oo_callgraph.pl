use v5.44;
use strict;
use warnings;

# Tier D: Standalone OO method call graph driven from interpreted Perl (map).
# Models request/event handlers where no single outer loop is JITtable,
# exercising M20 top-level entersub stateful sub-JIT + internal method PICs.

package Bench::CallGraph::Pricing {
    sub new ($class, $rate, $fee, $cap) {
        return bless { rate => $rate, fee => $fee, cap => $cap, calls => 0 }, $class;
    }
    sub base_amount ($self, $qty) {
        my $raw = $qty * $self->{rate};
        return ($raw > $self->{cap}) ? $self->{cap} : $raw;
    }
    sub apply_discount ($self, $amt, $tier) {
        my $disc = ($tier > 1) ? $tier * $self->{rate} : 0;
        return $amt - $disc;
    }
    sub compute ($self, $qty, $tier) {
        my $base = $self->base_amount($qty);
        my $net  = $self->apply_discount($base, $tier);
        my $tot  = $net + $self->{fee};
        $self->{calls} = $self->{calls} + 1;
        return $tot;
    }
}

package Bench::CallGraph::BulkPricing {
    our @ISA = ('Bench::CallGraph::Pricing');
    sub apply_discount ($self, $amt, $tier) {
        my $disc = ($tier > 0) ? $tier * 7 + $self->{fee} : 0;
        return $amt - $disc;
    }
}

{
    name  => 'd_oo_callgraph',
    setup => sub {
        my $p1 = Bench::CallGraph::Pricing->new(17, 5, 5000);
        my $p2 = Bench::CallGraph::BulkPricing->new(13, 3, 4000);
        my @reqs;
        for my $i (1 .. 6_000) {
            push @reqs, [
                ($i & 1) ? $p1 : $p2,
                ($i % 40) + 1,
                ($i % 3),
            ];
        }
        return \@reqs;
    },
    run   => sub ($reqs) {
        # Driven via map (interpreted outer driver) so every top-level call
        # enters compute() via Perl's pp_entersub -> M20 standalone sub-JIT.
        my $total = 0;
        my @vals = map { $_->[0]->compute($_->[1], $_->[2]) } @$reqs;
        $total += $_ for @vals;
        return $total;
    },
};
