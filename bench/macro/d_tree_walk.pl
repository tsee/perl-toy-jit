use v5.36;
use strict;
use warnings;

sub build_tree ($depth, $val) {
    return { val => $val } if $depth <= 0;
    return {
        val   => $val,
        left  => build_tree($depth - 1, ($val * 3 + 1) % 997),
        right => build_tree($depth - 1, ($val * 5 + 2) % 997),
    };
}

sub sum_tree ($node) {
    return 0 unless $node;
    my $acc = $node->{val};
    $acc += sum_tree($node->{left})  if $node->{left};
    $acc += sum_tree($node->{right}) if $node->{right};
    return $acc;
}

{
    name  => 'd_tree_walk',
    setup => sub { return build_tree(12, 1); }, # 8,191 nodes
    run   => sub ($root) {
        return sum_tree($root);
    },
};
