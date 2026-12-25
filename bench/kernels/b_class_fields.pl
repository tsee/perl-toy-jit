use v5.44;
use strict;
use warnings;
use feature 'class';
no warnings 'experimental::class';

class Bench::VecObj {
    field $x   :param = 1.25;
    field $y   :param = 2.5;
    field $acc :param :reader = 0.0;

    method accumulate ($n) {
        $acc = 0.0;
        for my $i (1 .. $n) {
            $acc += $x * $i + $y;
        }
        return $acc;
    }
}

{
    name  => 'b_class_pvobj_fields',
    setup => sub {
        return [Bench::VecObj->new(x => 1.25, y => 2.5), 50_000];
    },
    run => sub ($arg) {
        my ($obj, $n) = @$arg;
        return sprintf('%.6f', $obj->accumulate($n));
    },
};
