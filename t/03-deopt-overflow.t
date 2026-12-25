use strict;
use warnings;
use Test::More;

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 1; }
use Perl::JIT;

my $IV_MAX = (~0) >> 1;
my $IV_MIN = -$IV_MAX - 1;

# T1.1a: Mid-loop IV_MAX overflow on OPf_STACKED (+=) across 100 iterations
{
    my $stock_sum = $IV_MAX - 5;
    { my $i = 1; while ($i <= 100) { $stock_sum += $i; $i++; } }

    my $before_deopts = Perl::JIT::stats()->{mid_deopts};
    my $sum = $IV_MAX - 5;
    for my $i (1 .. 100) {
        $sum += $i;
    }
    is($sum, $stock_sum, 'T1.1: 100-iter mid-loop IV_MAX overflow (+=) matches stock Perl');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopts,
        'T1.1: (+=) overflow triggered jit_deopt_materialize');
}

# T1.1b: Mid-loop IV_MAX overflow on OPpTARGET_MY ($sum = $sum + $i)
{
    my $stock_sum = $IV_MAX - 5;
    { my $i = 1; while ($i <= 100) { $stock_sum = $stock_sum + $i; $i++; } }

    my $before_deopts = Perl::JIT::stats()->{mid_deopts};
    my $sum = $IV_MAX - 5;
    for my $i (1 .. 100) {
        $sum = $sum + $i;
    }
    is($sum, $stock_sum, 'T1.1: 100-iter mid-loop IV_MAX overflow (OPpTARGET_MY) matches stock Perl');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopts,
        'T1.1: OPpTARGET_MY overflow triggered jit_deopt_materialize');
}

# T1.1c: Mid-loop IV_MIN signed underflow on both += and = +
{
    my $stock_under = $IV_MIN + 5;
    { my $i = -10; while ($i <= -1) { $stock_under += $i; $i++; } }

    my $before_d1 = Perl::JIT::stats()->{mid_deopts};
    my $u1 = $IV_MIN + 5;
    for my $i (-10 .. -1) {
        $u1 += $i;
    }
    is($u1, $stock_under, 'T1.1: mid-loop IV_MIN underflow (+=) matches stock Perl');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_d1,
        'T1.1: IV_MIN underflow (+=) triggered jit_deopt_materialize');

    my $before_d2 = Perl::JIT::stats()->{mid_deopts};
    my $u2 = $IV_MIN + 5;
    for my $i (-10 .. -1) {
        $u2 = $u2 + $i;
    }
    is($u2, $stock_under, 'T1.1: mid-loop IV_MIN underflow (OPpTARGET_MY) matches stock Perl');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_d2,
        'T1.1: IV_MIN underflow (OPpTARGET_MY) triggered jit_deopt_materialize');
}

# T1.1d: Range boundary cases near IV_MAX and IV_MIN
{
    my $c = 0;
    for my $i ($IV_MAX - 2 .. $IV_MAX) {
        $c += 1;
    }
    is($c, 3, 'T1.1: IV_MAX-2 .. IV_MAX executes 3 iterations');

    my $ok1 = eval {
        for my $i ($IV_MIN .. $IV_MIN + 3) {
            my $x = $i;
        }
        1;
    };
    ok(!$ok1, 'T1.1: IV_MIN .. IV_MIN+3 croaks');
    like($@, qr/Range iterator outside integer range/,
        'T1.1: IV_MIN .. IV_MIN+3 croak matches stock Perl');

    my $ok2 = eval {
        for my $i ($IV_MIN + 100 .. $IV_MIN + 103) {
            my $x = $i;
        }
        1;
    };
    ok(!$ok2, 'T1.1: IV_MIN+100 .. IV_MIN+103 croaks');
    like($@, qr/Range iterator outside integer range/,
        'T1.1: IV_MIN+100 .. IV_MIN+103 croak matches stock Perl');

    my $c2 = 0;
    for my $i ($IV_MIN + 2000 .. $IV_MIN + 2003) {
        $c2 += 1;
    }
    is($c2, 4, 'T1.1: IV_MIN+2000 .. IV_MIN+2003 runs 4 iterations cleanly');
}

done_testing();
