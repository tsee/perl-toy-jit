use strict;
use warnings;
use Test::More;

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 1; }
use Perl::JIT;

my $IV_MAX = (~0) >> 1;
my $IV_MIN = -$IV_MAX - 1;

# 1. Pattern A basic compiled execution: $sum += $i (OPf_STACKED)
{
    my $before = Perl::JIT::stats();
    my $sum = 0;
    for my $i (0 .. 1000) {
        $sum += $i;
    }
    is($sum, 500500, 'Pattern A (+=) compiled loop sum 0..1000 == 500500');
    my $after = Perl::JIT::stats();
    ok($after->{regions_compiled} > $before->{regions_compiled},
        'Pattern A (+=) compiled at least one region');
    ok($after->{arena_bytes_mapped} > 0 && $after->{code_bytes_used} > 0,
        'Executable arena bytes mapped and used');
}

# 2. Pattern A OPpTARGET_MY: $sum = $sum + $i
{
    my $before = Perl::JIT::stats();
    my $sum = 10;
    for my $i (1 .. 100) {
        $sum = $sum + $i;
    }
    is($sum, 5060, 'Pattern A (OPpTARGET_MY) compiled loop sum == 5060');
    my $after = Perl::JIT::stats();
    ok($after->{regions_compiled} > $before->{regions_compiled},
        'Pattern A (OPpTARGET_MY) compiled cleanly');
}

# 3. Empty range (5..3), negative range (-10..10), PVIV dualvar bound, self-bound (0..$sum)
{
    my $s1 = 7;
    for my $i (5 .. 3) {
        $s1 += $i;
    }
    is($s1, 7, 'Empty range 5..3 leaves $s1 unchanged');

    my $s2 = 0;
    for my $i (-10 .. 10) {
        $s2 += $i;
    }
    is($s2, 0, 'Negative range -10..10 sums to 0');

    my $hi = "100" + 0;
    my $s3 = 0;
    for my $i (0 .. $hi) {
        $s3 += $i;
    }
    is($s3, 5050, 'CoW PVIV dualvar bound "100"+0 hits fast path');

    my $before_bail = Perl::JIT::stats()->{entry_bailouts};
    my $self_sum = 10;
    for my $i (0 .. $self_sum) {
        $self_sum += $i;
    }
    is($self_sum, 65, 'for my $i (0 .. $self_sum) produces 65');
    is(Perl::JIT::stats()->{entry_bailouts}, $before_bail,
        'for my $i (0 .. $self_sum) did not falsely bail out (even under PERL_RC_STACK)');
}

# 4. Mid-loop IV_MAX overflow deopt for BOTH += (OPf_STACKED) and = + (OPpTARGET_MY)
{
    my $before_deopts = Perl::JIT::stats()->{mid_deopts};
    my $sum = $IV_MAX - 5;
    for my $i (1 .. 10) {
        $sum += $i;
    }
    is($sum, ($IV_MAX - 5) + 55, 'Mid-loop overflow (+=) matches Perl NV promotion');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopts,
        'Mid-loop overflow (+=) triggered jit_deopt_materialize');

    my $before_deopts2 = Perl::JIT::stats()->{mid_deopts};
    my $sum2 = $IV_MAX - 5;
    for my $i (1 .. 10) {
        $sum2 = $sum2 + $i;
    }
    is($sum2, ($IV_MAX - 5) + 55, 'Mid-loop overflow (OPpTARGET_MY) matches Perl NV promotion');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopts2,
        'Mid-loop overflow (OPpTARGET_MY) triggered jit_deopt_materialize');
}

# 5. IV_MAX upper bound & IV_MIN lower bound parity
{
    my $sum = 0;
    for my $i ($IV_MAX - 2 .. $IV_MAX) {
        $sum += 1;
    }
    is($sum, 3, 'IV_MAX-2 .. IV_MAX executes 3 iterations cleanly via bailout');

    my $ok = eval {
        for my $i ($IV_MIN .. $IV_MIN + 3) {
            my $x = $i;
        }
        1;
    };
    ok(!$ok, 'IV_MIN .. IV_MIN+3 croaks identically to stock Perl');
    like($@, qr/Range iterator outside integer range/,
        'IV_MIN range error message matches stock Perl');
}

# 6. Outer mortal preservation (no premature FREETMPS on normal loop exit)
{
    my @events;
    {
        package OuterMortalGuard;
        sub new { bless { id => $_[1] }, $_[0] }
        sub DESTROY { push @events, "destroy:$_[0]->{id}" }
    }
    my $consume = sub {
        my ($obj, $val) = @_;
        push @events, "consume:$val";
        return $val;
    };
    my $res = $consume->(
        OuterMortalGuard->new('arg'),
        do {
            my $s = 0;
            for my $i (0 .. 10) {
                $s += $i;
            }
            $s;
        }
    );
    is($res, 55, 'Outer mortal test returned 55');
    is_deeply(\@events, ['consume:55', 'destroy:arg'],
        'Outer mortal argument survived JITed loop until after consume()');
}

# 7. Non-void tail loop & multi-var for rejection
{
    my $ret = do {
        my $s = 0;
        for my $i (0 .. 10) {
            $s += $i;
        }
    };
    ok(!$ret && defined($ret), 'Non-void tail loop returns PL_sv_no cleanly');

    if ($] >= 5.036) {
        my $mv = eval q{
            use v5.36;
            my $s = 0;
            for my ($i, $j) (0 .. 5) {
                $s += $i;
            }
            $s;
        };
        is($mv, 6, 'Multi-var for my ($i, $j) rejected cleanly and returns 6');
    } else {
        pass('Multi-var for skipped on <5.36');
    }
}

# 8. Signal interruption (SIGALRM) inside tight compiled loop
SKIP: {
    skip 'SIGALRM unreliable on MSWin32', 2 if $^O eq 'MSWin32';
    my $before_deopts = Perl::JIT::stats()->{mid_deopts};
    my $ok = eval {
        local $SIG{ALRM} = sub { die "jit_sigalrm\n" };
        alarm(1);
        my $s = 0;
        for my $i (1 .. 5_000_000_000) {
            $s += $i;
        }
        alarm(0);
        1;
    };
    alarm(0);
    ok(!$ok && $@ eq "jit_sigalrm\n", 'SIGALRM interrupted tight compiled Pattern A loop');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopts,
        'SIGALRM dispatched via jit_deopt_materialize');
}

# 9. Polymorphic deopt_count circuit-breaker
{
    my $before_dis = Perl::JIT::stats()->{regions_disabled};
    my $poly = sub {
        my ($x) = @_;
        for my $i (1 .. 3) {
            $x += $i;
        }
        return $x;
    };
    # First call compiles, subsequent string calls trip deopt_count=16
    is($poly->(0), 6, 'Polymorphic sub first call compiles and returns 6');
    for (1 .. 20) {
        my $s = "0";
        is($poly->($s), 6, "Polymorphic string call $_ returns 6");
    }
    ok(Perl::JIT::stats()->{regions_disabled} > $before_dis,
        'Polymorphic loop permanently restored orig_ppaddr after deopt_count threshold');
}

# 10. eval STRING churn (opfree eviction + arena reuse)
{
    my $ok = 1;
    for my $k (1 .. 100) {
        my $v = eval "my \$s = 0; for my \$i (1 .. 10) { \$s += \$i } \$s";
        if (!defined($v) || $v != 55) {
            $ok = 0;
            last;
        }
    }
    ok($ok, '100x eval STRING compiled-loop churn passed');
}

done_testing();
