use v5.36;
use strict;
use warnings;
use Test::More;
use feature 'class';
no warnings 'experimental::class';

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} //= 1;
}

use Perl::JIT;

ok(Perl::JIT::abi_ok(), 'Perl::JIT ABI ok');

# 1. Direct OP_MULTIPARAM pure-leaf sub inlining (IV + NV)
{
    sub m3_add2 ($a, $b) { return $a + $b; }
    sub m3_fma  ($a, $b, $c) { return $a * $b + $c; }

    my $run_direct = sub ($n) {
        my $s = 0;
        for my $i (1 .. $n) {
            $s += m3_add2($i, 3);
        }
        return $s;
    };
    my $run_fp = sub ($n) {
        my $s = 0.0;
        for my $i (1 .. $n) {
            $s = m3_fma($i, 0.5, $s);
        }
        return $s;
    };

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($run_direct->(100), 5350, 'Direct OP_MULTIPARAM leaf sub matches Perl');
    is($run_fp->(100), 2525.0, 'Direct OP_MULTIPARAM FP leaf sub matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 2, 'Both direct-call loops compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'Direct-call inlining had 0 mid_deopts');

    # Dynamic redefinition invalidation check
    {
        no warnings 'redefine';
        *m3_add2 = sub ($a, $b) { return $a + $b * 10; };
    }
    is($run_direct->(10), 55 + 300, 'Redefined direct sub caught by preheader guard');
}

# 2. Blessed-hash OO getter + method inlining + polymorphic deopt + @ISA invalidation
{
    package M3HashBase {
        sub new ($class, $x, $y, $active) {
            return bless { x => $x, y => $y, active => $active }, $class;
        }
        sub active ($self) { return $self->{active}; }
        sub norm2  ($self) { return $self->{x} * $self->{x} + $self->{y} * $self->{y}; }
    }
    package M3HashSub {
        our @ISA = ('M3HashBase');
        sub norm2 ($self) { return $self->{x} + $self->{y}; }
    }

    my @objs = map { M3HashBase->new($_ % 7, $_ % 5, $_ % 2) } (1 .. 20);
    my $oo_loop = sub ($arr) {
        my $s = 0;
        for my $o (@$arr) {
            $s += $o->norm2() if $o->active();
        }
        return $s;
    };

    my $expected = 0;
    for my $o (@objs) { $expected += $o->norm2() if $o->active(); }
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($oo_loop->(\@objs), $expected, 'Blessed-hash OO method inlining matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'Blessed-hash OO loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'Blessed-hash OO inlining had 0 mid_deopts');

    # Polymorphic subclass in array triggers JIR_GUARD_OBJ_STASH deopt cleanly
    my @mixed = (@objs, M3HashSub->new(10, 20, 1));
    is($oo_loop->(\@mixed), $expected + 30, 'Polymorphic subclass element deopts cleanly');
    ok(Perl::JIT::stats()->{mid_deopts} > $m0, 'Polymorphic element triggered mid_deopt');

    # Method redefinition caught by preheader pkg_gen/sub_gen guard
    {
        no warnings 'redefine';
        *M3HashBase::norm2 = sub ($self) { return 1; };
    }
    is($oo_loop->(\@objs), 10, 'Redefined method caught by preheader generation guard');
}

# 3. feature 'class' (SVt_PVOBJ) getter & method inlining
{
    class M3Point {
        field $x :param;
        field $y :param;
        method x () { return $x; }
        method norm2 () { return $x * $x + $y * $y; }
    }

    my @pts = map { M3Point->new(x => $_, y => $_ + 1) } (1 .. 10);
    my $cls_loop = sub ($arr) {
        my $s = 0;
        for my $p (@$arr) {
            $s += $p->norm2() if $p->x() > 0;
        }
        return $s;
    };

    my $exp = 0;
    for my $p (@pts) { $exp += $p->norm2() if $p->x() > 0; }
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($cls_loop->(\@pts), $exp, 'feature class method inlining matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'feature class loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'feature class inlining had 0 mid_deopts');
}

# 4. Mid-callee I64 overflow deopts cleanly back to caller OP_PUSHMARK
{
    sub m3_mul2 ($x, $y) { return $x * $y; }
    my $ovf_loop = sub ($arr) {
        my $s = 0;
        for my $v (@$arr) {
            $s += m3_mul2($v, 2);
        }
        return $s;
    };
    my @vals = (10, 20, (1 << 62) + 1);
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($ovf_loop->(\@vals), 60 + ((1 << 62) + 1) * 2,
       'I64 overflow inside inlined callee promotes cleanly without double-execution');
    ok(Perl::JIT::stats()->{mid_deopts} > $m0, 'Inlined callee overflow triggered mid_deopt');
}

done_testing();
