use v5.44;
use strict;
use warnings;
use feature 'class';
no warnings 'experimental::class';
use Test::More;
use Time::HiRes qw(ualarm);

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 1; }
use Perl::JIT;

class PointObj {
    field $x :param :reader = 0.0;
    field $y :param :reader = 0.0;
    field $count :param :reader = 0;

    ADJUST {
        $count += 0;
    }

    method sum_weighted ($n) {
        my $s = 0.0;
        for my $i (1 .. $n) {
            $s += $x * $i + $y;
        }
        return $s;
    }

    method bump_count ($n) {
        for my $i (1 .. $n) {
            $count += 1;
        }
        return $self->check_count();
    }

    method check_count () {
        return $count;
    }

    method bump_with_signal ($n) {
        for my $i (1 .. $n) {
            $count += 1;
        }
        return $count;
    }

    method aliased_bump ($n) {
        my $alias = \$count;
        for my $i (1 .. $n) {
            $count += 1;
        }
        return $$alias;
    }
}

package TrackDestroy {
    our $DESTROY_COUNT = 0;
    sub new ($class, $x) { return bless { x => $x }, $class; }
    sub DESTROY { $DESTROY_COUNT++; }
}

# 1. Read-only SVt_PVOBJ fields + ADJUST OPpINITFIELDS safety
{
    my $p = PointObj->new(x => 2.5, y => 1.5, count => 10);
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $d0 = Perl::JIT::stats()->{mid_deopts};
    my $res = $p->sum_weighted(100);
    is($res, 2.5 * 5050 + 1.5 * 100, 'feature class read-only fields match stock Perl');
    ok(Perl::JIT::stats()->{regions_compiled} > $c0, 'feature class read-only loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $d0, 'feature class read-only loop had zero mid_deopts');
}

# 2. T2.1: Read-write PAD_IS_OBJECT_FIELD exit flush, signal flush, and alias bailout
{
    my $p = PointObj->new(x => 1.0, y => 2.0, count => 5);
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $bail_rw0 = Perl::JIT::stats()->{entry_bailouts};
    my $got = $p->bump_count(20);
    is($got, 25, 'PAD_IS_OBJECT_FIELD flushed before $self->check_count()');
    is($p->count(), 25, 'Object field reflects accumulated count');
    ok(Perl::JIT::stats()->{regions_compiled} > $c0, 'feature class read-write loop compiled');
    is(Perl::JIT::stats()->{entry_bailouts}, $bail_rw0,
       'feature class read-write loop had zero entry_bailouts');

    # Warm up bump_with_signal before arming ualarm so JIT compilation time
    # (especially under ASan + DEBUGGING) cannot consume the alarm window.
    for (1 .. 60) {
        PointObj->new(count => 0)->bump_with_signal(2);
    }

    my $sig_n = $ENV{PERL_VALGRIND} ? 4_000_000 : 40_000_000;
    my $alarm_us = $ENV{PERL_VALGRIND} ? 5_000 : 2_000;
    my $p_sig;
    my $seen_in_sig = -1;
    my $fin = 0;
    my $d_sig0 = Perl::JIT::stats()->{mid_deopts};
    for my $attempt (1 .. 4) {
        $p_sig = PointObj->new(count => 0);
        $seen_in_sig = -1;
        my $rearms = 0;
        local $SIG{ALRM} = sub {
            $seen_in_sig = $p_sig->check_count();
            ualarm($alarm_us) if $seen_in_sig == 0 && ++$rearms <= 5;
        };
        ualarm($alarm_us);
        $fin = $p_sig->bump_with_signal($sig_n);
        ualarm(0);
        last if $seen_in_sig > 0;
        $sig_n *= 2;
    }
    is($fin, $sig_n, 'feature class signal deopt completed exact count');
    ok($seen_in_sig > 0 && $seen_in_sig <= $sig_n,
       "Signal handler observed flushed object field ($seen_in_sig)");
    ok(Perl::JIT::stats()->{mid_deopts} > $d_sig0,
       'feature class signal interrupted via mid_deopts');

    my $p_alias = PointObj->new(count => 3);
    my $bail0 = Perl::JIT::stats()->{entry_bailouts};
    is($p_alias->aliased_bump(7), 10,
       'Aliased object field (\\$count) bails out and preserves alias semantics');
    ok(Perl::JIT::stats()->{entry_bailouts} > $bail0,
       'Aliased object field triggered entry_bailouts');
}

# 3. T2.2: PERL_RC_STACK DESTROY ordering + eval unwind inside Pattern B
{
    $TrackDestroy::DESTROY_COUNT = 0;
    {
        my @objs = map { TrackDestroy->new($_) } 1 .. 10;
        my $ok = eval {
            my $s = 0;
            my $k = 0;
            for my $o (@objs) {
                $k++;
                $s += $o->{x};
                if ($k == 5) {
                    $s += 1 / ($o->{x} - 5);
                }
            }
            1;
        };
        my $err = $@;
        ok(!$ok && $err =~ /Illegal division by zero/,
           'Pattern B mid-loop divide-by-zero deopted and unwound eval cleanly');
        is($TrackDestroy::DESTROY_COUNT, 0,
           'Zero premature DESTROY during Pattern B deopt + eval unwind');
    }
    is($TrackDestroy::DESTROY_COUNT, 10,
       'All 10 objects destroyed cleanly on scope exit');
}

done_testing();
