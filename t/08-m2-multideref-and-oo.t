use v5.36;
use strict;
use warnings;
use Test::More;
use Time::HiRes qw(ualarm);

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 1; }
use Perl::JIT;

package OverloadHash {
    use overload '%{}' => sub {
        my ($self) = @_;
        return $self->[0];
    }, fallback => 1;
    sub new ($class, $inner) {
        return bless [$inner], $class;
    }
}

package CountFetchHash {
    require Tie::Hash;
    our @ISA = ('Tie::StdHash');
    our $FETCH_COUNT = 0;
    sub FETCH ($self, $key) {
        $FETCH_COUNT++;
        return $self->SUPER::FETCH($key);
    }
}

package CountFetchArray {
    require Tie::Array;
    our @ISA = ('Tie::StdArray');
    our $FETCH_COUNT = 0;
    sub FETCH ($self, $idx) {
        $FETCH_COUNT++;
        return $self->SUPER::FETCH($idx);
    }
}

# 1. Pattern B for my $o (@$objs) & (@objs): blessed hash & plain hashref, IV & NV
{
    my @objs = map {
        bless { x => $_ * 2, y => $_ * 3, active => ($_ % 3 != 0) ? 1 : 0 }, 'Pt::IV'
    } 1 .. 50;

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $d0 = Perl::JIT::stats()->{mid_deopts};
    my $iv_sum = sub ($list) {
        my $s = 0;
        for my $o (@$list) {
            next unless $o->{active};
            $s += $o->{x} * $o->{x} + $o->{y} * $o->{y};
        }
        return $s;
    }->(\@objs);

    my $exp = 0;
    for my $i (0 .. $#objs) {
        my $o = $objs[$i];
        next unless $o->{active};
        $exp += $o->{x} * $o->{x} + $o->{y} * $o->{y};
    }
    is($iv_sum, $exp, 'Pattern B blessed-hash IV norm2 matches stock Perl');
    ok(Perl::JIT::stats()->{regions_compiled} > $c0, 'Pattern B IV norm2 compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $d0, 'Pattern B IV norm2 had zero mid_deopts');

    my @fobjs = map {
        { x => $_ * 0.25, y => $_ * 0.5, active => ($_ % 2 == 0) ? 1 : 0 }
    } 1 .. 40;
    my $c1 = Perl::JIT::stats()->{regions_compiled};
    my $d1 = Perl::JIT::stats()->{mid_deopts};
    my $nv_sum = sub {
        my @arr = @_;
        my $s = 0.0;
        for my $o (@arr) {
            if ($o->{active}) {
                $s += $o->{x} * $o->{x} + $o->{y} * $o->{y};
            }
        }
        return $s;
    }->(@fobjs);
    my $fexp = 0.0;
    for my $i (0 .. $#fobjs) {
        my $o = $fobjs[$i];
        $fexp += $o->{x} * $o->{x} + $o->{y} * $o->{y} if $o->{active};
    }
    is($nv_sum, $fexp, 'Pattern B lexical @arr NV norm2 matches stock Perl');
    ok(Perl::JIT::stats()->{regions_compiled} > $c1, 'Pattern B NV norm2 compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $d1, 'Pattern B NV norm2 had zero mid_deopts');
}

# 2. Empty array, sparse hole, last, mid-loop overflow & SIGALRM deopt in Pattern B
{
    my $empty_sum = sub ($list) {
        my $s = 42;
        for my $o (@$list) {
            $s += $o->{x};
        }
        return $s;
    }->([]);
    is($empty_sum, 42, 'Pattern B empty array skips body cleanly');

    my @sparse;
    $sparse[0] = { x => 10 };
    $sparse[3] = { x => 20 };
    my $d_sp0 = Perl::JIT::stats()->{mid_deopts};
    my $sp_sum = sub ($list) {
        my $s = 0;
        for my $o (@$list) {
            next unless $o;
            $s += $o->{x};
        }
        return $s;
    }->(\@sparse);
    is($sp_sum, 30, 'Pattern B sparse array hole matches stock Perl');
    ok(Perl::JIT::stats()->{mid_deopts} > $d_sp0, 'Sparse array hole triggered ARY_ITER deopt');

    my @big = (map({ { x => 1 } } 1 .. 5), { x => (1 << 62) }, { x => (1 << 62) }, { x => 7 });
    my $d_ov0 = Perl::JIT::stats()->{mid_deopts};
    my $ov_sum = sub ($list) {
        my $s = 0;
        for my $o (@$list) {
            $s += $o->{x};
        }
        return $s;
    }->(\@big);
    my $exp_ov = 0;
    $exp_ov += $big[$_]->{x} for 0 .. $#big;
    is($ov_sum, $exp_ov, 'Pattern B mid-loop IV overflow matches Perl NV');
    ok(Perl::JIT::stats()->{mid_deopts} > $d_ov0, 'Pattern B overflow triggered mid_deopts');

    my $sig_n = $ENV{PERL_VALGRIND} ? 200_000 : 2_000_000;
    my @sig_list = map { { x => 1 } } 1 .. $sig_n;
    my $sig_hits = 0;
    my $d_sig0 = Perl::JIT::stats()->{mid_deopts};
    local $SIG{ALRM} = sub { $sig_hits++ };
    ualarm($ENV{PERL_VALGRIND} ? 20_000 : 1_000);
    my $sig_sum = sub ($list) {
        my $s = 0;
        for my $o (@$list) {
            $s += $o->{x};
        }
        return $s;
    }->(\@sig_list);
    ualarm(0);
    is($sig_sum, $sig_n, 'Pattern B SIGALRM deopt resumed with exact sum (zero double-exec)');
    ok($sig_hits >= 1, 'Pattern B SIGALRM handler fired');
    ok(Perl::JIT::stats()->{mid_deopts} > $d_sig0, 'Pattern B SIGALRM triggered mid_deopts');
}

# 3. OP_MULTIDEREF edge cases: overload, tie, UTF-8-upgraded ASCII keys, OPpLVAL_DEFER
{
    my $ov_obj = OverloadHash->new({ x => 11 });
    my @mixed = ({ x => 3 }, $ov_obj, { x => 5 });
    my $d_ov0 = Perl::JIT::stats()->{mid_deopts};
    my $ov_res = sub ($list) {
        my $s = 0;
        for my $o (@$list) {
            $s += $o->{x};
        }
        return $s;
    }->(\@mixed);
    is($ov_res, 19, 'Overloaded %{} object deopted and matched stock Perl');
    ok(Perl::JIT::stats()->{mid_deopts} > $d_ov0, 'Overloaded %{} triggered mid_deopts');

    my %th;
    tie %th, 'CountFetchHash';
    $th{x} = 7;
    $CountFetchHash::FETCH_COUNT = 0;
    my @tlist = ({ x => 2 }, \%th, { x => 3 });
    my $t_res = sub ($list) {
        my $s = 0;
        for my $o (@$list) {
            $s += $o->{x};
        }
        return $s;
    }->(\@tlist);
    is($t_res, 12, 'Tied %hash inside Pattern B matches stock Perl');
    is($CountFetchHash::FETCH_COUNT, 1, 'Tied %hash FETCH called exact number of times');

    my %uh;
    my $uk = "score";
    utf8::upgrade($uk);
    $uh{$uk} = 99;
    my $d_u0 = Perl::JIT::stats()->{mid_deopts};
    my $u_res = sub ($list) {
        my $s = 0;
        for my $o (@$list) {
            $s += $o->{score} if defined $o->{score};
        }
        return $s;
    }->([\%uh, { score => 1 }]);
    is($u_res, 100, 'UTF-8-upgraded ASCII hash key hit via fallback matches stock Perl');
    is(Perl::JIT::stats()->{mid_deopts}, $d_u0, 'UTF-8-upgraded ASCII key handled without mid_deopts');

    my $defer_helper = sub ($v) { return defined($v) ? $v + 1 : -1; };
    my @drows = ({ x => 10 }, { x => undef }, { y => 5 });
    my @dgot;
    for my $r (@drows) {
        push @dgot, $defer_helper->($r->{x});
    }
    is_deeply(\@dgot, [11, -1, -1], 'OPpLVAL_DEFER helper baseline parity');
}

# 4. Priority 2: 2D array indexing, OP_AELEMFAST_LEX, out-of-bounds, tied array
{
    my $a = [[1, 2, 3], [4, 5, 6]];
    my $b = [[7, 8], [9, 10], [11, 12]];
    my @loc = (10, 20, 30);

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $d0 = Perl::JIT::stats()->{mid_deopts};
    my $mat_res = sub ($n) {
        my $s = 0;
        for (my $i = 0; $i < 2; $i++) {
            for (my $k = 0; $k < $n; $k++) {
                $s += $a->[$i][$k] * $b->[$k][1] + $loc[$k] + $loc[1];
            }
        }
        return $s;
    }->(3);

    my $mat_exp = 0;
    for my $i (0 .. 1) {
        for my $k (0 .. 2) {
            $mat_exp += $a->[$i][$k] * $b->[$k][1] + $loc[$k] + $loc[1];
        }
    }
    is($mat_res, $mat_exp, '2D arrayref + padav + AELEMFAST_LEX matches stock Perl');
    ok(Perl::JIT::stats()->{regions_compiled} > $c0, '2D array indexing inner loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $d0, '2D array indexing had zero mid_deopts');

    my $oob_res = sub ($arr, $n) {
        my $s = 0;
        for (my $i = 0; $i < $n; $i++) {
            $s += $arr->[$i] if defined $arr->[$i];
        }
        return $s;
    }->([5, undef, 6], 6);
    is($oob_res, 11, 'Array out-of-bounds undef check matches stock Perl');

    my @tarr;
    tie @tarr, 'CountFetchArray';
    @tarr = (4, 5, 6);
    $CountFetchArray::FETCH_COUNT = 0;
    my $ta_res = sub ($arr) {
        my $s = 0;
        for (my $i = 0; $i < 3; $i++) {
            $s += $arr->[$i];
        }
        return $s;
    }->(\@tarr);
    is($ta_res, 15, 'Tied @array deopted and matched stock Perl');
    is($CountFetchArray::FETCH_COUNT, 3, 'Tied @array FETCH called 3 times');
}

# 5. Dynamic key scan: non-COW key, missing/undef, floats, huge IVs, NaN
{
    my $dyn_cow = 'score';
    my $dyn_noncow = 'sc' . 'ore';
    my $nan = 9**9**9 - 9**9**9;
    my @rows = (
        { score => 15 },
        { other => 99 },
        { score => undef },
        { score => 10.5 },
        { score => 9.5 },
        { score => (1 << 60) },
        { score => $nan },
        { score => 11 },
    );

    my $scan_sub = sub ($recs, $key) {
        my $n = 0;
        for my $r (@$recs) {
            $n++ if defined $r->{$key} && $r->{$key} > 10;
        }
        return $n;
    };

    my $d0 = Perl::JIT::stats()->{mid_deopts};
    my $r_cow = $scan_sub->(\@rows, $dyn_cow);
    my $r_noncow = $scan_sub->(\@rows, $dyn_noncow);
    is($r_cow, 4, 'Dynamic COW key scan handles missing/undef/float/huge-IV/NaN');
    is($r_noncow, 4, 'Dynamic non-COW computed key scan matches COW key');
    is(Perl::JIT::stats()->{mid_deopts}, $d0, 'Dynamic key scan handled all cases with 0 mid_deopts');
}

# 6. Restricted hash (Hash::Util::lock_keys) must deopt and croak on missing key
{
    require Hash::Util;
    my %rh = (a => 10, b => 20);
    Hash::Util::lock_keys(\%rh);
    my $r_ref = \%rh;
    my $read_rh = sub ($h, $k) {
        my $s = 0;
        for my $i (1 .. 5) {
            $s += $h->{$k};
        }
        return $s;
    };
    is($read_rh->($r_ref, 'a'), 50, 'Restricted hash valid key read');
    my $ok = eval { $read_rh->($r_ref, 'missing'); 1 };
    my $err = $@;
    ok(!$ok && $err =~ /Attempt to access disallowed key/,
       'Restricted hash missing key croaks via deopt');
}

# 7. Exact 64-bit IV arithmetic must not lose precision when an unrelated float var exists
{
    my $iv_with_float = sub ($rows) {
        my $sum = 0;
        my $f = 0.0;
        for my $r (@$rows) {
            $f += 0.25;
            $sum += $r->{x} + 1;
        }
        return ($sum, $f);
    };
    my $big = (1 << 56) + 1;
    my @rows = ({ x => $big }, { x => $big });
    my ($sum, $f) = $iv_with_float->(\@rows);
    is($sum, 2 * ($big + 1), 'Exact 64-bit IV addition unaffected by unrelated float var');
    is($f, 0.5, 'Float accumulator remains accurate');
}

# 8. String and dualvar truthiness ("0E0", "00", dualvar(0, "nonempty"), "0", "")
{
    require Scalar::Util;
    my $sv_e0 = "0E0";
    my $sv_00 = "00";
    my $n_e0 = 0 + $sv_e0;
    my $n_00 = 0 + $sv_00;
    my $dv_true = Scalar::Util::dualvar(0, "nonempty");
    my $dv_false = Scalar::Util::dualvar(1, "0");
    my @vals = ($sv_e0, $sv_00, $dv_true, $dv_false, "0", "", "abc");
    my $count_truthy = sub ($arr) {
        my $c = 0;
        for my $v (@$arr) {
            $c++ if $v;
        }
        return $c;
    };
    my $d0 = Perl::JIT::stats()->{mid_deopts};
    my $cnt = $count_truthy->(\@vals);
    is($cnt, 4, 'String and dualvar truthiness matches Perl semantics');
    is(Perl::JIT::stats()->{mid_deopts}, $d0,
       'String and dualvar truthiness handled inline with 0 mid_deopts');
    is($n_e0 + $n_00, 0, 'Cached numeric slots populated before truthiness check');
}

# 9. Mid-deopt circuit breaker disables region after JIT_MAX_MID_DEOPTS (16) type-guard deopts
{
    my $sum_x = sub ($arr) {
        my $sum = 0;
        for my $r (@$arr) {
            $sum += $r->{x};
        }
        return $sum;
    };

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    is($sum_x->([{ x => 1 }, { x => 2 }]), 3, 'Circuit-breaker test loop compiled on IVs');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'Exactly one region compiled');

    my $m0 = Perl::JIT::stats()->{mid_deopts};
    my $d0 = Perl::JIT::stats()->{regions_disabled};
    my $all_ok = 1;
    for my $call (1 .. 40) {
        $all_ok = 0 unless $sum_x->([{ x => 1.5 }]) == 1.5;
    }
    ok($all_ok, 'All 40 float-in-IV-loop calls returned exact 1.5');
    is(Perl::JIT::stats()->{mid_deopts} - $m0, 16,
       'Mid-deopt circuit breaker tripped after exactly 16 type-guard deopts');
    is(Perl::JIT::stats()->{regions_disabled} - $d0, 1,
       'Mid-deopt circuit breaker disabled the region');
}

done_testing();
