use v5.44;
use strict;
use warnings;
use Test::More;
use Perl::JIT;

# Helper to warm a driver loop past the default hot threshold (50)
sub run_warm {
    my ($fn, $n) = @_;
    my $last;
    for my $iter (1 .. $n) {
        $last = $fn->($iter);
    }
    return $last;
}

# ---------------------------------------------------------------------------
# 1. Classic `my ($a, $b, $c, $d) = @_;` 1..4 arg stateful subs with mutations
#    and nested 2-arg calls
# ---------------------------------------------------------------------------
{
    my $outer_calls = 0;

    sub m17_helper_add {
        my ($x, $y) = @_;
        $outer_calls++;
        my $s = $x + $y;
        return $s;
    }

    sub m17_four_arg {
        my ($a, $b, $c, $d) = @_;
        my $ab = m17_helper_add($a, $b);
        my $cd = m17_helper_add($c, $d);
        return $ab * 2 + $cd;
    }

    sub m17_drv_1 {
        my $sum = 0;
        for my $i (1 .. 10) {
            $sum += m17_four_arg($i, $i + 1, $i + 2, $i + 3);
        }
        return $sum;
    }

    my $before = Perl::JIT::stats()->{regions_compiled};
    my $got = run_warm(\&m17_drv_1, 80);
    my $after = Perl::JIT::stats()->{regions_compiled};
    my $exp = 0;
    for my $i (1 .. 10) {
        $exp += (($i + $i + 1) * 2) + ($i + 2 + $i + 3);
    }
    is($got, $exp, '4-arg classic unpack + nested 2-arg stateful call');
    is($outer_calls, 80 * 10 * 2, 'outer scalar mutation count exact across 2-arg calls');
    ok($after >= $before + 3, "M17 driver + 4-arg + 2-arg stateful subs compiled ($before -> $after)");
}

# ---------------------------------------------------------------------------
# 2. Perl 5.44 signatures (`OP_MULTIPARAM`) + exact arity error parity
# ---------------------------------------------------------------------------
{
    my $sig_hits = 0;

    sub m17_sig_3 ($a, $b, $c) {
        $sig_hits++;
        my $t = $a * $b;
        return $t + $c;
    }

    sub m17_drv_sig {
        my $acc = 0;
        for my $i (1 .. 10) {
            $acc += m17_sig_3($i, 3, 7);
        }
        return $acc;
    }

    my $before = Perl::JIT::stats()->{regions_compiled};
    my $acc = run_warm(\&m17_drv_sig, 80);
    my $after = Perl::JIT::stats()->{regions_compiled};
    my $exp = 0;
    $exp += $_ * 3 + 7 for 1 .. 10;
    is($acc, $exp, 'OP_MULTIPARAM 3-arg stateful sub result exact');
    is($sig_hits, 800, 'OP_MULTIPARAM 3-arg stateful sub side effect exact');
    ok($after >= $before + 2, "OP_MULTIPARAM driver + stateful sub compiled ($before -> $after)");

    # Trigger exact-arity mismatch from a JITted loop (must bail to Perl and croak)
    sub m17_drv_few {
        my ($fire) = @_;
        for my $i (1 .. 5) {
            m17_sig_3(1, 2) if $fire && $i == 3;
        }
    }
    sub m17_drv_many {
        my ($fire) = @_;
        for my $i (1 .. 5) {
            m17_sig_3(1, 2, 3, 4) if $fire && $i == 3;
        }
    }
    m17_drv_few(0)  for 1 .. 60;
    m17_drv_many(0) for 1 .. 60;

    eval { m17_drv_few(1) };
    like($@, qr/Too few arguments for subroutine/, 'OP_MULTIPARAM too-few-args error preserved');

    eval { m17_drv_many(1) };
    like($@, qr/Too many arguments for subroutine/, 'OP_MULTIPARAM too-many-args error preserved');
}

# ---------------------------------------------------------------------------
# 3. `my $self = shift;` prologue + remaining @_ preservation on cold deopt
#    + `scalar(@_)` + `$_[0]` (`OP_AELEMFAST`)
# ---------------------------------------------------------------------------
{
    my $cold_ran = 0;

    sub m17_shift_and_deopt {
        my $first = shift;
        my $second = shift;
        if ($first < 0) {
            # Unsupported cold branch reads remaining @_ (must hold only 3rd & 4th args!)
            $cold_ran++;
            return join(':', $first, $second, scalar(@_), @_);
        }
        my $e0 = $_[0] // 0;
        return $first + $second + scalar(@_) + $e0;
    }

    sub m17_drv_shift {
        my ($neg_at) = @_;
        my @out;
        for my $i (1 .. 10) {
            my $x = ($i == $neg_at) ? -5 : $i;
            push @out, m17_shift_and_deopt($x, 10, 100, 200);
        }
        return \@out;
    }

    my $before = Perl::JIT::stats()->{regions_compiled};
    for (1 .. 70) { m17_drv_shift(0); }
    my $after = Perl::JIT::stats()->{regions_compiled};
    my $out = m17_drv_shift(5);

    ok($after >= $before + 2, "leading shift driver + stateful sub compiled ($before -> $after)");
    is($out->[0], 1 + 10 + 2 + 100, 'leading shift + scalar(@_) + $_[0] fast path');
    is($out->[3], 4 + 10 + 2 + 100, 'leading shift fast path before cold deopt');
    is($out->[4], '-5:10:2:100:200', 'cold deopt after 2 shifts reconstructs remaining @_ exactly');
    is($out->[9], 10 + 10 + 2 + 100, 'leading shift resumes fast path after cold deopt');
    is($cold_ran, 1, 'cold branch ran exactly once');
}

# ---------------------------------------------------------------------------
# 4. Optional trailing args (undef padding) & $_[0]/$_[1] direct access
# ---------------------------------------------------------------------------
{
    my $opt_cnt = 0;

    sub m17_optional {
        my ($a, $b, $c) = @_;
        $opt_cnt++;
        my $r = defined($a) ? $a : -1;
        $r += defined($b) ? $b : 10;
        $r += defined($c) ? $c : 100;
        return $r;
    }

    sub m17_drv_opt {
        my ($s1, $s2, $s3) = (0, 0, 0);
        for my $i (1 .. 10) {
            $s1 += m17_optional($i);
            $s2 += m17_optional($i, 2);
            $s3 += m17_optional($i, 2, 3);
        }
        return [$s1, $s2, $s3];
    }

    my $res;
    for (1 .. 70) { $res = m17_drv_opt(); }
    my $sum10 = 55;
    is($res->[0], $sum10 + 10 * 110, '1-arg call into 3-param stateful sub pads undef');
    is($res->[1], $sum10 + 10 * 102, '2-arg call into 3-param stateful sub pads undef');
    is($res->[2], $sum10 + 10 * 5,   '3-arg call into 3-param stateful sub exact');
    is($opt_cnt, 70 * 30, 'optional-arg call count exact');

    my $ae_cnt = 0;
    sub m17_aelemfast {
        $ae_cnt++;
        my $v0 = defined($_[0]) ? $_[0] : 5;
        my $v1 = defined($_[1]) ? $_[1] : 7;
        return $v0 + $v1;
    }
    sub m17_drv_ae {
        my ($a0, $a1, $a2) = (0, 0, 0);
        for my $i (1 .. 10) {
            $a0 += m17_aelemfast();
            $a1 += m17_aelemfast($i);
            $a2 += m17_aelemfast($i, 10);
        }
        return [$a0, $a1, $a2];
    }
    my $ae;
    for (1 .. 70) { $ae = m17_drv_ae(); }
    is($ae->[0], 10 * 12,          'OP_AELEMFAST $_[0]/$_[1] with 0 args');
    is($ae->[1], $sum10 + 10 * 7,  'OP_AELEMFAST $_[0]/$_[1] with 1 arg');
    is($ae->[2], $sum10 + 10 * 10, 'OP_AELEMFAST $_[0]/$_[1] with 2 args');
    is($ae_cnt, 70 * 30, 'OP_AELEMFAST side effects exact');
}

# ---------------------------------------------------------------------------
# 5. Monomorphic OO method dispatch (`$obj->method($x, $y)`), multideref
#    reads/exists/writes, `ref`, `scalar(@$arr)`, `$#$arr`, `$h->{$k}`, `$a->[$i]`
# ---------------------------------------------------------------------------
{
    package M17::Counter;
    sub new {
        my ($cls, $init) = @_;
        return bless { val => $init, log => [10, 20, 30], extra => { k => 5 } }, $cls;
    }
    sub bump {
        my ($self, $delta, $key) = @_;
        my $cur = $self->{val};
        my $nv  = $cur + $delta;
        $self->{val} = $nv;
        my $ex = exists($self->{extra}{k}) ? $self->{extra}{k} : 0;
        my $arr = $self->{log};
        my $n   = scalar(@$arr);
        my $top = $#$arr;
        my $e1  = $arr->[1];
        my $hk  = $self->{$key};
        return $nv + $ex + $n + $top + $e1 + (defined($hk) ? $hk : 0);
    }
    sub type_tag {
        my $self = shift;
        return ref($self);
    }
    sub bump_twice {
        my ($self, $d) = @_;
        my $a = $self->bump($d, 'val');
        return $self->bump($d, 'val') + $a;
    }
    our $DESTROYED = 0;
    sub DESTROY { $DESTROYED++ }
}

{
    sub m17_drv_oo {
        my ($obj) = @_;
        my $tot = 0;
        my $tag = '';
        for my $i (1 .. 5) {
            $tot += $obj->bump_twice(1);
            $tag = $obj->type_tag();
        }
        return ($tot, $tag);
    }

    my $obj = M17::Counter->new(0);
    my $before = Perl::JIT::stats()->{regions_compiled};
    my ($grand, $last_tag) = (0, '');
    for my $r (1 .. 75) {
        my ($t, $tg) = m17_drv_oo($obj);
        $grand += $t;
        $last_tag = $tg;
    }
    my $after = Perl::JIT::stats()->{regions_compiled};
    my $n_bumps = 75 * 5 * 2;
    is($obj->{val}, $n_bumps, 'OO method multideref write persisted across 750 bumps');
    is($last_tag, 'M17::Counter', 'OP_REF in stateful method exact');
    my $exp = 0;
    $exp += 2 * $_ + 30 for 1 .. $n_bumps;
    is($grand, $exp, 'monomorphic OO method + nested method call + RV2AV/AV2ARYLEN/HELEM/AELEM exact');
    ok($after >= $before + 3, "M17 OO driver + bump_twice + bump compiled ($before -> $after)");

    is($M17::Counter::DESTROYED, 0, 'object still alive before undef');
    undef $obj;
    is($M17::Counter::DESTROYED, 1, 'SVf_ROK fast local-clear preserved exact refcount and DESTROY');
}

# ---------------------------------------------------------------------------
# 6. Method redefinition and @ISA inheritance invalidation
# ---------------------------------------------------------------------------
{
    package M17::Base;
    sub calc { my ($self, $x) = @_; my $v = $self->{v}; return $v + $x; }

    package M17::Child;
    our @ISA = ('M17::Base');

    package M17::AltBase;
    sub calc { my ($self, $x) = @_; my $v = $self->{v}; return $v + $x * 10; }
}

{
    sub m17_drv_isa {
        my ($c) = @_;
        my $r = 0;
        for my $i (1 .. 5) { $r += $c->calc(2); }
        return $r;
    }
    my $c = bless { v => 5 }, 'M17::Child';
    my $r1 = 0;
    $r1 = m17_drv_isa($c) for 1 .. 70;
    is($r1, 5 * 7, 'inherited monomorphic method dispatch works');

    @M17::Child::ISA = ('M17::AltBase');
    my $r2 = 0;
    $r2 = m17_drv_isa($c) for 1 .. 10;
    is($r2, 5 * 25, '@ISA mutation invalidated monomorphic method cache');

    {
        no warnings 'redefine';
        *M17::AltBase::calc = sub { my ($self, $x) = @_; my $v = $self->{v}; return $v + $x * 100; };
    }
    my $r3 = 0;
    $r3 = m17_drv_isa($c) for 1 .. 10;
    is($r3, 5 * 205, 'method redefinition invalidated monomorphic method cache');
}

# ---------------------------------------------------------------------------
# 7. Recursive N-arg stateful sub + exception unwind across eval {}
#    + caller with non-empty @_ (`jit_cv_has_active_sub_cx` safety)
# ---------------------------------------------------------------------------
{
    sub m17_rec_sum {
        my ($n, $throw_at) = @_;
        if ($n == $throw_at) {
            die "boom_at_$n\n";
        }
        if ($n <= 0) {
            return 0;
        }
        my $sub = m17_rec_sum($n - 1, $throw_at);
        return $n + $sub;
    }

    sub m17_drv_rec {
        my ($throw_at) = @_;
        my $s = 0;
        for my $i (1 .. 4) {
            $s += m17_rec_sum(6, $throw_at);
        }
        return $s;
    }

    my $ok_sum = 0;
    $ok_sum = m17_drv_rec(-1) for 1 .. 70;
    is($ok_sum, 4 * 21, 'recursive 2-arg stateful sub preserves per-depth local pads');

    my $err = '';
    eval { m17_drv_rec(2) };
    $err = $@;
    is($err, "boom_at_2\n", 'recursive N-arg stateful sub unwinds die cleanly');
    is(m17_drv_rec(-1), 4 * 21, 'recursive N-arg stateful sub recovers cleanly after throw');

    sub m17_outer_with_args {
        my ($tag, $lim) = @_;
        my $acc = 0;
        for my $i (1 .. $lim) {
            $acc += m17_helper_add($i, 1);
        }
        return "$tag:$acc:" . scalar(@_);
    }
    my $ov = '';
    $ov = m17_outer_with_args('ok', 10) for 1 .. 70;
    is($ov, 'ok:65:2', 'outer sub @_ untouched by inner N-arg stateful calls');
}

# ---------------------------------------------------------------------------
# 8. Edge cases: tied/magic argument bailout, N-arg stateful sub wrapping a
#    JITted loop (`OP_ENTERLOOP` after N-arg prologue)
# ---------------------------------------------------------------------------
{
    package M17::TiedScalar;
    sub TIESCALAR { my ($cls, $v) = @_; bless { v => $v, fetches => 0 }, $cls }
    sub FETCH     { my ($self) = @_; $self->{fetches}++; return $self->{v}; }
    sub STORE     { my ($self, $v) = @_; $self->{v} = $v; }
}

{
    my $t_obj = tie my $t_val, 'M17::TiedScalar', 42;
    sub m17_drv_tied {
        my ($use_tied) = @_;
        my $s = 0;
        for my $i (1 .. 5) {
            $s += $use_tied ? m17_helper_add($t_val, 2) : m17_helper_add($i, 2);
        }
        return $s;
    }
    m17_drv_tied(0) for 1 .. 70;
    my $before_f = $t_obj->{fetches};
    my $tsum = m17_drv_tied(1);
    is($tsum, 5 * 44, 'direct tied scalar arg bails cleanly to Perl FETCH');
    is($t_obj->{fetches} - $before_f, 5, 'FETCH invoked exact number of times on tied arg');

    sub m17_loop_wrapper_narg ($n, $step) {
        my $acc = 0;
        my $i = 1;
        while ($i <= $n) {
            $acc += $i * $step;
            $i++;
        }
        return $acc;
    }
    sub m17_drv_lw {
        my $tot = 0;
        for my $k (1 .. 4) {
            $tot += m17_loop_wrapper_narg(10, 2);
        }
        return $tot;
    }
    my $lw_before = Perl::JIT::stats()->{regions_compiled};
    my $lw_tot = 0;
    $lw_tot = m17_drv_lw() for 1 .. 75;
    my $lw_after = Perl::JIT::stats()->{regions_compiled};
    is($lw_tot, 4 * 110, 'N-arg OP_MULTIPARAM stateful sub wrapping a JITted while loop');
    ok($lw_after >= $lw_before + 3, "N-arg loop-wrapper driver + inner while + ssub compiled ($lw_before -> $lw_after)");
}

# ---------------------------------------------------------------------------
# 9. List-push context (`push @out, $obj->m($x)`) and void context
# ---------------------------------------------------------------------------
{
    package M17::Box;
    sub scale { my ($self, $x) = @_; my $f = $self->{f}; return $x * $f; }
    sub set_f { my ($self, $f) = @_; $self->{f} = $f; return; }
}

{
    sub m17_drv_box {
        my ($box, $new_f) = @_;
        my @res;
        for my $i (1 .. 6) {
            $box->set_f($new_f) if $i == 4;
            push @res, $box->scale($i);
        }
        return \@res;
    }
    my $box = bless { f => 3 }, 'M17::Box';
    for (1 .. 70) {
        $box->{f} = 3;
        m17_drv_box($box, 4);
    }
    $box->{f} = 3;
    my $res = m17_drv_box($box, 4);
    is_deeply($res, [3, 6, 9, 16, 20, 24], 'list-push + void mutator via monomorphic OO method');
}

done_testing();
