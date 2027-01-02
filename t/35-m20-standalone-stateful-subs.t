#!/usr/bin/env perl
use v5.44;
use strict;
use warnings;
use Test::More;

use Perl::JIT;

# =====================================================================
# 1. Standalone OO method call graph from interpreted Perl (no JIT loop)
# =====================================================================
package M20::Order {
    sub new ($class, $qty, $price, $disc) {
        return bless { qty => $qty, price => $price, disc => $disc, hits => 0 }, $class;
    }
    sub subtotal ($self) {
        my $q = $self->{qty};
        my $p = $self->{price};
        return $q * $p;
    }
    sub net_total {
        my $self = shift;
        my $tax  = shift;
        my $sub  = $self->subtotal();
        my $adj  = $sub - $self->{disc};
        $self->{hits} = $self->{hits} + 1;
        return $adj + $tax;
    }
    sub gross_from_aref {
        my ($self, $fee) = @_;
        my $t = $self->net_total($fee);
        return $t * 2;
    }
    sub first_arg_style {
        my $self = $_[0];
        my $add  = $_[1];
        my $s = $self->subtotal();
        return $s + $add;
    }
}

{
    my $ord = M20::Order->new(4, 25, 10);
    my $c0  = Perl::JIT::stats()->{regions_compiled};

    # Use map (not JITted as a loop) so all calls enter via top-level entersub
    my @results = map { $ord->gross_from_aref($_) } (1 .. 70);
    my $c1 = Perl::JIT::stats()->{regions_compiled};

    is($results[0], 182, 'standalone OO chain first result matches Perl');
    is($results[69], 320, 'standalone OO chain 70th result matches Perl');
    is($ord->{hits}, 70, 'standalone OO method side-effect count exact');
    cmp_ok($c1, '>', $c0, 'standalone stateful OO methods compiled via top-level entersub');

    my @fa = map { $ord->first_arg_style($_) } (1 .. 70);
    is($fa[0], 101, 'my $self = $_[0] style standalone method first result');
    is($fa[69], 170, 'my $self = $_[0] style standalone method 70th result');
}

# =====================================================================
# 2. Standalone CvCLONED closures called via coderef from interpreted Perl
# =====================================================================
{
    sub m20_make_accum ($scale, $bias) {
        my $acc = $bias;
        return sub ($x) {
            $acc += $x * $scale;
            return $acc;
        };
    }

    my $c1 = m20_make_accum(2, 10);
    my $c2 = m20_make_accum(5, 100);
    my $rc0 = Perl::JIT::stats()->{regions_compiled};

    my @r1 = map { $c1->($_) } (1 .. 65);
    my @r2 = map { $c2->($_) } (1 .. 65);
    my $rc1 = Perl::JIT::stats()->{regions_compiled};

    is($r1[-1], 10 + 2 * (65 * 66 / 2), 'standalone CvCLONED closure 1 accumulated accurately');
    is($r2[-1], 100 + 5 * (65 * 66 / 2), 'standalone CvCLONED closure 2 isolated pad');
    cmp_ok($rc1, '>', $rc0, 'standalone CvCLONED closure compiled');

    # Destroy closure 1 and verify closure 2 remains completely healthy
    undef $c1;
    is($c2->(1), 100 + 5 * (65 * 66 / 2) + 5, 'closure 2 healthy after closure 1 destroyed');
}

# =====================================================================
# 3. Contexts (G_VOID, G_SCALAR, G_LIST) & arity edge cases
# =====================================================================
{
    my $void_hits = 0;
    sub m20_ctx_sub {
        my ($a, $b) = @_;
        $void_hits = $void_hits + 1;
        my $sum = ($a // 0) + ($b // 0);
        return ($sum, $sum + 1);
    }

    # Warm in scalar context via map
    my @sc = map { scalar m20_ctx_sub($_, 10) } (1 .. 65);
    is($sc[0], 12, 'scalar context returns last list element');
    is($sc[64], 76, 'scalar context after JIT matches Perl');

    # Void context
    my $vh0 = $void_hits;
    m20_ctx_sub(3, 4);
    is($void_hits, $vh0 + 1, 'void context executes side effects cleanly');

    # List context must bail out cleanly to Perl orig_ppaddr and return full list
    my @list = m20_ctx_sub(20, 5);
    is_deeply(\@list, [25, 26], 'G_LIST context returns full list via fallback');

    # Missing arg -> undef, extra args (>2 and >4) -> safe handling
    my $s_missing = scalar m20_ctx_sub(7);
    is($s_missing, 8, 'missing arg defaults to undef cleanly');
    my $s_extra3 = scalar m20_ctx_sub(7, 8, 99);
    is($s_extra3, 16, 'extra arg beyond param count ignored cleanly');
    my $s_extra6 = scalar m20_ctx_sub(7, 8, 1, 2, 3, 4);
    is($s_extra6, 16, 'more than 4 args falls back cleanly');
}

# OP_MULTIPARAM exact-arity enforcement
{
    sub m20_sig_add ($x, $y) {
        my $t = $x + $y;
        return $t * 3;
    }

    my @sr = map { m20_sig_add($_, 2) } (1 .. 65);
    is($sr[-1], (65 + 2) * 3, 'signature standalone sub compiled and accurate');

    my $ok_few = eval { m20_sig_add(1); 1 };
    ok(!$ok_few, 'OP_MULTIPARAM too-few-args still croaks after JIT');
    like($@, qr/Too few arguments/, 'exact Perl too-few-arguments error');

    my $ok_many = eval { m20_sig_add(1, 2, 3); 1 };
    ok(!$ok_many, 'OP_MULTIPARAM too-many-args still croaks after JIT');
    like($@, qr/Too many arguments/, 'exact Perl too-many-arguments error');
}

# =====================================================================
# 4. Recursive standalone stateful sub (old_depth > 0 fallback)
# =====================================================================
{
    sub m20_fact ($n) {
        my $cur = $n;
        if ($cur <= 1) {
            return 1;
        }
        return $cur * m20_fact($cur - 1);
    }

    my @fr = map { m20_fact(6) } (1 .. 65);
    is($fr[0], 720, 'recursive standalone stateful sub cold result');
    is($fr[-1], 720, 'recursive standalone stateful sub warm result');
}

# =====================================================================
# 5. Exception unwind, DESTROY pinned args, and deopt on entry_op
# =====================================================================
package M20::GuardObj {
    our $DESTROYED = 0;
    sub new ($cls, $id) { bless { id => $id }, $cls }
    sub DESTROY ($self) { $DESTROYED++ }
}

package M20::MagicScalar {
    sub TIESCALAR ($cls, $val) { bless \$val, $cls }
    sub FETCH ($self) { return $$self }
}

package M20::OverloadNum {
    use overload
        '+'      => sub { $_[0]->{v} + $_[1] },
        'bool'   => sub { die "m20 bool boom\n" if $_[0]->{boom}; 1 },
        fallback => 1;
    sub new ($cls, $v, $boom = 0) { bless { v => $v, boom => $boom }, $cls }
}

{
    sub m20_may_die ($obj, $flag) {
        my $id = $obj->{id};
        die "m20_boom:$id\n" if $flag;
        return $id + 1;
    }

    $M20::GuardObj::DESTROYED = 0;
    my @ok_res = map { m20_may_die(M20::GuardObj->new($_), 0) } (1 .. 65);
    is($ok_res[-1], 66, 'standalone sub with object arg warm');
    is($M20::GuardObj::DESTROYED, 65, 'all 65 temporary object args destroyed normally');

    my $ok_ex = eval { m20_may_die(M20::GuardObj->new(99), 1); 1 };
    ok(!$ok_ex, 'exception from standalone stateful sub caught cleanly');
    like($@, qr/m20_boom:99/, 'exception message preserved');
    is($M20::GuardObj::DESTROYED, 66, 'temporary object arg destroyed on exception unwind');

    # Deopt on entry_op via tied scalar arg & overloaded object (no infinite recursion!)
    sub m20_first_op_check {
        my ($x, $y) = @_;
        my $z = $x + $y;
        return $z;
    }
    my @w = map { m20_first_op_check($_, 1) } (1 .. 65);
    is($w[-1], 66, 'first-op deopt target warmed');

    tie my $tied_v, 'M20::MagicScalar', 40;
    is(m20_first_op_check($tied_v, 2), 42, 'tied magic arg falls back without recursion');

    my $ov_ok = M20::OverloadNum->new(50, 0);
    is(m20_first_op_check($ov_ok, 7), 57, 'overloaded object arg deopts cleanly without recursion');

    # Overloaded bool callback throwing inside standalone stateful sub
    sub m20_bool_caller ($o) {
        my $r = 0;
        if ($o) {
            $r = 1;
        }
        return $r;
    }
    my $ov_t = M20::OverloadNum->new(1, 0);
    my @bt = map { m20_bool_caller($ov_t) } (1 .. 65);
    is($bt[-1], 1, 'overloaded bool caller warmed');

    my $ov_boom = M20::OverloadNum->new(1, 1);
    my $bok = eval { m20_bool_caller($ov_boom); 1 };
    ok(!$bok, 'overloaded bool die inside PERLSI_MAGIC caught cleanly');
    like($@, qr/m20 bool boom/, 'overloaded bool die message preserved');
}

# =====================================================================
# 6. Shared JitSubSlot safety: warmed standalone, then called from JIT loop
# =====================================================================
{
    my $shared_state = 0;
    sub m20_shared_helper ($x) {
        my $y = $x * 3;
        $shared_state = $shared_state + 1;
        return $y + 1;
    }

    # Warm via interpreted map first (compiles standalone stateful sub)
    my @warm = map { m20_shared_helper($_) } (1 .. 65);
    is($warm[-1], 196, 'shared helper warmed via standalone entersub');

    # Now call the same sub from a hot JIT loop (must NOT confuse JIR_CALL_SUB_JIT!)
    my $loop_sum = 0;
    for (my $i = 1; $i <= 80; $i++) {
        $loop_sum += m20_shared_helper($i);
    }
    is($loop_sum, 3 * (80 * 81 / 2) + 80, 'standalone-warmed stateful sub safe from JIT loop');
    is($shared_state, 65 + 80, 'shared helper state updates exact across both callers');
}

# =====================================================================
# 7. Loop-containing sub called from interpreted Perl (inner loop JITted cleanly)
# =====================================================================
{
    my $b0 = Perl::JIT::stats()->{entry_bailouts};
    my $d0 = Perl::JIT::stats()->{regions_disabled};
    sub m20_inner_loop_sub ($n) {
        my $s = 0;
        for (my $i = 0; $i < $n; $i++) {
            $s += $i;
        }
        return $s;
    }
    my @lr = map { m20_inner_loop_sub(40) } (1 .. 65);
    is($lr[-1], 780, 'loop-containing sub returns exact sum');
    is(Perl::JIT::stats()->{entry_bailouts}, $b0, 'zero entry bailouts for loop-containing sub');
    is(Perl::JIT::stats()->{regions_disabled}, $d0, 'zero regions disabled for loop-containing sub');
}

# =====================================================================
# 8. Mid-function branch starting with $_[0] / multideref must NOT compile
#    as a separate top-level sub entry (regression from Mojo::DOM::attr)
# =====================================================================
{
    sub m20_branch_with_defav {
        my $self = shift;
        my $attrs = $self->{attrs};
        return $attrs unless @_;
        return $attrs->{$_[0]} unless @_ > 1 || ref $_[0];
        $attrs->{$_[0]} = $_[1];
        return $self;
    }

    my $obj = { attrs => { id => 'top', cls => 'hero' } };
    for (1 .. 65) {
        is(m20_branch_with_defav($obj, 'id'), 'top', 'mid-sub $_[0] branch intact') if $_ == 1 || $_ == 65;
        my $h = m20_branch_with_defav($obj);
        is($h->{cls}, 'hero', 'early return before mid-sub branch intact') if $_ == 65;
    }
    m20_branch_with_defav($obj, 'id', 'updated');
    is(m20_branch_with_defav($obj, 'id'), 'updated', 'post-branch mutation intact');
}

# =====================================================================
# 9. eval { die } caught locally inside deopted stateful sub (CATCH_SET)
#    (regression from Mojo::JSON::j)
# =====================================================================
{
    sub m20_eval_inside_deopt {
        return "REF" if ref $_[0] eq 'ARRAY';
        return scalar eval { die "inner_fail\n" if $_[0] eq 'bad'; "OK:$_[0]" };
    }

    my @ew = map { m20_eval_inside_deopt([]) } (1 .. 65);
    is($ew[-1], 'REF', 'eval-bearing standalone sub warmed on fast branch');
    is(m20_eval_inside_deopt('good'), 'OK:good', 'deopt branch eval succeeds cleanly');
    my $caught = m20_eval_inside_deopt('bad');
    is($caught, undef, 'deopt branch eval { die } caught locally and returns undef');
    like($@, qr/inner_fail/, 'local eval $@ preserved after CATCH_SET(TRUE)');
}

# =====================================================================
# 10. Non-local `last LABEL` & caller() depth across standalone sub deopt
#     (regressions from Test2::API::context and Test2::Hub::Subtest skip_all)
# =====================================================================
{
    sub m20_check_caller_depth {
        my ($n) = @_;
        my @c0 = caller(0);
        my @c1 = caller(1);
        return ($c0[3] // '') . '|' . ($c1[3] // '');
    }
    sub m20_caller_middle ($x) {
        return "FAST" unless $x;
        return m20_check_caller_depth($x);
    }

    my @cw = map { m20_caller_middle(0) } (1 .. 65);
    is($cw[-1], 'FAST', 'caller-depth middle sub warmed on fast path');
    my $got_caller = m20_caller_middle(1);
    like($got_caller, qr/main::m20_caller_middle/,
         'caller() sees live CXt_SUB of standalone stateful sub during outgoing call');

    # Non-local `last LABEL` out of a deopted standalone stateful sub (Test2 skip_all pattern)
    sub m20_do_nonlocal_last {
        no warnings 'exiting';
        last M20_OUTER_BLK;
    }
    sub m20_maybe_last ($flag) {
        return 1 unless $flag;
        eval { m20_do_nonlocal_last(); };
        return 2;
    }

    my @lw = map { m20_maybe_last(0) } (1 .. 65);
    is($lw[-1], 1, 'non-local last target sub warmed');
    my $exited_clean = 0;
    M20_OUTER_BLK: {
        m20_maybe_last(1);
        $exited_clean = -1;
    }
    is($exited_clean, 0, 'non-local last LABEL exited outer block cleanly via direct-OP deopt');
}

done_testing();
