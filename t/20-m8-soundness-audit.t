use v5.44;
use strict;
use warnings;
use Test::More;
use Scalar::Util qw(dualvar);
use Time::HiRes qw(ualarm);

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 2; }
use Perl::JIT;

# P0-1: Dynamic HV key with unboxed loop-local (must not segfault)
{
    my %h = (1 => 10, 2 => 20, 3 => 30, 4 => 40, 5 => 50);
    my $sum = 0;
    my $ex  = 0;
    for my $r (1 .. 4) {
        for my $i (1 .. 5) {
            my $k = $i;
            $ex++ if exists $h{$k};
            $sum += $h{$k} // 0;
        }
    }
    is($ex, 20, 'P0-1: exists with unboxed loop-local key works without crash');
    is($sum, 600, 'P0-1: fetch with unboxed loop-local key works without crash');
}

# P0-2: Sub-JIT return unwind with DESTROY stack-growth and throwing DESTROY
{
    package GrowOnDestroy {
        our $DESTROYED = 0;
        sub new ($class, $val) { bless { v => $val }, $class }
        sub DESTROY ($self) {
            $DESTROYED++;
            my @tmp = (1 .. 2500);
            my $s = scalar @tmp;
        }
    }
    package ThrowOnDestroy {
        sub new ($class, $val) { bless { v => $val }, $class }
        sub DESTROY ($self) { die "boom-in-destroy\n" }
    }

    my sub get_val ($obj) {
        return $obj->{v};
    }
    my sub get_iv ($obj) {
        return $obj->{v} + 1;
    }

    my $r_sv = 0;
    my $r_iv = 0;
    for my $i (1 .. 10) {
        $r_sv = get_val(GrowOnDestroy->new($i * 3));
        $r_iv = get_iv(GrowOnDestroy->new($i * 3));
    }
    is($r_sv, 30, 'P0-2: sub-JIT SV return survives DESTROY stack growth');
    is($r_iv, 31, 'P0-2: sub-JIT IV return survives DESTROY stack growth');
    is($GrowOnDestroy::DESTROYED, 20, 'P0-2: all GrowOnDestroy objects freed');

    my $warned = '';
    local $SIG{__WARN__} = sub { $warned .= join('', @_) };
    my $x = get_val(ThrowOnDestroy->new(7));
    is($x, 7, 'P0-2: throwing DESTROY on sub-JIT SV return still returns mortal copy cleanly');
    like($warned, qr/boom-in-destroy/, 'P0-2: throwing DESTROY warning captured cleanly');
}

# P0-3: Prologue UAF guard after undef &callee with external lexical
{
    my $ext_acc = 100;
    sub p03_bump { $ext_acc++; return $ext_acc; }

    my $run = sub ($n) {
        my $s = 0;
        for my $i (1 .. $n) {
            $s += p03_bump();
        }
        return $s;
    };

    my $r1 = $run->(5);
    my $r2 = $run->(5);
    my $r3 = $run->(5);
    is($ext_acc, 115, 'P0-3: stateful callee compiled and incremented ext_acc');

    undef &p03_bump;
    my $ok = eval { $run->(2); 1 };
    my $err = $@;
    ok(!$ok && $err =~ /Undefined subroutine/,
       'P0-3: undef &callee bails out cleanly before touching ext_sv');
}

# P0-4: Loop-local JT_SV copies by value (no aliasing, no UAF on delete, cleared on exit)
{
    my $outer = "base";
    my $res = "";
    for my $r (1 .. 4) {
        for my $i (1 .. 3) {
            my $tmp = $outer;
            $tmp .= ":$i";
            $res .= $tmp . ";";
        }
    }
    is($outer, "base", 'P0-4: mutating loop-local SV copy does not mutate outer');
    is($res, ("base:1;base:2;base:3;" x 4), 'P0-4: loop-local SV concat produced exact result');

    my $s = "first";
    my $seen = "";
    for my $r (1 .. 4) {
        $s = "first";
        for my $i (1 .. 2) {
            my $old = $s;
            $s = "xyz";
            $seen .= $old . ",";
        }
    }
    is($seen, ("first,xyz," x 4), 'P0-4: loop-local SV snapshot unaffected by later write to source');

    my $del_out = "";
    for my $r (1 .. 4) {
        my %h = (k1 => "alpha", k2 => "beta", k3 => "gamma");
        for my $k (qw(k1 k2 k3)) {
            my $x = $h{$k};
            delete $h{$k};
            $del_out .= $x . "|";
        }
    }
    is($del_out, ("alpha|beta|gamma|" x 4), 'P0-4: loop-local SV survives delete of source hash entry');

    package TrackClear {
        our $ALIVE = 0;
        sub new ($class) { $ALIVE++; bless {}, $class }
        sub DESTROY ($self) { $ALIVE-- }
    }
    {
        my @objs = map { TrackClear->new } 1 .. 4;
        my $cnt = 0;
        for my $r (1 .. 4) {
            for my $i (0 .. 3) {
                my $loc = $objs[$i];
                $cnt++ if defined $loc;
            }
        }
        is($cnt, 16, 'P0-4: loop-local object ref read works');
        @objs = ();
        is($TrackClear::ALIVE, 0, 'P0-4: loop-local SV pad slot cleared on normal loop exit');
    }
}

# P0-5: Two inlined substr calls in same expression must not clobber each other
{
    sub p05_first ($str) { return substr($str, 0, 1); }

    my @pairs = (["apple", "apricot"], ["apple", "banana"], ["cat", "car"], ["dog", "elk"]);
    my $eq_cnt = 0;
    my $cat = "";
    for my $r (1 .. 4) {
        $eq_cnt = 0;
        $cat = "";
        for my $p (@pairs) {
            $eq_cnt++ if p05_first($p->[0]) eq p05_first($p->[1]);
            $cat .= p05_first($p->[0]) . p05_first($p->[1]);
        }
    }
    is($eq_cnt, 2, 'P0-5: two inlined substr calls in eq use distinct scratch SVs');
    is($cat, 'aaabccde', 'P0-5: two inlined substr calls in concat preserve both results');
}

# P0-6: Recursive caller CvDEPTH >= 2 sharing lexical with inner sub
{
    my $res = "";
    sub p06_outer ($d) {
        my $s = "d$d";
        no warnings 'closure';
        sub p06_bump { $s .= "!"; return $s; }
        if ($d > 1) {
            p06_outer($d - 1);
        }
        for my $i (1 .. 3) {
            $res .= p06_bump() . "|";
        }
    }
    p06_outer(2);
    # p06_bump is bound to the first invocation's $s (d2)
    is($res, "d2!|d2!!|d2!!!|d2!!!!|d2!!!!!|d2!!!!!!|",
       'P0-6: recursive caller CvDEPTH >= 2 guards pad slot identity against ext_sv');
}

# P0-7: refaliasing with stacked multiconcat and read-only unboxed var
{
    use experimental 'refaliasing';
    my @arr = (10, 20);
    my $x = 10;
    \$x = \$arr[0];
    my $seen = "";
    for my $r (1 .. 4) {
        $arr[0] = 10;
        for my $i (1 .. 3) {
            $arr[0] = "${i}0";
            $seen .= $x . ",";
        }
    }
    is($seen, ("10,20,30," x 4), 'P0-7: stacked multiconcat respects refaliasing on unboxed var');

    my %h = (k => 5);
    my $ro = 5;
    \$ro = \$h{k};
    my $sum = 0;
    for my $r (1 .. 4) {
        $h{k} = 5;
        for my $i (1 .. 3) {
            $h{k} = 99 if $i == 2;
            $sum += $ro;
        }
    }
    is($sum, (5 + 99 + 99) * 4, 'P0-7: read-only unboxed var aliased to mutated hash element stays exact');
}

# P0-8: Stacked SV lval += and stateful callee inside open mark (push)
{
    my %h = (k => 0);
    my @out;
    for my $r (1 .. 4) {
        $h{k} = 0;
        @out = ();
        for my $i (1 .. 5) {
            push @out, ($h{k} += 1);
        }
    }
    is($h{k}, 5, 'P0-8: stacked SV lval += inside push runs once per iteration');
    is_deeply(\@out, [1, 2, 3, 4, 5], 'P0-8: push collected exact incremented values');

    my $st = "a";
    sub p08_mutate { $st = "b"; return $st; }
    my @out2;
    for my $r (1 .. 4) {
        $st = "a";
        @out2 = ();
        for my $i (1 .. 3) {
            push @out2, p08_mutate();
        }
    }
    is_deeply(\@out2, ["b", "b", "b"], 'P0-8: stateful SV callee inside push works safely');
}

# P0-9: Dualvar truthiness in sub-JIT & JIR_SELECT_DEFINED_IV with IV+NV dualvar
{
    my sub sub_truth ($x) {
        return $x ? 1 : 0;
    }
    for my $i (1 .. 5) {
        is(sub_truth(1), 1, "P0-9: warm sub_truth $i") if $i == 5;
        sub_truth(1) if $i < 5;
    }
    is(sub_truth(dualvar(0, "abc")), 1, 'P0-9: sub-JIT truthiness respects POK over IV=0');
    is(sub_truth(dualvar(1, "")),    0, 'P0-9: sub-JIT truthiness respects empty POK over IV=1');
    is(sub_truth(dualvar(1, "0")),   0, 'P0-9: sub-JIT truthiness respects "0" POK over IV=1');
    is(sub_truth(!!0),               0, 'P0-9: sub-JIT truthiness handles PL_sv_no');
    is(sub_truth(!!1),               1, 'P0-9: sub-JIT truthiness handles PL_sv_yes');

    my $nv_zero = 0.5;
    my @vals = (1, 2, $nv_zero, undef, 4);
    my $dor_sum = 0;
    for my $r (1 .. 4) {
        $dor_sum = 0;
        for my $v (@vals) {
            my $d = $v // 10;
            $dor_sum += $d;
        }
    }
    is($dor_sum, 17.5, 'P0-9: defined-or with NV does not truncate to IV');
}

# P0-10 & P2-1: Sub-JIT short-circuit boolean PHI and ternary returns
{
    my sub nand2 ($a, $b) {
        return !($a && $b) ? 1 : 0;
    }
    my sub nor2 ($a, $b) {
        return !($a || $b) ? 1 : 0;
    }
    my sub tern_ret ($x) {
        $x ? 10 : 20;
    }
    my sub or_val ($a, $b) {
        $a || $b;
    }

    for my $r (1 .. 5) {
        is(nand2(1, 1), 0, 'P0-10: !($a && $b) with (1,1) == 0') if $r == 5;
        is(nand2(1, 0), 1, 'P0-10: !($a && $b) with (1,0) == 1') if $r == 5;
        is(nand2(0, 1), 1, 'P0-10: !($a && $b) with (0,1) == 1') if $r == 5;
        is(nor2(0, 0),  1, 'P0-10: !($a || $b) with (0,0) == 1') if $r == 5;
        is(nor2(0, 1),  0, 'P0-10: !($a || $b) with (0,1) == 0') if $r == 5;
        is(nor2(1, 0),  0, 'P0-10: !($a || $b) with (1,0) == 0') if $r == 5;
        is(tern_ret(1), 10, 'P2-1: ternary return true arm') if $r == 5;
        is(tern_ret(0), 20, 'P2-1: ternary return false arm') if $r == 5;
        is(or_val(7, 9), 7, 'P0-10: short-circuit || returns LHS when true') if $r == 5;
        is(or_val(0, 9), 9, 'P0-10: short-circuit || returns RHS when false') if $r == 5;
        if ($r < 5) {
            nand2(1, 1); nand2(1, 0);
            nor2(0, 0); nor2(1, 0);
            tern_ret(1); tern_ret(0);
            or_val(7, 9); or_val(0, 9);
        }
    }
}

# P0-11: Exact 64-bit IV precision (> 2^53) in sub-JIT and loops
{
    my $big = (1 << 53) + 1; # 9007199254740993
    my $big_f = 9007199254740992.0;

    my sub mixed_ret ($x) {
        return $x + 1 if $x > 0;
        return 1.5;
    }
    for my $i (1 .. 5) { mixed_ret(5); }
    is(mixed_ret($big), $big + 1, 'P0-11: sub-JIT mixed IV/NV return keeps 64-bit IV precision');

    my sub neg_with_float ($x) {
        return -$x if $x > 0;
        return 0.5;
    }
    for my $i (1 .. 5) { neg_with_float(5); }
    is(neg_with_float($big), -$big, 'P0-11: sub-JIT negate keeps 64-bit IV precision');

    my $big_i = (1 << 53); # 9007199254740992 (IV)
    my @bigs = (1, 2, $big);
    my $eq_hits = 0;
    my $f_noise = 0.5;
    for my $r (1 .. 4) {
        $eq_hits = 0;
        for my $v (@bigs) {
            $eq_hits++ if $v == $big_i;
            $f_noise += 0.25 if $v < 0;
        }
    }
    is($eq_hits, 0, 'P0-11: loop 64-bit IV == IV comparison does not falsely round to double');

    my %bh = (a => $big);
    for my $r (1 .. 4) {
        $bh{a} = $big;
        for my $i (1 .. 3) {
            my $tmp = $bh{a}++ + $f_noise;
        }
    }
    is($bh{a}, $big + 3, 'P0-11: loop SV ++ on >2^53 IV keeps exact 64-bit IV precision');
}

# P0-12: Sub with prefix statement before mid-sub my ($a, $b) = @_
{
    my $prefix_calls = 0;
    sub p12_mid_padrange {
        $prefix_calls++;
        my ($n) = @_;
        return 0 if $n <= 0;
        return 1 + p12_mid_padrange($n - 1);
    }
    my $v = 0;
    for my $r (1 .. 5) {
        $prefix_calls = 0;
        $v = p12_mid_padrange(4);
    }
    is($v, 4, 'P0-12: recursive sub with prefix before padrange returns exact value');
    is($prefix_calls, 5, 'P0-12: prefix statement executed on every recursive call');
}

# P1-1: Shared qr// matched outside and inside JIT loop preserves outer $&
{
    my $re = qr/[a-z]/;
    "Z9q" =~ $re;
    is($&, 'q', 'P1-1: outer qr// match set $& = q');

    my @xs = ("a", "b", "c", "d", "e");
    my $m = 0;
    for my $r (1 .. 4) {
        for my $s (@xs) {
            $m++ if $s =~ $re;
        }
    }
    is($m, 20, 'P1-1: JIT qr// loop matched all elements');
    is($&, 'q', 'P1-1: outer $& on shared qr// untouched after JIT loop');
}

# P1-2: Nested block PL_curpm scoping inside JIT loop with regex + cold exit
{
    my $leaked = "";
    my @xs = ("a", "b", "c", "d");
    for my $r (1 .. 4) {
        $leaked = "";
        for my $s (@xs) {
            {
                my $ok = ($s =~ /[a-z]/);
            }
            if ($s eq "d") {
                $leaked = defined($&) ? $& : "UNDEF";
            }
        }
    }
    is($leaked, "UNDEF", 'P1-2: regex match inside nested block does not leak $& to outer cold exit');
}

# P1-3: Long scalar pop/shift/delete loop keeps PL_tmps_stack bounded
{
    my @arr = (1 .. 50000);
    my $cnt = 0;
    for my $i (1 .. 50000) {
        my $v = pop @arr;
        $cnt++ if defined $v;
    }
    is($cnt, 50000, 'P1-3: 50000-iteration scalar pop loop completes cleanly');
    is(scalar(@arr), 0, 'P1-3: array emptied completely');
}

# P1-4: Stacked OP_MULTICONCAT with OPpMULTICONCAT_APPEND
{
    my %h = (k => "S");
    my @a = ("A");
    for my $r (1 .. 4) {
        $h{k} = "S";
        $a[0] = "A";
        for my $i (1 .. 3) {
            $h{k} .= ":$i";
            $a[0] .= "-$i";
        }
    }
    is($h{k}, "S:1:2:3", 'P1-4: stacked hash multiconcat .= produces exact string');
    is($a[0], "A-1-2-3", 'P1-4: stacked array multiconcat .= produces exact string');
}

# P1-5: String-returning inlined callee containing/receiving float
{
    sub p15_tag ($f) {
        return $f > 0.5 ? "hi" : "lo";
    }
    my @fs = (0.1, 0.9, 0.2, 0.8);
    my $out = "";
    for my $r (1 .. 4) {
        $out = "";
        for my $f (@fs) {
            my $t = p15_tag($f);
            $out .= $t . ",";
        }
    }
    is($out, "lo,hi,lo,hi,", 'P1-5: string-returning callee with float arg/const is typed JT_SV');
}

# P2-2: Signatured 0-arg callee and void-returning callee in scalar context
{
    my $z = 0;
    sub p22_zero () { return ++$z; }
    sub p22_void () { $z++; return; }

    my $sum = 0;
    for my $r (1 .. 4) {
        for my $i (1 .. 5) {
            $sum += p22_zero();
        }
    }
    is($z, 20, 'P2-2: 0-arg signatured callee sub foo () inlined and executed');
    is($sum, 210, 'P2-2: 0-arg signatured callee returned exact sum');

    my $undef_cnt = 0;
    for my $r (1 .. 4) {
        for my $i (1 .. 3) {
            my $v = p22_void();
            $undef_cnt++ if !defined $v;
        }
    }
    is($undef_cnt, 12, 'P2-2: void-returning callee in scalar context returns undef');
}

# P2-3: Sub-JIT signal delivery does not bump deopt_count/disable region
{
    sub p23_fib ($n) {
        return $n if $n < 2;
        return p23_fib($n - 1) + p23_fib($n - 2);
    }
    for my $i (1 .. 4) { p23_fib(10); }
    my $d_before = Perl::JIT::stats()->{entry_bailouts};
    my $sig_hits = 0;
    local $SIG{ALRM} = sub { $sig_hits++ };
    ualarm(1000);
    my $f = p23_fib(30);
    ualarm(0);
    is($f, 832040, 'P2-3: recursive sub-JIT returns exact fib(30) across SIGALRM');
    ok($sig_hits >= 1, 'P2-3: SIGALRM delivered during recursive sub-JIT');
    is(Perl::JIT::stats()->{entry_bailouts}, $d_before,
       'P2-3: SIGALRM during sub-JIT did not charge entry_bailouts');
}

done_testing();
