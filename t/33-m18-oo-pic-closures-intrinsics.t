use v5.44;
use strict;
use warnings;
use Test::More;
use Scalar::Util ();
use Perl::JIT;

sub run_warm {
    my ($fn, $n) = @_;
    my $last;
    for my $iter (1 .. $n) {
        $last = $fn->($iter);
    }
    return $last;
}

# ---------------------------------------------------------------------------
# 1. 2-entry inline Method PIC + Pattern B polymorphism sampling
# ---------------------------------------------------------------------------
{
    package M18::Base;
    sub new ($class, $v) { return bless { v => $v }, $class; }
    sub base_val ($self) { return $self->{v}; }

    package M18::SubA;
    our @ISA = ('M18::Base');
    sub calc ($self, $k) {
        my $v = $self->{v};
        return $v * $k + 1;
    }

    package M18::SubB;
    our @ISA = ('M18::Base');
    sub calc ($self, $k) {
        my $v = $self->{v};
        return $v * $k + 100;
    }

    package M18::SubC;
    our @ISA = ('M18::Base');
    sub calc ($self, $k) {
        my $v = $self->{v};
        return $v * $k + 1000;
    }

    package main;

    my @poly2;
    for my $i (1 .. 40) {
        push @poly2, ($i & 1) ? M18::SubA->new($i) : M18::SubB->new($i);
    }

    sub m18_pic2_loop {
        my ($arr, $k) = @_;
        my $sum = 0;
        for my $o (@$arr) {
            $sum += $o->calc($k);
        }
        return $sum;
    }

    # Expected: sum(i*3 for 1..40) + 20*1 + 20*100 = 820*3 + 2020 = 4480
    my $expected2 = 4480;
    my $st_before = Perl::JIT::stats();
    my $r_first = m18_pic2_loop(\@poly2, 3);
    is($r_first, $expected2, '2-class polymorphic loop cold run matches');

    my $r_hot = run_warm(sub { m18_pic2_loop(\@poly2, 3) }, 120);
    my $st_after = Perl::JIT::stats();
    is($r_hot, $expected2, '2-class polymorphic loop hot run matches');
    ok($st_after->{regions_compiled} > $st_before->{regions_compiled},
       '2-class polymorphic loop and methods compiled');

    # After warmup, additional runs on alternating classes must have 0 mid-deopts
    my $st_mid0 = Perl::JIT::stats();
    for (1 .. 30) {
        is(m18_pic2_loop(\@poly2, 3), $expected2, 'steady 2-class PIC iteration') if $_ == 30;
    }
    my $st_mid1 = Perl::JIT::stats();
    is($st_mid1->{mid_deopts} - $st_mid0->{mid_deopts}, 0,
       'zero mid-deopts on steady 2-entry inline Method PIC');

    # 3rd-class megamorphic fallback: mix SubA, SubB, SubC
    my @poly3 = (M18::SubA->new(2), M18::SubB->new(3), M18::SubC->new(4));
    # (2*2+1) + (3*2+100) + (4*2+1000) = 5 + 106 + 1008 = 1119
    my $r3 = m18_pic2_loop(\@poly3, 2);
    is($r3, 1119, '3-class megamorphic fallback produces exact result');
    for (1 .. 80) {
        $r3 = m18_pic2_loop(\@poly3, 2);
    }
    is($r3, 1119, '3-class megamorphic fallback stays exact across repeated runs');
}

# ---------------------------------------------------------------------------
# 2. Method PIC invalidations (@ISA, parent redef, child override, undef &sub)
# ---------------------------------------------------------------------------
{
    package M18::InvParent1;
    sub tag ($self) { return $self->{v} + 10; }

    package M18::InvParent2;
    sub tag ($self) { return $self->{v} + 200; }

    package M18::InvChildA;
    our @ISA = ('M18::InvParent1');

    package M18::InvChildB;
    our @ISA = ('M18::InvParent1');
    sub tag ($self) { return $self->{v} + 50; }

    package main;

    my @inv_objs = (
        bless({ v => 1 }, 'M18::InvChildA'),
        bless({ v => 2 }, 'M18::InvChildB'),
    );

    sub m18_inv_loop {
        my ($arr) = @_;
        my $sum = 0;
        for my $o (@$arr) {
            $sum += $o->tag();
        }
        return $sum;
    }

    # Initial: (1+10) + (2+50) = 63
    my $v0 = run_warm(sub { m18_inv_loop(\@inv_objs) }, 120);
    is($v0, 63, 'PIC invalidation baseline (ChildA inherits Parent1, ChildB overrides)');

    # 2a. Parent method redefinition
    {
        no warnings 'redefine';
        *M18::InvParent1::tag = sub ($self) { return $self->{v} + 30; };
    }
    # Now: (1+30) + (2+50) = 83
    is(m18_inv_loop(\@inv_objs), 83, 'PIC invalidates immediately on parent method redefine');
    is(run_warm(sub { m18_inv_loop(\@inv_objs) }, 80), 83, 'PIC re-populates after parent redefine');

    # 2b. @ISA mutation on ChildA
    @M18::InvChildA::ISA = ('M18::InvParent2');
    # Now: (1+200) + (2+50) = 253
    is(m18_inv_loop(\@inv_objs), 253, 'PIC invalidates immediately on @ISA mutation');
    is(run_warm(sub { m18_inv_loop(\@inv_objs) }, 80), 253, 'PIC re-populates after @ISA mutation');

    # 2c. Child override added on ChildA
    *M18::InvChildA::tag = sub ($self) { return $self->{v} + 700; };
    # Now: (1+700) + (2+50) = 753
    is(m18_inv_loop(\@inv_objs), 753, 'PIC invalidates immediately on new child override');
    is(run_warm(sub { m18_inv_loop(\@inv_objs) }, 80), 753, 'PIC re-populates after child override');

    # 2d. undef &ChildA::tag invalidates PIC (must throw Undefined subroutine)
    undef &M18::InvChildA::tag;
    eval { m18_inv_loop(\@inv_objs) };
    like($@, qr/Undefined subroutine/,
         'PIC invalidates immediately on undef &sub and throws Undefined subroutine');

    # 2e. delete $ChildA::{tag} removes stub so inheritance from InvParent2 resumes
    delete $M18::InvChildA::{tag};
    # Now: (1+200) + (2+50) = 253
    is(m18_inv_loop(\@inv_objs), 253,
       'PIC invalidates immediately on delete $Pkg::{sub} and resumes inheritance');
    is(run_warm(sub { m18_inv_loop(\@inv_objs) }, 80), 253,
       'PIC re-populates cleanly after delete $Pkg::{sub}');
}

# ---------------------------------------------------------------------------
# 3. CvCLONED closures (Moo/Mojo-style methods, direct factories, destruction,
#    recursion, and exception unwind)
# ---------------------------------------------------------------------------
{
    sub m18_make_accessor {
        my ($key, $scale, $bias) = @_;
        return sub ($self) {
            my $v = $self->{$key};
            return $v * $scale + $bias;
        };
    }

    package M18::MooObj;
    sub new ($class, $x, $y) { return bless { x => $x, y => $y }, $class; }
    {
        no warnings 'once';
        *M18::MooObj::gx = main::m18_make_accessor('x', 2, 1);
        *M18::MooObj::gy = main::m18_make_accessor('y', 10, 5);
    }

    package main;

    my @moos = map { M18::MooObj->new($_, $_ + 1) } (1 .. 10);

    sub m18_moo_driver {
        my ($arr) = @_;
        my $sum = 0;
        for my $o (@$arr) {
            $sum += $o->gx() + $o->gy();
        }
        return $sum;
    }

    # For each i=1..10: (2*i + 1) + (10*(i+1) + 5) = 12*i + 16
    # Sum = 12*55 + 160 = 820
    my $m_hot = run_warm(sub { m18_moo_driver(\@moos) }, 120);
    is($m_hot, 820, 'Moo-style CvCLONED closure methods read distinct captured lexicals');

    # Direct CvCLONED closures sharing ONE CvROOT
    sub m18_make_affine {
        my ($m, $b) = @_;
        return sub ($x) {
            my $t = $x * $m;
            return $t + $b;
        };
    }

    {
        my $clone_a = m18_make_affine(3, 7);
        my $clone_b = m18_make_affine(5, 11);

        # Warm both clones
        my ($ra, $rb);
        for my $i (1 .. 120) {
            $ra = $clone_a->(4);
            $rb = $clone_b->(4);
        }
        is($ra, 19, 'CvCLONED direct closure A returns 4*3+7 = 19');
        is($rb, 31, 'CvCLONED direct closure B returns 4*5+11 = 31');

        # Destroy Clone A while Clone B continues executing!
        undef $clone_a;
        my $rb_after = 0;
        for my $i (1 .. 120) {
            $rb_after += $clone_b->(2);
        }
        is($rb_after, 120 * 21, 'CvCLONED clone B survives destruction of sibling clone A');
    }

    # Named installed CvCLONED subs called directly from a hot loop
    {
        *m18_cl_add10 = m18_make_affine(1, 10);
        *m18_cl_add50 = m18_make_affine(1, 50);

        sub m18_direct_cloned_loop {
            my $sum = 0;
            for my $i (1 .. 10) {
                $sum += m18_cl_add10($i) + m18_cl_add50($i);
            }
            return $sum;
        }

        # Sum(i+10 + i+50 for 1..10) = 2*55 + 600 = 710
        is(run_warm(\&m18_direct_cloned_loop, 120), 710,
           'named CvCLONED direct calls in loop dispatch with distinct pads');
    }

    # Recursive CvCLONED closure + exception unwind
    {
        sub m18_make_rec {
            my ($step, $boom) = @_;
            my $fn;
            $fn = sub ($n) {
                die "boom:$n\n" if $n == $boom;
                return $step if $n <= 0;
                return $step + $fn->($n - 1);
            };
            return $fn;
        }

        my $rec1 = m18_make_rec(2, -99);
        my $rec2 = m18_make_rec(5, 2);

        my $r1;
        for (1 .. 120) {
            $r1 = $rec1->(5);
        }
        is($r1, 12, 'recursive CvCLONED closure computes 6*2 = 12');

        my $err = '';
        for (1 .. 80) {
            eval { $rec2->(4) };
            $err = $@;
        }
        is($err, "boom:2\n", 'exception unwind from recursive CvCLONED closure is clean');
        is($rec1->(3), 8, 'sibling CvCLONED closure still works after exception unwind');
        undef $rec1;
        undef $rec2;
    }
}

# ---------------------------------------------------------------------------
# 4. Perl 5.44 OP_ISA across Loop JIT, Stateless Sub-JIT, and Stateful Sub-JIT
# ---------------------------------------------------------------------------
{
    package M18::Animal;
    sub new ($class) { return bless {}, $class; }

    package M18::Dog;
    our @ISA = ('M18::Animal');

    package M18::Cat;
    our @ISA = ('M18::Animal');

    package M18::CustomIsa;
    sub new ($class, $ans) { return bless { ans => $ans }, $class; }
    sub isa ($self, $cls) { return $cls eq 'M18::Magic' ? $self->{ans} : 0; }

    package M18::TiedCls;
    our $FETCHES = 0;
    sub TIESCALAR { bless {}, shift }
    sub FETCH { $FETCHES++; return 'M18::Animal' }

    package main;

    my $dog = M18::Dog->new();
    my $cat = M18::Cat->new();
    my $raw = { a => 1 };
    my $str = 'M18::Dog';
    my $num = 42;
    my $und = undef;
    my @mix = ($dog, $cat, $raw, $str, $num, $und);

    # 4a. Loop JIT OP_ISA (const class + dynamic class)
    sub m18_isa_loop {
        my ($arr, $dyn_cls) = @_;
        my ($c_dog, $c_ani, $c_dyn) = (0, 0, 0);
        for my $x (@$arr) {
            $c_dog++ if $x isa M18::Dog;
            $c_ani++ if $x isa M18::Animal;
            $c_dyn++ if $x isa $dyn_cls;
        }
        return "$c_dog:$c_ani:$c_dyn";
    }
    my $st_isa0 = Perl::JIT::stats();
    is(run_warm(sub { m18_isa_loop(\@mix, 'M18::Cat') }, 120), '1:2:1',
       'Loop JIT OP_ISA: exact, inherited, non-ref, string, int, undef, dynamic');
    my $st_isa1 = Perl::JIT::stats();
    ok($st_isa1->{regions_compiled} > $st_isa0->{regions_compiled},
       'Loop JIT OP_ISA actually compiled');

    # 4b. Stateless Sub-JIT OP_ISA
    sub m18_isa_stateless ($x) {
        return ($x isa M18::Animal) ? 1 : 0;
    }
    sub m18_isa_stateless_drv {
        my ($arr) = @_;
        my $cnt = 0;
        for my $x (@$arr) {
            $cnt += m18_isa_stateless($x);
        }
        return $cnt;
    }
    is(run_warm(sub { m18_isa_stateless_drv(\@mix) }, 120), 2,
       'Stateless Sub-JIT OP_ISA matches exact/inherited/non-obj');

    # 4c. Stateful Sub-JIT OP_ISA (uses outer counter to route to stateful sub-JIT)
    {
        my $ss_hits = 0;
        sub m18_isa_stateful {
            my ($x, $cls) = @_;
            $ss_hits++;
            my $a = ($x isa M18::Dog) ? 10 : 0;
            my $b = ($x isa $cls)     ? 1  : 0;
            return $a + $b;
        }
        my $tot = 0;
        for (1 .. 100) {
            $tot = 0;
            for my $x (@mix) {
                $tot += m18_isa_stateful($x, 'M18::Animal');
            }
        }
        # dog: 10+1=11, cat: 0+1=1, rest: 0 => 12
        is($tot, 12, 'Stateful Sub-JIT OP_ISA matches exact, inherited, and dynamic');
        ok($ss_hits >= 600, 'Stateful Sub-JIT OP_ISA executed expected iterations');
    }

    # 4d. Custom ->isa() override MUST deopt cleanly and invoke overridden isa()
    {
        my $c1 = M18::CustomIsa->new(1);
        my $c0 = M18::CustomIsa->new(0);
        my @cust = ($dog, $c1, $c0);
        sub m18_isa_custom_loop {
            my ($arr) = @_;
            my $cnt = 0;
            for my $x (@$arr) {
                $cnt++ if $x isa M18::Magic;
            }
            return $cnt;
        }
        is(run_warm(sub { m18_isa_custom_loop(\@cust) }, 100), 1,
           'OP_ISA custom ->isa() override deopts cleanly and returns override result');
    }

    # 4e. Tied class name scalar: FETCH must NOT fire for non-objects, MUST fire for objects
    {
        tie my $tcls, 'M18::TiedCls';
        $M18::TiedCls::FETCHES = 0;
        my @non_objs = (42, 'M18::Animal', undef, {});
        sub m18_isa_tied_loop {
            my ($arr) = @_;
            my $cnt = 0;
            for my $x (@$arr) {
                $cnt++ if $x isa $tcls;
            }
            return $cnt;
        }
        is(run_warm(sub { m18_isa_tied_loop(\@non_objs) }, 80), 0,
           'OP_ISA with tied RHS on non-objects returns 0');
        is($M18::TiedCls::FETCHES, 0,
           'OP_ISA does not FETCH tied RHS when LHS is not a blessed object');
        is(m18_isa_tied_loop([$dog]), 1,
           'OP_ISA with tied RHS on blessed object deopts and evaluates FETCH');
        ok($M18::TiedCls::FETCHES > 0,
           'OP_ISA invoked tied RHS FETCH for blessed object');
    }
}

# ---------------------------------------------------------------------------
# 5. Perl 5.44 OP_BLESSED & OP_REFTYPE (builtin + Scalar::Util) across all
#    3 compilers, plus feature 'class', tied scalars, and paired non-aliasing
# ---------------------------------------------------------------------------
{
    use feature 'class';
    no warnings 'experimental::class';
    class M18::Corinna {
        field $x :param = 1;
        method x () { return $x; }
    }

    package M18::TiedObj;
    our $FETCHES = 0;
    sub TIESCALAR { my ($c, $v) = @_; bless \$v, $c }
    sub FETCH { $FETCHES++; return ${$_[0]} }

    package main;

    my $dog  = M18::Dog->new();
    my $cat  = M18::Cat->new();
    my $cor  = M18::Corinna->new(x => 7);
    my $href = { a => 1 };
    my $aref = [1, 2];
    my $sref = \42;
    my $cref = sub { 1 };
    my @vals = ($dog, $cat, $cor, $href, $aref, $sref, $cref, 99, 'hi', undef);

    # 5a. Loop JIT: Scalar::Util::blessed & Scalar::Util::reftype (padsv sM)
    sub m18_br_loop_su {
        my ($arr) = @_;
        my @out;
        for my $v (@$arr) {
            my $b = Scalar::Util::blessed($v) // '-';
            my $r = Scalar::Util::reftype($v) // '-';
            push @out, "$b/$r";
        }
        return join(',', @out);
    }

    my $exp_br = 'M18::Dog/HASH,M18::Cat/HASH,M18::Corinna/OBJECT,'
               . '-/HASH,-/ARRAY,-/SCALAR,-/CODE,-/-,-/-,-/-';
    my $st_br0 = Perl::JIT::stats();
    is(run_warm(sub { m18_br_loop_su(\@vals) }, 120), $exp_br,
       'Loop JIT Scalar::Util::blessed/reftype match all types including OBJECT');
    my $st_br1 = Perl::JIT::stats();
    ok($st_br1->{regions_compiled} > $st_br0->{regions_compiled},
       'Loop JIT Scalar::Util::blessed/reftype actually compiled');

    # 5b. Loop JIT: builtin::blessed & builtin::reftype on $_ (gvsv)
    sub m18_br_loop_builtin_defgv {
        my ($arr) = @_;
        my $b_cnt = 0;
        my $h_cnt = 0;
        for (@$arr) {
            $b_cnt++ if defined(builtin::blessed($_));
            my $rt = builtin::reftype($_);
            $h_cnt++ if defined($rt) && $rt eq 'HASH';
        }
        return "$b_cnt:$h_cnt";
    }
    # blessed: dog, cat, cor => 3; HASH: dog, cat, href => 3
    is(run_warm(sub { m18_br_loop_builtin_defgv(\@vals) }, 120), '3:3',
       'Loop JIT builtin::blessed/reftype on $_ work cleanly');

    # 5c. Paired expressions: blessed($a) eq blessed($b) & reftype($a) eq reftype($b)
    sub m18_paired_loop {
        my ($a, $b) = @_;
        my ($same_b, $same_r) = (0, 0);
        for my $i (1 .. 10) {
            my $ba = builtin::blessed($a);
            my $bb = builtin::blessed($b);
            $same_b++ if defined($ba) && defined($bb) && $ba eq $bb;
            my $ra = builtin::reftype($a);
            my $rb = builtin::reftype($b);
            $same_r++ if defined($ra) && defined($rb) && $ra eq $rb;
        }
        return "$same_b:$same_r";
    }
    is(run_warm(sub { m18_paired_loop($dog, $cat) }, 120), '0:10',
       'Loop JIT paired blessed/reftype have zero buffer aliasing (dog vs cat)');
    is(run_warm(sub { m18_paired_loop($dog, $dog) }, 80), '10:10',
       'Loop JIT paired blessed/reftype match when equal (dog vs dog)');

    # 5d. Stateless Sub-JIT blessed & reftype (including paired non-aliasing)
    sub m18_br_stateless ($a, $b) {
        my $ba = Scalar::Util::blessed($a);
        my $bb = Scalar::Util::blessed($b);
        my $ra = Scalar::Util::reftype($a);
        my $rb = Scalar::Util::reftype($b);
        my $sb = (defined($ba) && defined($bb) && $ba eq $bb) ? 1 : 0;
        my $sr = (defined($ra) && defined($rb) && $ra eq $rb) ? 1 : 0;
        return $sb * 10 + $sr;
    }
    sub m18_br_stateless_drv {
        my ($a, $b) = @_;
        my $s = 0;
        for my $i (1 .. 10) {
            $s += m18_br_stateless($a, $b);
        }
        return $s;
    }
    is(run_warm(sub { m18_br_stateless_drv($dog, $cat) }, 120), 10,
       'Stateless Sub-JIT paired blessed/reftype have zero scratch aliasing');
    is(run_warm(sub { m18_br_stateless_drv($dog, $aref) }, 80), 0,
       'Stateless Sub-JIT blessed/reftype handle unblessed ref');
    is(run_warm(sub { m18_br_stateless_drv(42, 'x') }, 80), 0,
       'Stateless Sub-JIT blessed/reftype handle non-ref scalars');

    # 5e. Stateful Sub-JIT blessed & reftype
    {
        my $calls = 0;
        sub m18_br_stateful {
            my ($a, $b) = @_;
            $calls++;
            my $ba = builtin::blessed($a);
            my $bb = builtin::blessed($b);
            my $ra = builtin::reftype($a);
            my $rb = builtin::reftype($b);
            my $r = 0;
            $r += 100 if defined($ba) && defined($bb) && $ba ne $bb;
            $r += 10  if defined($ra) && defined($rb) && $ra eq $rb;
            $r += 1   if !defined($ba) && !defined($ra);
            return $r;
        }
        my ($r_dc, $r_num);
        for (1 .. 120) {
            $r_dc  = m18_br_stateful($dog, $cat);
            $r_num = m18_br_stateful(123, $dog);
        }
        is($r_dc, 110, 'Stateful Sub-JIT paired blessed/reftype (dog vs cat => 110)');
        is($r_num, 1, 'Stateful Sub-JIT blessed/reftype non-ref returns undef');
        ok($calls >= 240, 'Stateful Sub-JIT blessed/reftype executed all calls');
    }

    # 5f. Tied/magic scalar passed to blessed/reftype MUST deopt cleanly and FETCH
    {
        tie my $tobj, 'M18::TiedObj', $dog;
        $M18::TiedObj::FETCHES = 0;
        sub m18_br_tied_loop {
            my $hits = 0;
            for my $i (1 .. 5) {
                my $b = Scalar::Util::blessed($tobj);
                my $r = Scalar::Util::reftype($tobj);
                $hits++ if defined($b) && $b eq 'M18::Dog' && defined($r) && $r eq 'HASH';
            }
            return $hits;
        }
        is(run_warm(\&m18_br_tied_loop, 80), 5,
           'Tied scalar passed to blessed/reftype deopts cleanly and resolves value');
        ok($M18::TiedObj::FETCHES >= 80 * 10,
           'Tied scalar FETCH invoked for every blessed/reftype call');
    }
}

done_testing();
