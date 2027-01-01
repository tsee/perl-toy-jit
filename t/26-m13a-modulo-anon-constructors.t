use v5.44;
use strict;
use warnings;
use Test::More;
use Perl::JIT;

# =====================================================================
# 1. OP_MODULO (non-'use integer' Perl floored modulo)
# =====================================================================
{
    my @cases = (
        [  17,  5,  2 ],
        [ -17,  5,  3 ],
        [  17, -5, -3 ],
        [ -17, -5, -2 ],
        [ -15,  5,  0 ],
        [  15, -5,  0 ],
        [  17, -1,  0 ],
        [ -17, -1,  0 ],
        [   0,  5,  0 ],
        [   0, -5,  0 ],
        [  99, 97,  2 ],
        [ -99, 97, 95 ],
    );
    for my $c (@cases) {
        my ($a, $b, $want) = @$c;
        my $sum = 0;
        for my $i (1 .. 80) {
            my $r = $a % $b;
            $sum += $r;
        }
        is($sum, $want * 80, "OP_MODULO: $a % $b == $want");
    }

    # Varying signed operands in one hot loop
    my ($s_jit, $s_ref) = (0, 0);
    for my $i (-60 .. 60) {
        $s_jit += ($i * 7) % 11;
        $s_jit += ($i * 3) % -7;
    }
    for my $i (-60 .. 60) {
        my $x = $i * 7;
        my $y = $i * 3;
        my $d1 = 11;
        my $d2 = -7;
        $s_ref += ($x % $d1) + ($y % $d2);
    }
    is($s_jit, $s_ref, "OP_MODULO signed sweep matches reference");

    # Compound %=
    my $acc = 0;
    for my $i (1 .. 80) {
        my $v = -$i * 13;
        $v %= 17;
        $acc += $v;
    }
    my $acc_ref = 0;
    for my $i (1 .. 80) {
        my $v = -$i * 13;
        $acc_ref += ($v % 17);
    }
    is($acc, $acc_ref, "OP_MODULO %= matches reference");

    # Divide by zero croaks cleanly
    my $err = '';
    eval {
        my $z = 5;
        my $t = 0;
        for my $i (1 .. 80) {
            $z = 0 if $i == 70;
            $t += $i % $z;
        }
    };
    $err = $@;
    like($err, qr/Illegal modulus zero/, "OP_MODULO by zero throws cleanly");

    # IV_MIN deopt parity
    my $iv_min = -9223372036854775808;
    my $m1_acc = 0;
    my $m3_acc = 0;
    for my $i (1 .. 80) {
        my $a = ($i == 75) ? $iv_min : $i;
        $m1_acc += ($a % -1);
        $m3_acc += ($a % 3);
    }
    my $m3_ref = 0;
    for my $i (1 .. 80) {
        $m3_ref += (($i == 75) ? ($iv_min % 3) : ($i % 3));
    }
    is($m1_acc, 0, "OP_MODULO IV_MIN % -1 == 0");
    is($m3_acc, $m3_ref, "OP_MODULO IV_MIN % 3 deopt matches reference");
}

# =====================================================================
# 2. Leaf-select OP_COND_EXPR inside argument spans
# =====================================================================
{
    my @iv_out;
    my @nv_out;
    my @sv_out;
    my ($va, $vb) = (11, 22);
    my @var_out;
    for my $i (1 .. 80) {
        push @iv_out, ($i % 3 != 0) ? 1 : 0;
        push @nv_out, ($i % 2 == 0) ? 1.5 : 2;
        push @sv_out, ($i % 2 == 0) ? "even" : "odd";
        push @var_out, ($i % 4 == 0) ? $va : $vb;
    }
    is(scalar(@iv_out), 80, "leaf-select IV push count");
    is($iv_out[0], 1, "leaf-select IV i=1 -> 1");
    is($iv_out[2], 0, "leaf-select IV i=3 -> 0");
    is($nv_out[0], 2, "leaf-select mixed IV/NV i=1 -> 2");
    is($nv_out[1], 1.5, "leaf-select mixed IV/NV i=2 -> 1.5");
    is($sv_out[0], "odd", "leaf-select SV i=1 -> odd");
    is($sv_out[1], "even", "leaf-select SV i=2 -> even");
    is($var_out[2], 22, "leaf-select var i=3 -> 22");
    is($var_out[3], 11, "leaf-select var i=4 -> 11");
}

# =====================================================================
# 3. OP_ANONHASH, OP_ANONLIST, OP_BLESS, and DESTROY accounting
# =====================================================================
package M13a::Box {
    our $DESTROYED = 0;
    sub DESTROY ($self) { $DESTROYED++; }
}

{
    $M13a::Box::DESTROYED = 0;
    {
        my @hashes;
        my @lists;
        my @empty_h;
        my @empty_a;
        my @boxes;
        my $dyn_k = "dk";
        my $dyn_cls = "M13a::Box";
        for my $i (1 .. 100) {
            push @hashes, { id => $i, dbl => $i * 2, flag => ($i % 2) ? "y" : "n", $dyn_k => $i + 1 };
            push @lists,  [ $i, $i * 3, ($i % 2) ? 1 : 0 ];
            push @empty_h, {};
            push @empty_a, [];
            push @boxes, bless { n => $i }, ($i % 2) ? "M13a::Box" : $dyn_cls;
        }
        is(scalar(@hashes), 100, "anonhash count");
        is($hashes[49]->{id}, 50, "anonhash const key IV");
        is($hashes[49]->{dbl}, 100, "anonhash expr IV");
        is($hashes[49]->{flag}, "n", "anonhash leaf-select SV");
        is($hashes[49]->{dk}, 51, "anonhash dynamic key");
        is_deeply($lists[4], [5, 15, 1], "anonlist elements");
        is_deeply($empty_h[0], {}, "empty anonhash");
        is_deeply($empty_a[0], [], "empty anonlist");
        is(ref($boxes[0]), "M13a::Box", "bless const class");
        is(ref($boxes[1]), "M13a::Box", "bless dynamic class");
        is($boxes[99]->{n}, 100, "blessed hash contents");
        is($M13a::Box::DESTROYED, 0, "no premature DESTROY while retained in array");
    }
    is($M13a::Box::DESTROYED, 100, "all 100 blessed anonhashes destroyed on scope exit");

    # Discarded blessed anonhash inside loop should be destroyed every iteration
    $M13a::Box::DESTROYED = 0;
    for my $i (1 .. 100) {
        my $tmp = bless { n => $i }, "M13a::Box";
    }
    is($M13a::Box::DESTROYED, 100, "temporary blessed anonhashes destroyed without leak");

    # Tied/magical value inside anonhash & anonlist deopts cleanly
    package M13a::TieScalar {
        sub TIESCALAR { my ($cls, $v) = @_; bless \$v, $cls; }
        sub FETCH { ${$_[0]}++ }
    }
    tie my $tval, 'M13a::TieScalar', 1;
    my @tied_h;
    for my $i (1 .. 80) {
        push @tied_h, { k => $tval };
    }
    is($tied_h[0]->{k}, 1, "tied value in anonhash first FETCH");
    is($tied_h[79]->{k}, 80, "tied value in anonhash 80th FETCH");

    # Invalid bless target croaks cleanly
    my $berr = '';
    eval {
        my @arr = (1 .. 80);
        for my $i (1 .. 80) {
            my $x = ($i == 70) ? 42 : { a => $i };
            my $b = bless $x, "M13a::Box";
        }
    };
    $berr = $@;
    like($berr, qr/Can't bless non-reference value/, "OP_BLESS on non-ref croaks cleanly");
}

# =====================================================================
# 4. Class-method %args & positional constructor inlining
# =====================================================================
package M13a::Rec {
    our $DESTROYED = 0;
    sub new ($class, %args) {
        return bless {
            id     => $args{id}     // 0,
            x      => $args{x}      // 10,
            y      => $args{y}      // 20,
            tag    => $args{tag}    // "none",
            active => $args{active} // 0,
            raw    => $args{raw},
        }, $class;
    }
    sub new_classic {
        my ($class, %args) = @_;
        return bless {
            id => $args{id} // 0,
            x  => $args{x}  // 5,
        }, $class;
    }
    sub new_pos ($class, $id, $x, $y) {
        return bless { id => $id, x => $x, y => $y }, $class;
    }
    sub id     ($self) { return $self->{id}; }
    sub x      ($self) { return $self->{x}; }
    sub y      ($self) { return $self->{y}; }
    sub active ($self) { return $self->{active}; }
    sub norm2  ($self) { return $self->{x} * $self->{x} + $self->{y} * $self->{y}; }
    sub DESTROY ($self) { $DESTROYED++; }
}

package M13a::SubRec {
    our @ISA = ('M13a::Rec');
}

sub m13a_make_pair ($a, $b) {
    return { a => $a, b => $b };
}

{
    # 4a. Full %args constructor with defaults, omitted keys, undef, duplicate keys
    $M13a::Rec::DESTROYED = 0;
    {
        my @objs;
        for my $i (1 .. 100) {
            my $maybe_x = ($i % 5 == 0) ? undef : $i;
            my $maybe_tag = ($i % 3 == 0) ? undef : (($i % 2 == 0) ? "" : "hi");
            push @objs, M13a::Rec->new(
                id     => $i,
                x      => 999,
                x      => $maybe_x,     # duplicate key: last wins!
                tag    => $maybe_tag,   # "" is defined, undef -> "none"
                active => ($i % 3 != 0) ? 1 : 0,
                extra  => $i * 10,      # unused arg
            );
        }
        is(scalar(@objs), 100, "%args ctor object count");
        is(ref($objs[0]), "M13a::Rec", "%args ctor blessed class");
        is($objs[0]->{id}, 1, "%args ctor id");
        is($objs[0]->{x}, 1, "%args ctor duplicate key last-wins defined");
        is($objs[4]->{x}, 10, "%args ctor undef triggers // default 10");
        is($objs[0]->{y}, 20, "%args ctor omitted key uses // default 20");
        ok(!defined($objs[0]->{raw}), "%args ctor omitted key without // is undef");
        is($objs[0]->{tag}, "hi", "%args ctor defined string");
        is($objs[1]->{tag}, "", "%args ctor empty string preserved over // default");
        is($objs[2]->{tag}, "none", "%args ctor undef string triggers // default");
        is($objs[2]->{active}, 0, "%args ctor leaf-select false -> 0");
        is($objs[3]->{active}, 1, "%args ctor leaf-select true -> 1");
        is($M13a::Rec::DESTROYED, 0, "%args ctor no premature DESTROY");
    }
    is($M13a::Rec::DESTROYED, 100, "%args ctor all 100 objects destroyed cleanly");

    # 4b. Classic my ($class, %args) = @_ constructor
    $M13a::Rec::DESTROYED = 0;
    {
        my @objs;
        for my $i (1 .. 80) {
            push @objs, M13a::Rec->new_classic(id => $i);
        }
        is($objs[79]->{id}, 80, "classic %args ctor id");
        is($objs[79]->{x}, 5, "classic %args ctor omitted key default");
    }
    is($M13a::Rec::DESTROYED, 80, "classic %args ctor DESTROY count");

    # 4c. Positional constructor & unblessed hash factory
    $M13a::Rec::DESTROYED = 0;
    {
        my @objs;
        my @pairs;
        for my $i (1 .. 80) {
            push @objs, M13a::Rec->new_pos($i, $i * 2, $i * 3);
            push @pairs, m13a_make_pair($i, $i + 1);
        }
        is(ref($objs[9]), "M13a::Rec", "positional ctor class");
        is_deeply([ $objs[9]->{id}, $objs[9]->{x}, $objs[9]->{y} ], [10, 20, 30], "positional ctor fields");
        is_deeply($pairs[9], { a => 10, b => 11 }, "unblessed hash factory");
    }
    is($M13a::Rec::DESTROYED, 80, "positional ctor DESTROY count");

    # 4d. Inherited constructor + runtime subclass override invalidation
    my sub build_subrecs ($n) {
        my @out;
        for my $i (1 .. $n) {
            push @out, M13a::SubRec->new(id => $i, x => $i + 1, y => $i + 2);
        }
        return \@out;
    }
    $M13a::Rec::DESTROYED = 0;
    {
        my $r1 = build_subrecs(80);
        is(ref($r1->[0]), "M13a::SubRec", "inherited ctor blesses into subclass");
        is($r1->[79]->{x}, 81, "inherited ctor field value");
    }
    is($M13a::Rec::DESTROYED, 80, "inherited ctor DESTROY count");

    # Override M13a::SubRec::new at runtime -> must invalidate JIT guard
    {
        no warnings qw(redefine once);
        *M13a::SubRec::new = sub ($class, %args) {
            return bless { id => $args{id}, x => -1, y => -2, overridden => 1 }, $class;
        };
    }
    $M13a::Rec::DESTROYED = 0;
    {
        my $r2 = build_subrecs(80);
        is(ref($r2->[0]), "M13a::SubRec", "overridden subclass ctor class");
        is($r2->[0]->{x}, -1, "overridden subclass ctor observed after guard invalidation");
        is($r2->[0]->{overridden}, 1, "overridden subclass ctor custom field");
    }
    is($M13a::Rec::DESTROYED, 80, "overridden subclass ctor DESTROY count");

    # 4e. Exact d_hash_oo_pipeline parity
    my $n = 200;
    my @objs;
    for my $i (1 .. $n) {
        push @objs, M13a::Rec->new(
            id     => $i,
            x      => ($i * 7) % 97,
            y      => ($i * 13) % 89,
            active => ($i % 3 != 0) ? 1 : 0,
        );
    }
    my $sum = 0;
    for my $o (@objs) {
        $sum += $o->norm2() if $o->active();
    }
    my $ref_sum = 0;
    for my $i (1 .. $n) {
        next unless $i % 3 != 0;
        my $x = ($i * 7) % 97;
        my $y = ($i * 13) % 89;
        $ref_sum += $x * $x + $y * $y;
    }
    is($sum, $ref_sum, "d_hash_oo_pipeline pattern exact parity");
}

done_testing();
