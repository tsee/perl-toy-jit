use v5.44;
use strict;
use warnings;
use Test::More;
use Perl::JIT;

# M24: Classic Perl 5 method prologs (mixed shift + padrange, non-plain shift
# body handoff, in-body shift in stateful subs), //= / ||= default assignments
# (OP_DORASSIGN / OP_ORASSIGN + backwards SASSIGN), and Perl 5.44 OP_MULTIPARAM
# optional signature defaults (=, //=, ||=).

{
    package M24::Tied;
    sub TIESCALAR { my ($cls, $v) = @_; bless \$v, $cls }
    sub FETCH     { ${$_[0]} }
    sub STORE     { ${$_[0]} = $_[1] }
}

{
    package M24::Obj;
    sub new ($class, %kv) { bless \%kv, $class }

    # 1. Mixed `my $self = shift; my ($a, $b) = @_;` (stateless + stateful)
    sub get_or_default {
        my $self = shift;
        my ($key, $def) = @_;
        return $self->{$key} // $def;
    }
    sub set_pair_stateful {
        my $self = shift;
        my ($k, $v) = @_;
        $v //= 'NONE';
        $self->{$k} = $v;
        return $self->{$k};
    }

    # 2. Non-plain shift after leading shift (`my $x = shift // 10`)
    sub add_shift_default {
        my $self = shift;
        my $x = shift // 10;
        return $self->{base} + $x;
    }

    # 3. Stateful sub with in-body OP_SHIFT + scalar(@_) + cold deopt after shift
    sub dual_shift_stateful {
        my $self = shift;
        return $self->{val} unless @_;
        my $v = shift;
        if (defined($v) && $v eq 'COLD') {
            # Verify deopt materializes @_ shifted by 2 (both $self and $v shifted)
            my $rem = scalar(@_);
            return pack("A*", "COLD:$rem");
        }
        $self->{val} = $v;
        return $self;
    }

    # 4. //= and ||= in both void and scalar contexts
    sub dor_or_assign {
        my ($self, $a, $b) = @_;
        $a //= 10;
        $b ||= 20;
        my $c;
        my $r = ($c //= ($self->{base} + $a));
        return $r + $b;
    }

    # 5. Perl 5.44 signatures with =, //=, ||= optional defaults
    sub sig_eq ($self, $x = 10, $y = $self->{base}) {
        return $x * 100 + $y;
    }
    sub sig_dor ($self, $x //= 7, $y ||= 9) {
        return $self->{base} + $x * 10 + $y;
    }

    # 6. Mojo::Base dual getter/setter (`return $_[0]->{k} if @_ == 1`)
    sub prop {
        return $_[0]->{prop} if @_ == 1;
        $_[0]->{prop} = $_[1];
        return $_[0];
    }
}

# Test 1: Mixed shift + padrange (stateless & stateful)
{
    my $o = M24::Obj->new(base => 5, a => 42, zero => 0);
    my $st0 = Perl::JIT::stats();
    my ($r1, $r2, $r3, $r4);
    for (1 .. 100) {
        $r1 = $o->get_or_default('a', 99);
        $r2 = $o->get_or_default('missing', 99);
        $r3 = $o->set_pair_stateful('k1', undef);
        $r4 = $o->set_pair_stateful('k2', 'OK');
    }
    my $st1 = Perl::JIT::stats();
    is($r1, 42,     'mixed shift+padrange existing key');
    is($r2, 99,     'mixed shift+padrange missing key default');
    is($r3, 'NONE', 'mixed shift+padrange stateful //= default');
    is($r4, 'OK',   'mixed shift+padrange stateful explicit value');
    is($o->{k1}, 'NONE', 'stateful store persisted k1');
    is($o->{k2}, 'OK',   'stateful store persisted k2');
    cmp_ok($st1->{regions_compiled}, '>=', $st0->{regions_compiled} + 2,
           'both mixed shift+padrange methods compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'zero mid-deopts on mixed prologs');
}

# Test 2: Non-plain shift after leading shift (`my $x = shift // 10`)
{
    my $o = M24::Obj->new(base => 7);
    my $st0 = Perl::JIT::stats();
    my ($r1, $r2, $r3);
    for (1 .. 100) {
        $r1 = $o->add_shift_default();
        $r2 = $o->add_shift_default(0);
        $r3 = $o->add_shift_default(15);
    }
    my $st1 = Perl::JIT::stats();
    is($r1, 17, 'shift // 10 uses default when omitted');
    is($r2, 7,  'shift // 10 preserves defined 0');
    is($r3, 22, 'shift // 10 uses explicit arg');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'non-plain shift method compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'zero mid-deopts on shift // 10');
}

# Test 3: Stateful in-body OP_SHIFT + deopt @_ shift count parity
{
    my $o = M24::Obj->new(val => 'INIT');
    my $st0 = Perl::JIT::stats();
    my $got;
    for my $i (1 .. 100) {
        $o->dual_shift_stateful("V$i");
        $got = $o->dual_shift_stateful();
    }
    my $st1 = Perl::JIT::stats();
    is($got, 'V100', 'in-body shift dual getter/setter exact');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'stateful in-body shift method compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'zero mid-deopts on hot path');

    # Trigger cold deopt AFTER 2 shifts (prologue shift + in-body shift) with 2 extra args
    is($o->dual_shift_stateful('COLD', 'extra1', 'extra2'), 'COLD:2',
       'cold deopt after in-body shift preserves exact remaining @_ count');
}

# Test 4: //= and ||= in void and scalar contexts + tied scalar deopt
{
    my $o = M24::Obj->new(base => 3);
    my $st0 = Perl::JIT::stats();
    my ($r1, $r2, $r3, $r4);
    for (1 .. 100) {
        $r1 = $o->dor_or_assign();             # a=10, b=20, c=13 -> 33
        $r2 = $o->dor_or_assign(0, 0);         # a=0,  b=20, c=3  -> 23
        $r3 = $o->dor_or_assign(undef, '');    # a=10, b=20, c=13 -> 33
        $r4 = $o->dor_or_assign(4, 5);         # a=4,  b=5,  c=7  -> 12
    }
    my $st1 = Perl::JIT::stats();
    is($r1, 33, '//= and ||= with omitted args');
    is($r2, 23, '//= preserves 0 while ||= replaces 0');
    is($r3, 33, '//= replaces undef and ||= replaces empty string');
    is($r4, 12, '//= and ||= preserve truthy values');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'dor_or_assign compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'zero mid-deopts on //= and ||=');

    tie my $ta, 'M24::Tied', undef;
    is($o->dor_or_assign($ta, 5), 18, '//= with tied arg falls back cleanly');
}

# Test 5: Perl 5.44 OP_MULTIPARAM optional signature defaults (=, //=, ||=)
{
    my $o = M24::Obj->new(base => 4);
    my $st0 = Perl::JIT::stats();
    my ($a1, $a2, $a3, $a4);
    my ($b1, $b2, $b3, $b4);
    for (1 .. 100) {
        $a1 = $o->sig_eq();              # x=10, y=4 -> 1004
        $a2 = $o->sig_eq(2);             # x=2,  y=4 -> 204
        $a3 = $o->sig_eq(2, 9);          # x=2,  y=9 -> 209
        $a4 = $o->sig_eq(0, 0);          # x=0,  y=0 -> 0 (not defaulted!)

        $b1 = $o->sig_dor();             # x=7, y=9 -> 4+70+9 = 83
        $b2 = $o->sig_dor(undef, 0);     # x=7, y=9 -> 83
        $b3 = $o->sig_dor(0, '');        # x=0, y=9 -> 4+0+9 = 13
        $b4 = $o->sig_dor(3, 5);         # x=3, y=5 -> 4+30+5 = 39
    }
    my $st1 = Perl::JIT::stats();
    is($a1, 1004, 'sig = defaults both omitted params');
    is($a2, 204,  'sig = defaults second omitted param using earlier param');
    is($a3, 209,  'sig = uses both explicit params');
    is($a4, 0,    'sig = preserves explicit 0');
    is($b1, 83,   'sig //= and ||= default omitted params');
    is($b2, 83,   'sig //= defaults undef and ||= defaults 0');
    is($b3, 13,   'sig //= preserves 0 while ||= defaults empty string');
    is($b4, 39,   'sig //= and ||= preserve truthy args');
    cmp_ok($st1->{regions_compiled}, '>=', $st0->{regions_compiled} + 2,
           'both optional-signature methods compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'zero mid-deopts on optional signatures');

    # Too many args must still croak identically to Perl!
    eval { $o->sig_eq(1, 2, 3); };
    like($@, qr/Too many arguments/, 'optional signature too-many-args croaks cleanly');
    # Too few args (0 args) must still croak identically to Perl!
    eval { M24::Obj::sig_eq(); };
    like($@, qr/Too few arguments/, 'optional signature too-few-args croaks cleanly');
}

# Test 6: Mojo::Base dual getter/setter (`return $_[0]->{prop} if @_ == 1`)
{
    my $o = M24::Obj->new(prop => 'init');
    my $st0 = Perl::JIT::stats();
    my $v;
    for my $i (1 .. 100) {
        $o->prop("P$i");
        $v = $o->prop;
    }
    my $st1 = Perl::JIT::stats();
    is($v, 'P100', 'Mojo::Base dual getter/setter exact');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'Mojo::Base dual getter/setter compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'zero mid-deopts on dual getter/setter');
}

done_testing();
