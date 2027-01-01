use v5.44;
use strict;
use warnings;
use Test::More;
use Hash::Util qw(lock_keys);
use Perl::JIT;

Perl::JIT::enable();

sub compiled_count { return Perl::JIT::stats()->{regions_compiled}; }

# ---------------------------------------------------------------------------
# 1. Direct loop-to-sub-JIT method calls (variadic getters/setters + $_)
# ---------------------------------------------------------------------------
{
    package M11::Obj {
        sub new { bless { x => $_[1], y => $_[2], name => $_[3], tag => '' }, $_[0] }
        sub x {
            if (@_ > 1) { $_[0]->{x} = $_[1]; }
            $_[0]->{x};
        }
        sub y {
            my $self = shift;
            return $self->{y} unless @_;
            $self->{y} = shift;
            return $self;
        }
        sub prefix {
            my $self = shift;
            return lc(substr($self->{name}, 0, 4));
        }
        sub tag {
            my ($self, $v) = @_;
            if (@_ > 1) { $self->{tag} = $v; return $self; }
            return $self->{tag};
        }
    }

    my @objs = map { M11::Obj->new($_, $_ * 2, "ITEM_$_") } 1 .. 10;
    # Prime lazy Gv_AMupdate on M11::Obj::
    my $_p = $objs[0]->{x};

    # Warm sub-JIT callees first so they are compiled before the caller loop
    for (1 .. 60) {
        $objs[0]->x(1);
        my $vx = $objs[0]->x;
        $objs[0]->y(2);
        my $vy = $objs[0]->y;
        my $vp = $objs[0]->prefix;
        $objs[0]->tag('ok');
        my $vt = $objs[0]->tag;
    }

    my $c0 = compiled_count();
    my $b0 = Perl::JIT::stats()->{entry_bailouts};
    my $d0 = Perl::JIT::stats()->{mid_deopts};
    my ($sum, $hits) = (0, 0);

    for my $iter (1 .. 60) {
        $sum = 0;
        $hits = 0;
        for my $o (@objs) {
            my $nx = $o->x + 1;
            $o->x($nx);
            my $ny = $o->y + 2;
            $o->y($ny);
            $sum += $o->x + $o->y;
            $hits++ if $o->prefix eq 'item';
        }
    }
    ok(compiled_count() > $c0, 'caller loop with 5 sub-JIT method calls compiled');
    is(Perl::JIT::stats()->{entry_bailouts}, $b0, 'zero entry bailouts on direct sub-JIT loop');
    is(Perl::JIT::stats()->{mid_deopts}, $d0, 'zero mid deopts on direct sub-JIT loop');
    is($hits, 10, 'prefix method matched all 10 objects');
    ok($sum > 0, "sum computed via direct sub-JIT calls ($sum)");

    # Verify $_ invocant in Pattern B loop
    $c0 = compiled_count();
    my $def_sum = 0;
    for my $iter (1 .. 60) {
        $def_sum = 0;
        for (@objs) {
            $def_sum += $_->x;
        }
    }
    ok(compiled_count() > $c0, 'Pattern B loop with $_->x sub-JIT method call compiled');
    is($def_sum, 655, '$_->x direct sub-JIT call produces exact sum');
}

# ---------------------------------------------------------------------------
# 2. Scratch-SV aliasing safety: 2 calls to the SAME sub-JIT in 1 expression
# ---------------------------------------------------------------------------
{
    sub m11_norm_hdr { my $s = shift; $s =~ tr/A-Z_/a-z-/; return $s; }
    sub m11_unesc    { my $s = shift; $s =~ s/~1/\//g; $s =~ s/~0/~/g; return $s; }

    for (1 .. 60) {
        m11_norm_hdr('Content_Type');
        m11_unesc('a~1b~0c');
    }

    my @a = ('Content_Type', 'Accept_Encoding', 'X_Foo');
    my @b = ('content-type', 'Accept_Language', 'x-foo');
    my $c0 = compiled_count();
    my ($eq_cnt, $ne_cnt) = (0, 0);
    for my $iter (1 .. 60) {
        $eq_cnt = 0;
        $ne_cnt = 0;
        for my $i (0 .. 2) {
            if (m11_norm_hdr($a[$i]) eq m11_norm_hdr($b[$i])) {
                $eq_cnt++;
            }
            else {
                $ne_cnt++;
            }
        }
    }
    ok(compiled_count() > $c0, 'loop with 2 calls to same scratch-SV sub compiled');
    is($eq_cnt, 2, 'two calls to m11_norm_hdr in one eq do not clobber each other (eq=2)');
    is($ne_cnt, 1, 'two calls to m11_norm_hdr in one eq detect mismatch (ne=1)');

    # Also test unescape_pointer in a loop
    my @ptrs = ('a~1b', 'c~0d', 'a~1b~0c');
    my @out;
    $c0 = compiled_count();
    for my $iter (1 .. 60) {
        @out = ();
        for my $p (@ptrs) {
            push @out, m11_unesc($p);
        }
    }
    ok(compiled_count() > $c0, 'loop calling sub-JIT m11_unesc inside push compiled');
    is_deeply(\@out, ['a/b', 'c~d', 'a/b~c'], 'm11_unesc returns exact strings');
}

# ---------------------------------------------------------------------------
# 3. Direct loop -> self-recursive sub-JIT + typed IV/NV/BOOL marshaling
# ---------------------------------------------------------------------------
{
    sub m11_fib ($n) {
        return $n if $n < 2;
        return m11_fib($n - 1) + m11_fib($n - 2);
    }
    sub m11_fscale ($x, $y) {
        return $x * 2.5 + $y;
    }
    sub m11_bool_to_iv {
        my $v = shift;
        return $v ? 10 : 20;
    }

    for (1 .. 60) {
        m11_fib(5);
        m11_fscale(1.5, 2.0);
        m11_bool_to_iv('yes');
    }

    my $c0 = compiled_count();
    my $fsum = 0;
    for my $iter (1 .. 60) {
        $fsum = 0;
        for my $k (1 .. 10) {
            $fsum += m11_fib($k);
        }
    }
    ok(compiled_count() > $c0, 'loop calling self-recursive sub-JIT m11_fib compiled');
    is($fsum, 143, 'sum(fib(1..10)) == 143 via direct sub-JIT call');

    $c0 = compiled_count();
    my $nv_sum = 0.0;
    my $b_sum = 0;
    for my $iter (1 .. 60) {
        $nv_sum = 0.0;
        $b_sum = 0;
        for my $k (1 .. 5) {
            $nv_sum += m11_fscale($k, 0.5);
            $b_sum  += m11_bool_to_iv($k > 2);
        }
    }
    ok(compiled_count() > $c0, 'loop with IV->NV and BOOL->SV direct sub-JIT calls compiled');
    is($nv_sum, 40.0, 'IV->F64 marshaling into sub-JIT exact (40.0)');
    is($b_sum, 70, 'BOOL->SV marshaling into sub-JIT exact (2*20 + 3*10 = 70)');
}

# ---------------------------------------------------------------------------
# 4. Deopt & invalidation: redefine, polymorphic stash, UTF-8, restricted hash
# ---------------------------------------------------------------------------
{
    sub m11_redef { my $s = shift; $s =~ tr/a-z/A-Z/; return $s; }
    for (1 .. 60) { m11_redef('abc'); }

    my $out_before = '';
    my $out_after  = '';
    for my $iter (1 .. 70) {
        if ($iter == 65) {
            no warnings 'redefine';
            *m11_redef = sub { return 'REDEF:' . $_[0]; };
        }
        my @a = ('hi');
        for my $s (@a) {
            my $r = m11_redef($s);
            $out_before = $r if $iter == 60;
            $out_after  = $r if $iter == 70;
        }
    }
    is($out_before, 'HI', 'before redefine: direct sub-JIT call returns HI');
    is($out_after, 'REDEF:hi', 'after redefine: PL_sub_generation guard deopts cleanly');

    # Polymorphic object stash guard
    package M11::Base {
        sub val { my $self = shift; return $self->{v}; }
    }
    package M11::Sub {
        our @ISA = ('M11::Base');
        sub val { my $self = shift; return $self->{v} * 100; }
    }
    my $b_obj = bless { v => 7 }, 'M11::Base';
    my $s_obj = bless { v => 7 }, 'M11::Sub';
    my $_p2 = $b_obj->{v};
    for (1 .. 60) { $b_obj->val; }

    my $poly_sum = 0;
    for my $iter (1 .. 65) {
        my @list = ($iter < 60) ? ($b_obj, $b_obj) : ($b_obj, $s_obj);
        $poly_sum = 0;
        for my $o (@list) {
            $poly_sum += $o->val;
        }
    }
    is($poly_sum, 707, 'polymorphic stash triggers JIR_GUARD_OBJ_STASH deopt (7 + 700)');

    # Callee bailout on UTF-8 input inside direct loop call
    my $utf_res = '';
    for my $iter (1 .. 65) {
        my @in = ($iter < 60) ? ('Foo_Bar') : ("Foo_\x{00e9}");
        for my $s (@in) {
            $utf_res = m11_norm_hdr($s);
        }
    }
    is($utf_res, "foo-\x{00e9}", 'UTF-8 bailout inside sub-JIT callee deopts caller loop cleanly');

    # Restricted hash setter bailout inside direct loop call
    my $lobj = bless { x => 1 }, 'M11::Obj';
    lock_keys(%$lobj);
    my $err = '';
    eval {
        for my $iter (1 .. 65) {
            my @list = ($iter < 60) ? (M11::Obj->new(1, 2, 'ok')) : ($lobj);
            for my $o (@list) {
                $o->y(99);
            }
        }
    };
    $err = $@;
    like($err, qr/Attempt to access disallowed key/,
         'restricted-hash setter bailout inside direct loop call croaks cleanly');
}

# ---------------------------------------------------------------------------
# 5. Disable/enable lifecycle & dynamic sub eviction safety
# ---------------------------------------------------------------------------
{
    Perl::JIT::disable();
    is(m11_norm_hdr('Foo_Bar'), 'foo-bar', 'sub works while JIT disabled');
    Perl::JIT::enable();
    is(m11_norm_hdr('Baz_Qux'), 'baz-qux', 'sub works after JIT re-enabled');

    my $ev_res = eval q{
        my $sub_ok = 0;
        sub m11_ephemeral { my $s = shift; $s =~ tr/a-z/A-Z/; return $s; }
        for (1 .. 60) { m11_ephemeral('x'); }
        for my $iter (1 .. 60) {
            my @a = ('ab');
            for my $s (@a) {
                $sub_ok++ if m11_ephemeral($s) eq 'AB';
            }
        }
        $sub_ok;
    };
    is($ev_res, 60, 'ephemeral eval sub + caller loop execute cleanly');
}

done_testing;
