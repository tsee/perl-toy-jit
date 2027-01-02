use v5.44;
use strict;
use warnings;
use feature 'class';
no warnings 'experimental::class';
use mro;
use Scalar::Util qw(blessed reftype);
use Test::More;
use Perl::JIT;

# =========================================================================
# M22: Fast Inline isa / blessed / reftype Caches
#   - 2-entry inline JitIsaPic IC (with pkg_gen, cache_gen, sub_gen guards)
#   - Inline defined(blessed($x)) via JIR_SV_IS_BLESSED (HvAUX fast path)
#   - Inline reftype($x) eq/ne CONST via JIR_SV_REFTYPE_EQ + PADTMP reftype
#   - Coverage across loop JIT, stateless sub-JIT, and stateful sub-JIT
# =========================================================================

package M22::Base {
    sub new ($class, $v = 0) { bless { v => $v }, $class }
}
package M22::SubA {
    our @ISA = ('M22::Base');
}
package M22::SubB {
    our @ISA = ('M22::Base');
}
package M22::SubC {
    our @ISA = ('M22::Base');
}
package M22::Other {
    sub new ($class) { bless {}, $class }
}
package M22::DynChild {
    sub new ($class) { bless {}, $class }
}
package M22::Override {
    sub new ($class) { bless {}, $class }
}
package M22::Tied {
    sub TIESCALAR ($c, $v) { bless \$v, $c }
    sub FETCH     ($self)  { $$self }
}
package M22::RealPkg {
    sub new ($class) { bless {}, $class }
}
package M22::Ephemeral {
    sub new ($class) { bless {}, $class }
}
class M22::Obj {
    field $x :param = 1;
    method x () { return $x; }
}

package main;

# 1. Polymorphic 2-entry + 3-class megamorphic isa IC in loop JIT
{
    my $check_isa = sub ($arr) {
        my $hits = 0;
        for my $o (@$arr) {
            $hits++ if $o isa M22::Base;
        }
        return $hits;
    };

    my $a = M22::SubA->new(1);
    my $b = M22::SubB->new(2);
    my $c = M22::SubC->new(3);
    my $x = M22::Other->new();

    my $st0 = Perl::JIT::stats();
    my $r2;
    for (1 .. 120) {
        $r2 = $check_isa->([$a, $b, $x, {}, 42, undef]);
    }
    my $st1 = Perl::JIT::stats();
    is($r2, 2, '2-class polymorphic isa IC returns exact count');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'isa IC loop compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts},
       '2-class polymorphic isa IC had zero mid-deopts');

    # 3-class rotation exercises IC slot eviction + refill without mid-deopt
    my $st2 = Perl::JIT::stats();
    my $r3;
    for (1 .. 40) {
        $r3 = $check_isa->([$a, $b, $c, $x]);
    }
    my $st3 = Perl::JIT::stats();
    is($r3, 3, '3-class megamorphic isa IC eviction/refill returns exact count');
    is($st3->{mid_deopts}, $st2->{mid_deopts},
       '3-class isa IC refill had zero mid-deopts');
}

# 2. isa IC invalidation: @ISA push, @ISA clear, custom sub isa, undef &isa, mro
{
    my $isa_base_loop = sub ($arr) {
        my $n = 0;
        for my $o (@$arr) {
            $n++ if $o isa M22::Base;
        }
        return $n;
    };

    my $dyn = M22::DynChild->new();
    for (1 .. 120) {
        $isa_base_loop->([$dyn]);
    }
    is($isa_base_loop->([$dyn]), 0, 'before @ISA push: DynChild is not Base');

    push @M22::DynChild::ISA, 'M22::Base';
    is($isa_base_loop->([$dyn]), 1, 'after @ISA push: IC invalidated immediately -> TRUE');

    @M22::DynChild::ISA = ();
    is($isa_base_loop->([$dyn]), 0, 'after @ISA clear: IC invalidated immediately -> FALSE');

    # Custom sub isa override on M22::Override
    my $ov = M22::Override->new();
    my $isa_ov_loop = sub ($arr) {
        my $n = 0;
        for my $o (@$arr) {
            $n++ if $o isa M22::Base;
        }
        return $n;
    };
    for (1 .. 120) { $isa_ov_loop->([$ov]); }
    is($isa_ov_loop->([$ov]), 0, 'before custom isa: Override is not Base');

    {
        no warnings qw(redefine once);
        *M22::Override::isa = sub ($self, $cls) { return $cls eq 'M22::Base' ? 1 : 0; };
    }
    is($isa_ov_loop->([$ov]), 1, 'after installing custom sub isa: IC invalidated -> TRUE');

    {
        no strict 'refs';
        delete $M22::Override::{isa};
    }
    is($isa_ov_loop->([$ov]), 0, 'after deleting custom isa: reverts to UNIVERSAL::isa -> FALSE');

    # mro::set_mro invalidation
    push @M22::DynChild::ISA, 'M22::Base';
    is($isa_base_loop->([$dyn]), 1, 'DynChild isa Base under dfs');
    mro::set_mro('M22::DynChild', 'c3');
    is($isa_base_loop->([$dyn]), 1, 'DynChild isa Base after mro::set_mro(c3)');
    @M22::DynChild::ISA = ();
}

# 3. isa IC + inline is_blessed + reftype eq in stateless AND stateful sub-JITs
{
    sub m22_stateless_check ($o) {
        return ($o isa M22::Base && defined(blessed($o)) && reftype($o) eq 'HASH') ? 1 : 0;
    }

    sub m22_stateful_check ($o) {
        my $ok = 0;
        if ($o isa M22::Base && defined(blessed($o)) && reftype($o) eq 'HASH') {
            $ok = 1;
        }
        return $ok;
    }

    my $a = M22::SubA->new(10);
    my $b = M22::SubB->new(20);
    my $x = M22::Other->new();
    my $d = M22::DynChild->new();

    my ($s1, $s2) = (0, 0);
    for (1 .. 150) {
        $s1 += m22_stateless_check($a) + m22_stateless_check($b) + m22_stateless_check($x) + m22_stateless_check($d);
        $s2 += m22_stateful_check($a)  + m22_stateful_check($b)  + m22_stateful_check($x)  + m22_stateful_check($d);
    }
    is($s1, 300, 'stateless sub-JIT isa+is_blessed+reftype_eq exact');
    is($s2, 300, 'stateful sub-JIT isa+is_blessed+reftype_eq exact');

    # Invalidate @ISA on DynChild and verify BOTH sub-JITs observe it immediately
    push @M22::DynChild::ISA, 'M22::Base';
    is(m22_stateless_check($d), 1, 'stateless sub-JIT isa IC invalidated on @ISA push');
    is(m22_stateful_check($d),  1, 'stateful sub-JIT isa IC invalidated on @ISA push');
    @M22::DynChild::ISA = ();
    is(m22_stateless_check($d), 0, 'stateless sub-JIT isa IC invalidated on @ISA clear');
    is(m22_stateful_check($d),  0, 'stateful sub-JIT isa IC invalidated on @ISA clear');
}

# 4. Inline defined(blessed($x)) edge cases: package "0", aliased stash, deleted stash, tied
{
    my $is_blessed_loop = sub ($arr) {
        my @out;
        for my $x (@$arr) {
            my $b = 0;
            $b = 1 if defined(blessed($x));
            push @out, $b;
        }
        return join(',', @out);
    };

    my $bool_blessed_loop = sub ($arr) {
        my @out;
        for my $x (@$arr) {
            my $b = 0;
            $b = 1 if blessed($x);
            push @out, $b;
        }
        return join(',', @out);
    };

    my $zero_pkg = bless {}, '0';
    my $cor      = M22::Obj->new(x => 5);
    my $bl_arr   = bless [], 'M22::Other';
    my $bl_cod   = bless sub { 1 }, 'M22::Other';
    my $real_o   = M22::RealPkg->new();
    {
        no strict 'refs';
        *{'M22::AliasPkg::'} = *{'M22::RealPkg::'};
    }
    my $eph = M22::Ephemeral->new();
    {
        no strict 'refs';
        undef %{'M22::Ephemeral::'};
    }

    my @mix = (
        M22::SubA->new(1), $zero_pkg, $cor, $bl_arr, $bl_cod, $real_o, $eph,
        {}, [], \1, sub { 1 }, 42, 'str', undef
    );
    my $want_def  = join(',', map { defined(blessed($_)) ? 1 : 0 } @mix);
    my $want_bool = join(',', map { blessed($_)          ? 1 : 0 } @mix);

    my $st0 = Perl::JIT::stats();
    my ($got_def, $got_bool);
    for (1 .. 120) {
        $got_def  = $is_blessed_loop->(\@mix);
        $got_bool = $bool_blessed_loop->(\@mix);
    }
    my $st1 = Perl::JIT::stats();
    is($got_def,  $want_def,  'defined(blessed($x)) matches Perl for pkg "0", PVOBJ, alias & deleted stash');
    is($got_bool, $want_bool, 'boolean blessed($x) keeps pkg "0" falsy (not over-fused)');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'blessed loops compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts},
       'defined(blessed($x)) loop had zero mid-deopts across all object types');

    # Tied scalar deopts cleanly
    tie my $ts, 'M22::Tied', $zero_pkg;
    is($is_blessed_loop->([$ts]), '1', 'defined(blessed($tied)) deopts cleanly');
}

# 5. Inline reftype($x) eq/ne CONST across all 7 types + non-ref warning parity
{
    my $rt_part1 = sub ($arr) {
        no warnings 'uninitialized';
        my @tags;
        for my $x (@$arr) {
            my $t = '-';
            if    (reftype($x) eq 'HASH')   { $t = 'H'; }
            elsif (reftype($x) eq 'ARRAY')  { $t = 'A'; }
            elsif (reftype($x) eq 'CODE')   { $t = 'C'; }
            elsif (reftype($x) eq 'REGEXP') { $t = 'R'; }
            push @tags, $t;
        }
        return join(',', @tags);
    };
    my $rt_part2 = sub ($arr) {
        no warnings 'uninitialized';
        my @tags;
        for my $x (@$arr) {
            my $t = '-';
            if    (reftype($x) eq 'GLOB')   { $t = 'G'; }
            elsif (reftype($x) eq 'IO')     { $t = 'I'; }
            elsif (reftype($x) eq 'OBJECT') { $t = 'O'; }
            elsif (reftype($x) ne 'HASH')   { $t = 'N'; }
            push @tags, $t;
        }
        return join(',', @tags);
    };

    my $rx  = qr/abc/;
    my $cor = M22::Obj->new(x => 9);
    my @vals = (
        M22::SubA->new(1), {}, [], sub { 1 }, $rx, \*STDOUT, *STDOUT{IO}, $cor,
        \1, 42, 'hi', undef
    );

    my $st0 = Perl::JIT::stats();
    my ($got1, $got2);
    for (1 .. 120) {
        $got1 = $rt_part1->(\@vals);
        $got2 = $rt_part2->(\@vals);
    }
    my $st1 = Perl::JIT::stats();
    is($got1, 'H,H,A,C,R,-,-,-,-,-,-,-',
       'reftype($x) eq CONST matches HASH/ARRAY/CODE/REGEXP + non-refs');
    is($got2, '-,-,N,N,N,G,I,O,N,N,N,N',
       'reftype($x) eq/ne CONST matches GLOB/IO/OBJECT + ne HASH on non-refs');
    cmp_ok($st1->{regions_compiled}, '>=', $st0->{regions_compiled} + 2,
           'both reftype eq/ne loops compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts},
       'reftype eq/ne under no warnings uninitialized has zero mid-deopts even on non-refs');

    # Under use warnings 'uninitialized', reftype($nonref) eq 'HASH' MUST warn via deopt!
    my $rt_warn = sub ($arr) {
        use warnings 'uninitialized';
        my $c = 0;
        for my $x (@$arr) {
            $c++ if reftype($x) eq 'HASH';
        }
        return $c;
    };
    for (1 .. 120) { $rt_warn->([{}, []]); }
    my @warns;
    my $wc;
    {
        local $SIG{__WARN__} = sub { push @warns, $_[0] };
        $wc = $rt_warn->([{}, 42]);
    }
    is($wc, 1, 'reftype eq under use warnings counts exact hashes');
    ok(scalar(@warns) >= 1 && $warns[0] =~ /uninitialized/,
       'reftype($nonref) eq "HASH" preserves uninitialized warning via deopt');

    # Tied scalar deopts cleanly
    tie my $ts2, 'M22::Tied', { k => 1 };
    is($rt_warn->([$ts2]), 1, 'reftype($tied) eq "HASH" deopts cleanly');

    # Unfused PADTMP reftype($x) paired non-aliasing
    my $rt_pair = sub ($a, $b) {
        my $same = 0;
        for my $i (1 .. 5) {
            my $ra = reftype($a);
            my $rb = reftype($b);
            $same++ if defined($ra) && defined($rb) && $ra eq $rb;
        }
        return $same;
    };
    my $st2 = Perl::JIT::stats();
    my ($p1, $p2);
    for (1 .. 120) {
        $p1 = $rt_pair->({}, M22::SubA->new(1));
        $p2 = $rt_pair->({}, []);
    }
    my $st3 = Perl::JIT::stats();
    is($p1, 5, 'unfused PADTMP reftype($a) eq reftype($b) true when same type');
    is($p2, 0, 'unfused PADTMP reftype($a) eq reftype($b) false when distinct types (no PADTMP aliasing)');
    is($st3->{mid_deopts}, $st2->{mid_deopts}, 'unfused PADTMP reftype has zero mid-deopts');
}

# 6. Combined d_oo_poly_dispatch pattern: isa + defined(blessed) + reftype eq 'HASH'
{
    my $poly = sub ($nodes) {
        my $sum = 0;
        for my $n (@$nodes) {
            if ($n isa M22::Base && defined(blessed($n)) && reftype($n) eq 'HASH') {
                $sum += $n->{v};
            }
        }
        return $sum;
    };
    my @nodes = (
        M22::SubA->new(10), M22::SubB->new(20), M22::Other->new(),
        M22::SubA->new(5), {}, undef
    );
    my $st0 = Perl::JIT::stats();
    my $tot = $poly->(\@nodes);
    my $st_warm = Perl::JIT::stats();
    for (2 .. 120) {
        $tot = $poly->(\@nodes);
    }
    my $st1 = Perl::JIT::stats();
    is($tot, 35, 'combined isa + defined(blessed) + reftype eq HASH loop exact');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'combined OO intrinsic loop compiled');
    is($st1->{entry_bailouts}, $st0->{entry_bailouts},     'zero entry bailouts');
    is($st1->{mid_deopts},     $st_warm->{mid_deopts},     'zero steady-state mid-deopts');
}

done_testing();
