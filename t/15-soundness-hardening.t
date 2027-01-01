use strict;
use warnings;
use v5.44;
use feature 'class';
no warnings 'experimental::class';
use B ();
use Test::More;

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} //= 1;
}

use Perl::JIT;

# P0-1: Hoisted scratch_iv_slot avoids unbounded C-stack growth in string loops
{
    my $s = "hello world";
    my $acc = 0;
    for my $i (1 .. 600_000) {
        $acc += index($s, "w");
    }
    is($acc, 3_600_000, 'P0-1: 600k index() iterations do not overflow C stack');
}

# P0-2: Pattern B iter_av refcount prevents UAF and premature DESTROY
{
    our $p02_destroyed_at = 0;
    our $p02_iter = 0;
    {
        package P02DTrack;
        sub DESTROY { $main::p02_destroyed_at = $main::p02_iter }
    }
    my $make_r = sub { ["a", "b", (bless {}, "P02DTrack"), "d"] };
    my $boom = sub {
        my $r = $make_r->();
        { my $x = 1; $x = 2; }
        my $repl = "freed";
        my $sum = 0;
        for my $x (@$r) {
            $p02_iter++;
            $r = $repl;
            $sum += 1 if ref($x);
        }
        return $sum;
    };
    my $s = $boom->();
    is($s, 1, 'P0-2: Pattern B loop survived overwriting sole ref to iter_av');
    is($p02_destroyed_at, 4, 'P0-2: DESTROY ran after loop exit, not on iteration 0');
}

# P0-3: PL_defgv (*_) refcount preserved across mid-loop deopts
{
    my $rc0 = B::svref_2object(\*_)->REFCNT;
    my $big = 1 << 62;
    my $acc = 0;
    for (1 .. 3) {
        if ($_ == 2) {
            $acc = $big + $big;
        }
    }
    my $rc1 = B::svref_2object(\*_)->REFCNT;
    is($rc1, $rc0, 'P0-3: PL_defgv refcount unchanged after $_ loop deopt');
    is($acc, (1 << 62) + (1 << 62), 'P0-3: $_ loop overflow result matches Perl');
}

# P0-4: Nested block deopt (bdepth >= 2) rebuilds all CXt_BLOCK frames cleanly
{
    my ($c1, $c2, $big, $acc, $k) = (1, 1, 1 << 62, 0, 0);
    for my $i (1 .. 3) {
        if ($c1) {
            $k += 1;
            if ($c2) {
                $k += 1;
                $acc = $big + $big;
            }
        }
    }
    is($k, 6, 'P0-4: Nested block deopt (bdepth == 2) completed all iterations');
}

# P0-6: OP_MULTICONCAT self-alias, UTF-8 partial-mutation, and PATTERN_LIST iter write
{
    my $s = "abc";
    for my $i (1 .. 2) {
        $s = "x:$s";
    }
    is($s, "x:x:abc", 'P0-6a: OP_MULTICONCAT self-alias assignment preserved');

    my $s2 = "ab";
    for my $i (1 .. 2) {
        $s2 .= ":$s2";
    }
    is($s2, "ab:ab:ab:ab", 'P0-6b: OP_MULTICONCAT self-alias append preserved');

    my $dst = "init:";
    my $x = "A";
    for my $i (1 .. 1) {
        $dst .= "$x\x{100}";
    }
    is($dst, "init:A\x{100}", 'P0-6c: OP_MULTICONCAT UTF-8 deopt does not double-append');

    my ($a, $b) = (1, 2);
    for my $it ($a, $b) {
        $it = $it + 10;
    }
    is_deeply([$a, $b], [11, 12], 'P0-6d: PATTERN_LIST OPpTARGET_MY iterator write preserved');
}

# P0-7: GVN and aliasing soundness across pads, containers, PATTERN_LIST, and class fields
{
    # P0-7.1: JIR_SV_STORE_SV invalidates GVN of JIR_RV_TO_HV
    my ($r1, $r2) = ({ a => 1 }, { a => 99 });
    my $s = $r1;
    my $sum = 0;
    for my $r ($s) {
        $sum += $r->{a};
        $s = $r2;
        $sum += $r->{a};
    }
    is($sum, 100, 'P0-7.1: JIR_SV_STORE_SV does not reuse stale GVN HV deref');

    # P0-7.2: Read-only pad scalar aliased by outer foreach
    my @a = (10);
    my $outer_sum = 0;
    for my $n (@a) {
        my $inner = 0;
        for my $i (1 .. 5) {
            $a[0] = $i;
            $inner += $n;
        }
        $outer_sum = $inner;
    }
    is($outer_sum, 15, 'P0-7.2: Read-only aliased scalar observes container store');

    # P0-7.3: PATTERN_LIST aliasing a written pad scalar
    my $v = 10;
    my $lsum = 0;
    for my $el ($v, $v) {
        $v += 5;
        $lsum += $el;
    }
    is($lsum, 35, 'P0-7.3: PATTERN_LIST aliased written scalar matches Perl');

    # P0-7.4: feature 'class' $self aliased by another parameter
    class P07Box {
        field $val :param = 0;
        method get_v () { $val }
        method run ($other) {
            my $t = 0;
            for my $i (1 .. 3) {
                $val += 2;
                $t += $other->get_v();
            }
            return $t;
        }
    }
    my $box = P07Box->new(val => 10);
    is($box->run($box), 42, 'P0-7.4: Aliased $self->run($self) sees updated class field');
}

# P0-8: Zero-throw/zero-callback helper contract (FATAL warnings, overloaded keys)
{
    {
        use warnings FATAL => 'uninitialized';
        my ($count, $str, $u) = (0, "x", undef);
        eval {
            for my $i (1 .. 5) {
                $count += 1;
                $str .= $u;
            }
        };
        my $err = $@;
        is($count, 1, 'P0-8a: FATAL uninitialized warning preserves dirty accumulator');
        like($err, qr/concatenation/, 'P0-8b: FATAL warning reports exact op, not enteriter');
    }

    {
        package P08Key;
        use overload '""' => sub { "hit" }, fallback => 1;
        sub new { bless {}, shift }
    }
    my %h = (hit => 42);
    my @ks = (P08Key->new(), "miss");
    my $found = 0;
    for my $k (@ks) {
        $found += 1 if exists $h{$k};
    }
    is($found, 1, 'P0-8c: Overloaded object key in exists $h{$k} deopts cleanly');
}

# P0-9: Inlining soundness (slurpy @a, bare &sub, F64 return type)
{
    sub p09_slurpy { my (@a, $b) = @_; return ($b // 0) + 0 }
    my $s = 0;
    for my $i (1 .. 3) { $s += p09_slurpy(10, 20); }
    is($s, 0, 'P0-9a: Slurpy my (@a, $b) = @_ not mis-inlined');

    sub p09_leaf0 { return scalar(@_) }
    my $call_amp = sub {
        my $c = 0;
        for my $i (1 .. 3) { $c += &p09_leaf0; }
        return $c;
    };
    is($call_amp->(1, 2, 3), 9, 'P0-9b: Bare &sub forwards caller @_');

    sub p09_half ($x) { $x / 2 }
    my $acc = 0;
    for my $i (1 .. 4) { $acc += p09_half($i); }
    is($acc, 5.0, 'P0-9c: F64-returning inlined sub promotes IV accumulator cleanly');
}

# P0-10: Non-void loop exit on OP_LAST returns undef (scalar) / () (list)
{
    my $last_fn = sub {
        my $s = 0;
        for my $i (1 .. 5) {
            $s += $i;
            last if $i == 3;
        }
    };
    my $sc = scalar($last_fn->());
    my @ls = $last_fn->();
    ok(!defined($sc), 'P0-10a: Scalar-context loop exiting via last returns undef');
    is(scalar(@ls), 0, 'P0-10b: List-context loop exiting via last returns empty list');
}

# P0-11: 64-bit integer precision above 2^53 inside float accumulator
{
    my %h = (a => (1 << 60) + 5, b => (1 << 60));
    my $facc = 0.0;
    for my $i (1 .. 10) {
        $facc += ($h{a} - $h{b});
    }
    is($facc, 50, 'P0-11: 64-bit IV arithmetic above 2^53 preserves exact precision');
}

# P0-12: Lexical use bytes pragma respected
{
    use bytes;
    my $u = "\x{100}";
    my $acc = 0;
    for my $i (1 .. 3) {
        $acc += length($u) * 1000 + ord($u);
    }
    is($acc, 6588, 'P0-12: use bytes length/ord matches Perl');
}

# P1-1 & P1-5: Conflicting short-circuit join & disable()/enable() re-hooking
{
    my ($a, $b, $d, $e, $x, $y, $w, $cnt) = (1, 0, 1, 1, 1, 1, 1, 0);
    for my $i (1 .. 4) {
        $a = $i % 2;
        $cnt++ if !!($a ? ($b && ($d && $e)) : ($x || ($y || $w)));
    }
    is($cnt, 2, 'P1-1: Conflicting && / || short-circuit join matches Perl');

    my $rehook_fn = sub ($n) {
        my $s = 0;
        for my $i (1 .. $n) { $s += $i; }
        return $s;
    };
    is($rehook_fn->(5), 15, 'P1-5a: Pre-disable loop compiled and ran');
    Perl::JIT::disable();
    is($rehook_fn->(5), 15, 'P1-5b: Disabled loop runs via Perl');
    Perl::JIT::enable();
    is($rehook_fn->(5), 15, 'P1-5c: Re-enabled loop runs cleanly');
}

done_testing();
