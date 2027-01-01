use strict;
use warnings;
use v5.44;
use Test::More;

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} //= 2;
}

use Perl::JIT;

{
    package M7::Tracked;
    our $DESTROY_COUNT = 0;
    our @DESTROY_IDS;
    sub new ($class, $id) { return bless { id => $id }, $class; }
    sub DESTROY ($self) { $DESTROY_COUNT++; push @DESTROY_IDS, $self->{id}; }
}

{
    package M7::OverloadedHash;
    use overload '%{}' => sub ($self, @) {
        return { val => 999, left => undef, right => undef };
    }, fallback => 1;
    sub new ($class) { return bless { val => 1 }, $class; }
}

{
    package M7::TiedScalar;
    sub TIESCALAR { my ($c, $v) = @_; bless \$v, $c }
    sub FETCH     { my ($s) = @_; $$s }
    sub STORE     { my ($s, $v) = @_; $$s = $v }
}

# =====================================================================
# 1. Pure Whole-Subroutine & Self-Recursive JIT (src/jit_sub.c)
# =====================================================================
sub build_tree ($depth, $val) {
    return { val => $val } if $depth <= 0;
    return {
        val   => $val,
        left  => build_tree($depth - 1, ($val * 3 + 1) % 997),
        right => build_tree($depth - 1, ($val * 5 + 2) % 997),
    };
}

sub sum_tree ($node) {
    return 0 unless $node;
    my $acc = $node->{val};
    $acc += sum_tree($node->{left})  if $node->{left};
    $acc += sum_tree($node->{right}) if $node->{right};
    return $acc;
}

{
    my $root = build_tree(10, 1); # 2,047 nodes
    my $s0 = Perl::JIT::stats();
    my $r1 = sum_tree($root);
    my $s1 = Perl::JIT::stats();
    my $r2 = sum_tree($root);
    my $s2 = Perl::JIT::stats();
    is($r1, $r2, 'recursive sum_tree produces identical result across calls');
    is(sum_tree(undef), 0, 'sum_tree(undef) returns 0');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'sum_tree compiled');
    is($s2->{entry_bailouts}, $s1->{entry_bailouts}, 'zero bailouts on steady-state sum_tree');

    # Overloaded hashref passed to compiled sum_tree must bail out and invoke overload %{}
    my $ov = M7::OverloadedHash->new();
    my $b0 = Perl::JIT::stats()->{entry_bailouts};
    is(sum_tree($ov), 999, 'overloaded hashref invokes overload %{} via SVf_AMAGIC bailout');
    cmp_ok(Perl::JIT::stats()->{entry_bailouts}, '>', $b0, 'overloaded hashref triggered bailout');
}

# Binary integer recursion: fib($n)
sub m7_fib ($n) {
    return $n if $n <= 1;
    return m7_fib($n - 1) + m7_fib($n - 2);
}

{
    my $s0 = Perl::JIT::stats();
    my $f20 = m7_fib(20);
    my $s1 = Perl::JIT::stats();
    is($f20, 6765, 'm7_fib(20) == 6765');
    is(m7_fib(0), 0, 'm7_fib(0) == 0');
    is(m7_fib(1), 1, 'm7_fib(1) == 1');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'm7_fib compiled');
    is($s1->{entry_bailouts}, $s0->{entry_bailouts}, 'zero bailouts on m7_fib');
}

# Classic Perl 5 prologue + integer overflow bailout to float NV
sub fact_classic {
    my ($n) = @_;
    return 1 if $n <= 1;
    return $n * fact_classic($n - 1);
}

{
    my $s0 = Perl::JIT::stats();
    my $f10 = fact_classic(10);
    my $s1 = Perl::JIT::stats();
    is($f10, 3628800, 'classic Perl 5 recursive factorial(10) exact');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'classic sub compiled');

    # 21! overflows 64-bit signed IV -> must bail cleanly to Perl NV promotion
    my $b0 = Perl::JIT::stats()->{entry_bailouts};
    my $f21 = fact_classic(21);
    ok($f21 > 5.1e19 && $f21 < 5.2e19, 'factorial(21) overflows IV and promotes cleanly via bailout');
    cmp_ok(Perl::JIT::stats()->{entry_bailouts}, '>', $b0, 'IV overflow triggered bailout');
}

# Non-recursive branching sub in void, scalar, and list context + arity error
sub m7_clamp ($x, $lo, $hi) {
    return $lo if $x < $lo;
    return $hi if $x > $hi;
    return $x;
}

{
    my $s0 = Perl::JIT::stats();
    my @vals = map { m7_clamp($_, 3, 7) } (1 .. 9);
    my $s1 = Perl::JIT::stats();
    is_deeply(\@vals, [3, 3, 3, 4, 5, 6, 7, 7, 7], 'm7_clamp in list context matches Perl');
    # Void context call
    m7_clamp(5, 1, 10);
    # Scalar context call
    my $sc = m7_clamp(20, 1, 10);
    is($sc, 10, 'm7_clamp in scalar context matches Perl');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'm7_clamp compiled');

    # Wrong arity must bail and throw Perl signature error
    my $ok = eval { m7_clamp(1); 1 };
    ok(!$ok, 'wrong arity on compiled signature sub throws');
    like($@, qr/Too few arguments/, 'exact Perl signature arity error');

    # Tied scalar arg must bail cleanly
    my $tied;
    tie $tied, 'M7::TiedScalar', 99;
    is(m7_clamp($tied, 1, 10), 10, 'tied scalar arg bails out cleanly');
}

# Float-returning and SV-returning compiled subs (with RC stack & mortal copy safety)
sub m7_lerp ($a, $b, $t) {
    return $a + ($b - $a) * $t;
}

sub m7_pick_name ($o, $fallback) {
    return $o->{name} // $fallback;
}

{
    my $s0 = Perl::JIT::stats();
    my $v;
    $v = m7_lerp(1.0, 5.0, 0.25) for 1 .. 5;
    my $n1 = m7_pick_name({ name => 'alice' }, 'anon');
    my $n2 = m7_pick_name({}, 'anon');
    my $n3 = m7_pick_name({ name => 'bob' }, 'anon');
    my $s1 = Perl::JIT::stats();
    ok(abs($v - 2.0) < 1e-9, 'float-returning compiled sub exact');
    is_deeply([$n1, $n2, $n3], ['alice', 'anon', 'bob'], 'SV-returning sub with OP_DOR exact');
    cmp_ok($s1->{regions_compiled}, '>=', $s0->{regions_compiled} + 2, 'float and SV subs compiled');
}

# Redefinition invalidation (PL_sub_generation + GvCV)
sub m7_redef ($n) {
    return 0 if $n <= 0;
    return $n + m7_redef($n - 1);
}

{
    is(m7_redef(10), 55, 'm7_redef before redefine');
    {
        no warnings 'redefine';
        *m7_redef = sub ($n) { return $n * 100; };
    }
    is(m7_redef(10), 1000, 'redefined recursive sub caught immediately');
}

# Deep recursion guard (< 95): preserves Perl deep-recursion warning and C-stack safety
sub m7_countdown ($n) {
    return 0 if $n <= 0;
    return 1 + m7_countdown($n - 1);
}

{
    is(m7_countdown(20), 20, 'shallow recursion compiles and runs natively');
    my @warns;
    local $SIG{__WARN__} = sub { push @warns, $_[0] };
    my $deep = m7_countdown(115);
    is($deep, 115, 'deep recursion (115) returns exact result via bailout');
    ok(grep(/Deep recursion on subroutine/, @warns),
       'deep recursion guard preserves Perl Deep recursion warning');
}

# Signal delivery mid-recursion (PL_sig_pending check)
SKIP: {
    skip 'POSIX USR1 signal test skipped on Windows', 2 if $^O eq 'MSWin32';
    my $sig_seen = 0;
    local $SIG{USR1} = sub { $sig_seen++ };
    my $r = m7_fib(15);
    is($r, 610, 'm7_fib(15) before signal');
    kill 'USR1', $$;
    my $r2 = m7_fib(15);
    is($r2, 610, 'm7_fib(15) after signal');
    ok($sig_seen >= 1, 'USR1 signal delivered cleanly around compiled recursive sub');
}

# =====================================================================
# 2. Branching Callee Inlining in Loops (src/jit_fe_inline.c)
# =====================================================================
sub inl_abs_diff ($a, $b) { return $a > $b ? $a - $b : $b - $a; }
sub inl_max2 ($a, $b)     { return $a if $a > $b; return $b; }
sub inl_nz_dbl ($x)       { return 0 unless $x; return $x * 2; }
sub inl_dor ($o)          { return $o->{val} // 0; }
sub inl_mix_num ($x)      { return $x > 5 ? $x * 1.5 : $x; }

sub test_branching_inlines ($n, $objs) {
    my $isum = 0;
    my $fsum = 0.0;
    for my $i (0 .. $n) {
        $isum += inl_abs_diff($i, 4) + inl_max2($i, 3) + inl_nz_dbl($i);
        $fsum += inl_mix_num($i);
    }
    my $osum = 0;
    for my $o (@$objs) {
        $osum += inl_dor($o);
    }
    return ($isum, $fsum, $osum);
}

{
    my $objs = [{ val => 10 }, {}, { val => undef }, { val => 0 }, { val => 7 }];
    my ($exp_i, $exp_f, $exp_o) = (0, 0.0, 0);
    for my $i (0 .. 8) {
        $exp_i += ($i > 4 ? $i - 4 : 4 - $i) + ($i > 3 ? $i : 3) + ($i ? $i * 2 : 0);
        $exp_f += ($i > 5 ? $i * 1.5 : $i);
    }
    $exp_o = 17;

    my $s0 = Perl::JIT::stats();
    my ($ri, $rf, $ro);
    ($ri, $rf, $ro) = test_branching_inlines(8, $objs) for 1 .. 5;
    my $s1 = Perl::JIT::stats();
    is($ri, $exp_i, 'ternary + early-return if/unless callees inlined with exact IV result');
    ok(abs($rf - $exp_f) < 1e-9, 'mixed IV/NV branching callee harmonized cleanly via PHI');
    is($ro, $exp_o, 'OP_DOR callee inlined with exact result');
    cmp_ok($s1->{regions_compiled}, '>=', $s0->{regions_compiled} + 2, 'both branching-inline loops compiled');
    is($s1->{mid_deopts}, $s0->{mid_deopts}, 'zero mid-deopts on branching callee inlining');
}

# =====================================================================
# 3. High-Frequency Builtins: substr, uc/lc, and lexical pop/shift
# =====================================================================
sub test_substr_uc_lc ($words) {
    my @out;
    for my $w (@$words) {
        my $u = uc($w);
        my $l = lc($u);
        my $s2 = substr($l, 1);
        my $s3 = substr($u, 1, 3);
        my $sn = substr($w, -2, 1);
        my $sm = substr($w, 0, -1);
        push @out, "$u|$l|$s2|$s3|$sn|$sm";
    }
    return \@out;
}

{
    my $words = ['Hello', 'World123', 'AbCd'];
    my $s0 = Perl::JIT::stats();
    my $res = test_substr_uc_lc($words);
    $res = test_substr_uc_lc($words);
    my $m_warm = Perl::JIT::stats()->{mid_deopts};
    $res = test_substr_uc_lc($words);
    $res = test_substr_uc_lc($words);
    $res = test_substr_uc_lc($words);
    my $s1 = Perl::JIT::stats();
    is_deeply($res, [
        'HELLO|hello|ello|ELL|l|Hell',
        'WORLD123|world123|orld123|ORL|2|World12',
        'ABCD|abcd|bcd|BCD|C|AbC',
    ], 'uc, lc, and 2/3-arg substr (pos/neg off & len) match Perl');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'substr/uc/lc loop compiled');
    is($s1->{mid_deopts}, $m_warm, 'zero mid-deopts on ASCII substr/uc/lc');

    # UTF-8 and Latin-1 >= 0x80 deopt cleanly
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    my $r_utf8 = test_substr_uc_lc(["caf\x{e9}", "ab\x{2603}cd"]);
    is(substr($r_utf8->[0], 0, 4), uc("caf\x{e9}"), 'Latin-1 uc deopts and matches Perl');
    cmp_ok(Perl::JIT::stats()->{mid_deopts}, '>', $m0, 'non-ASCII triggered clean deopt');
}

# Out-of-range substr deopts cleanly and preserves Perl warning
sub test_substr_oob ($arr, $off) {
    my @out;
    for my $s (@$arr) {
        push @out, substr($s, $off, 2);
    }
    return \@out;
}

{
    test_substr_oob(['abcdef', 'ghijkl'], 1) for 1 .. 4;
    my @warns;
    local $SIG{__WARN__} = sub { push @warns, $_[0] };
    my $r = test_substr_oob(['ab'], 10);
    is_deeply($r, [undef], 'out-of-range substr returns undef via deopt');
    ok(grep(/substr outside of string/, @warns), 'out-of-range substr preserves Perl warning');
}

# Lexical pop / shift (scalar & void context, empty array, blessed DESTROY)
sub test_pop_shift ($items) {
    my @stack = @$items;
    my @queue = @$items;
    my @popped;
    my @shifted;
    my $n = scalar(@stack) + 1; # +1 to test empty-array undef!
    for (my $i = 0; $i < $n; $i++) {
        my $p = pop @stack;
        my $q = shift @queue;
        push @popped,  $p // 'EMPTY';
        push @shifted, $q // 'EMPTY';
    }
    my @void_a = ('x', 'y');
    for my $i (0 .. 1) {
        pop @void_a;
    }
    return (\@popped, \@shifted, scalar(@void_a));
}

{
    my $s0 = Perl::JIT::stats();
    my ($p, $q, $rem);
    ($p, $q, $rem) = test_pop_shift(['a', 'b', 'c']) for 1 .. 5;
    my $s1 = Perl::JIT::stats();
    is_deeply($p, ['c', 'b', 'a', 'EMPTY'], 'lexical pop @stack + empty undef exact');
    is_deeply($q, ['a', 'b', 'c', 'EMPTY'], 'lexical shift @queue + empty undef exact');
    is($rem, 0, 'void-context pop @void_a drains array cleanly');
    cmp_ok($s1->{regions_compiled}, '>=', $s0->{regions_compiled} + 2, 'pop/shift loops compiled');
    is($s1->{mid_deopts}, $s0->{mid_deopts}, 'zero mid-deopts on plain pop/shift');
}

# Void pop of blessed objects preserves exact DESTROY order via deopt
sub drain_void_pop ($items) {
    my @a = @$items;
    my $n = scalar(@a);
    for (my $i = 0; $i < $n; $i++) {
        pop @a;
    }
}

{
    drain_void_pop(['x', 'y', 'z']) for 1 .. 4;
    $M7::Tracked::DESTROY_COUNT = 0;
    @M7::Tracked::DESTROY_IDS   = ();
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    drain_void_pop([M7::Tracked->new(1), M7::Tracked->new(2), M7::Tracked->new(3)]);
    is($M7::Tracked::DESTROY_COUNT, 3, 'void pop of blessed objects ran all 3 DESTROYs');
    is_deeply(\@M7::Tracked::DESTROY_IDS, [3, 2, 1], 'void pop DESTROY order exact (LIFO)');
    cmp_ok(Perl::JIT::stats()->{mid_deopts}, '>', $m0, 'blessed void pop deopted cleanly');
}

done_testing;
