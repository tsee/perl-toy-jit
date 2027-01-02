use v5.44;
use strict;
use warnings;
use Test::More;
use Perl::JIT;

# =====================================================================
# 1. Multi-item pure map: %h = map { $_ => 1 } @list, pairs, triples
# =====================================================================
{
    my $make_set = sub ($arr) {
        my %h = map { $_ => 1 } @$arr;
        return \%h;
    };
    my $make_kv = sub ($arr) {
        my %h = map { $_ => $_ * 10 + 1 } @$arr;
        return \%h;
    };
    my $make_triple = sub ($arr) {
        my @out = map { ($_, $_ + 1, $_ * 2) } @$arr;
        return \@out;
    };
    my $pair_scalar = sub ($arr) {
        my $n = map { $_ => $_ + 1 } @$arr;
        return $n;
    };
    my $pair_recs = sub ($recs) {
        my %h = map { $_->{k} => $_->{v} } @$recs;
        return \%h;
    };

    my $st0 = Perl::JIT::stats();
    my ($s1, $kv, $tr, $sc, $pr);
    for (1 .. 60) {
        $s1 = $make_set->([qw(a b c)]);
        $kv = $make_kv->([1, 2, 3]);
        $tr = $make_triple->([2, 5]);
        $sc = $pair_scalar->([10, 20, 30, 40]);
        $pr = $pair_recs->([{ k => 'x', v => 7 }, { k => 'y', v => 9 }]);
    }
    my $st1 = Perl::JIT::stats();

    is_deeply($s1, { a => 1, b => 1, c => 1 }, 'multi-item map { $_ => 1 } hash build exact');
    is_deeply($kv, { 1 => 11, 2 => 21, 3 => 31 }, 'multi-item map { $_ => expr } exact');
    is_deeply($tr, [2, 3, 4, 5, 6, 10], '3-item parenthesized map { ($_, $_+1, $_*2) } exact');
    is($sc, 8, 'multi-item map scalar count equals 2 * input_len');
    is_deeply($pr, { x => 7, y => 9 }, 'multi-item map { $_->{k} => $_->{v} } exact');
    cmp_ok($st1->{regions_compiled}, '>=', $st0->{regions_compiled} + 4,
           'multi-item pure map sites compiled natively');

    # Empty input returns empty list / 0
    is_deeply($make_set->([]), {}, 'multi-item map empty input returns empty hash');
    is($pair_scalar->([]), 0, 'multi-item map scalar empty input returns 0');

    # Overflow in second item bails cleanly to Perl
    my $big = (1 << 62);
    my $ov = $make_kv->([$big]);
    cmp_ok($ov->{$big}, '>', $big, 'multi-item map IV overflow bails out cleanly');
}

# =====================================================================
# 2. OO forwarding methods (Graph.pm pattern: $_[0]->[0]->method())
# =====================================================================
{
    package M27::Inner;
    sub new { my ($c, $flags) = @_; bless [ $flags ], $c }
    sub is_count { $_[0]->[0] & 1 }
    sub is_unord { $_[0]->[0] & 2 }

    package M27::Outer;
    sub new { my ($c, $inner) = @_; bless [ $inner ], $c }
    sub countvertexed { $_[0]->[0]->is_count }
    sub directed      { ! $_[0]->[0]->is_unord }
}
{
    my $o1 = M27::Outer->new(M27::Inner->new(1)); # count=1, unord=0 -> directed=1
    my $o2 = M27::Outer->new(M27::Inner->new(2)); # count=0, unord=2 -> directed=0

    my $st0 = Perl::JIT::stats();
    my ($c1, $d1, $c2, $d2);
    for (1 .. 60) {
        $c1 = $o1->countvertexed;
        $d1 = $o1->directed;
        $c2 = $o2->countvertexed;
        $d2 = $o2->directed;
    }
    my $st_warm = Perl::JIT::stats();
    $c1 = $o1->countvertexed;
    $d1 = $o1->directed;
    my $st1 = Perl::JIT::stats();

    is($c1, 1, 'forwarding method $_[0]->[0]->is_count returns 1');
    ok($d1, 'negated forwarding method !$_[0]->[0]->is_unord returns true');
    is($c2, 0, 'forwarding method returns 0');
    ok(!$d2, 'negated forwarding method returns false');
    cmp_ok($st1->{regions_compiled}, '>=', $st0->{regions_compiled} + 2,
           'OP_PUSHMARK forwarding methods compiled natively');
    is($st1->{mid_deopts}, $st_warm->{mid_deopts},
       'forwarding methods steady-state 0 mid-deopts');
}

# =====================================================================
# 3. Bitwise &, |, ^ in stateful subs (both numeric and legacy string-bitwise!)
# =====================================================================
{
    my $ssub_bit = sub ($a, $b) {
        my $x = $a & $b;
        my $y = $a | $b;
        my $z = $a ^ $b;
        return $x * 100 + $y * 10 + $z;
    };

    my $st0 = Perl::JIT::stats();
    my $r;
    for (1 .. 60) {
        $r = $ssub_bit->(6, 3); # &=2, |=7, ^=5 -> 275
    }
    my $st_warm = Perl::JIT::stats();
    $r = $ssub_bit->(6, 3);
    my $st1 = Perl::JIT::stats();
    is($r, 275, 'stateful sub numeric bitwise &, |, ^ exact');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'stateful sub with bitwise ops compiled natively');
    is($st1->{mid_deopts}, $st_warm->{mid_deopts},
       'stateful sub bitwise ops steady-state 0 mid-deopts');

    # Negative operand must deopt cleanly to Perl unsigned bitwise semantics
    my $neg_r = $ssub_bit->(-1, 3);
    is($neg_r, ( (-1 & 3) * 100 + (-1 | 3) * 10 + (-1 ^ 3) ),
       'negative bitwise operand deopts cleanly to exact Perl unsigned result');
}

# Legacy (no feature 'bitwise') string-bitwise vs dualvar safety check!
{
    no feature 'bitwise';
    my $legacy_and = sub {
        my ($a, $b) = @_;
        my $t = $a & $b;
        return $t;
    };
    for (1 .. 60) {
        is($legacy_and->(12, 10), 8, 'legacy numeric & exact') if $_ == 60;
    }
    is($legacy_and->("12", "34"), "10",
       'legacy pure strings "12" & "34" deopt to Perl string bitwise ("10")');
    my $s1 = "12"; my $n1 = $s1 + 0;
    my $s2 = "34"; my $n2 = $s2 + 0;
    is($legacy_and->($s1, $s2), 0,
       'legacy numified dualvar "12" & "34" matches stock Perl numeric bitwise (0)');
}

done_testing();
