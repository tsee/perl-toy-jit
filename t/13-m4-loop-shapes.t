#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;
use Test::More;

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} //= 1;
}

use Perl::JIT;

# 1. Loop as final statement of sub (OPf_WANT_UNKNOWN) in void/scalar/list contexts
{
    my $sum = 0;
    my $tail_for = sub ($n) {
        for my $i (1..$n) { $sum += $i }
    };
    my $tail_while = sub ($n) {
        my $i = 0;
        while ($i < $n) { $sum += $i; $i++; }
    };

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    $tail_for->(5);
    my $s_ret = $tail_for->(5);
    my @l_ret = $tail_for->(5);
    is($sum, 45, 'OPf_WANT_UNKNOWN for loop accumulated correctly');
    is($s_ret, '', 'OPf_WANT_UNKNOWN for loop scalar return matches Perl');
    is_deeply(\@l_ret, [''], 'OPf_WANT_UNKNOWN for loop list return matches Perl');

    $tail_while->(4);
    my $ws = $tail_while->(4);
    my @wl = $tail_while->(4);
    is($sum, 45 + 18, 'OPf_WANT_UNKNOWN while loop accumulated correctly');
    is($ws, '', 'OPf_WANT_UNKNOWN while loop scalar return matches Perl');
    is_deeply(\@wl, [''], 'OPf_WANT_UNKNOWN while loop list return matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 2, 'Both OPf_WANT_UNKNOWN loops compiled');
}

# 2. Pre-declared loop variable: my $x; for $x (...) preserves outer value
{
    my $predecl = sub ($arr) {
        my $x = 999;
        my $s = 0;
        for $x (1..5) {
            $s += $x;
        }
        for $x (@$arr) {
            $s += $x;
        }
        return ($s, $x);
    };
    my @a = (10, 20, 30);
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my @got = $predecl->(\@a);
    is_deeply(\@got, [15 + 60, 999], 'Pre-declared for $x preserves outer value');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 2, 'Both pre-declared loops compiled');
}

# 3. Default $_ (OPpITER_DEF): for (@a), for (0..5), and $_->{x}
{
    my @objs = map { +{ x => $_ * 2 } } (1..5);
    my @nums = (2, 4, 6, 8);
    my $def_fn = sub ($arr, $oarr) {
        local $_ = 'outer_def';
        my $s = 0;
        for (1..4) { $s += $_; }
        for (@$arr) { $s += $_; }
        for (@$oarr) { $s += $_->{x}; }
        return ($s, $_);
    };
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my @got = $def_fn->(\@nums, \@objs);
    is_deeply(\@got, [10 + 20 + 30, 'outer_def'], 'Default $_ loops + $_->{x} match and preserve $_');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 3, 'All 3 default $_ loops compiled');
}

# 4. Pattern L: literal list, keys %h, reverse @a, reverse 0..N
{
    my %h = (alpha => 1, beta => 2, gamma => 3);
    my @arr = ('x', 'yy', 'zzz');
    my $list_fn = sub ($href, $aref) {
        my $cat = '';
        for my $w ('a', 'bb', 'ccc') {
            $cat .= $w;
        }
        my $klen = 0;
        for my $k (keys %$href) {
            $klen += length($k);
        }
        my $rev_cat = '';
        for my $e (reverse @$aref) {
            $rev_cat .= $e;
        }
        my $rev_sum = 0;
        for my $i (reverse 1..5) {
            $rev_sum = $rev_sum * 10 + $i;
        }
        return ($cat, $klen, $rev_cat, $rev_sum);
    };
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my @got = $list_fn->(\%h, \@arr);
    is_deeply(\@got, ['abbccc', 5 + 4 + 5, 'zzzyyx', 54321],
              'Pattern L literal list, keys %h, reverse @a, reverse 1..5 match Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 4, 'All 4 Pattern L loops compiled');
}

# 5. Mid-loop deopt, last/next, and empty list/reverse
{
    my $deopt_list = sub ($aref, $rev) {
        my $s = 0;
        if ($rev) {
            for my $x (reverse @$aref) {
                next if $x == 2;
                last if $x == 99;
                $s += $x;
            }
        }
        else {
            for my $x (@$aref) {
                next if $x == 2;
                last if $x == 99;
                $s += $x;
            }
        }
        return $s;
    };
    is($deopt_list->([], 1), 0, 'Empty reverse @a returns 0');
    is($deopt_list->([99, 1, 2, 3, 1.5, 4, 5], 1), 5 + 4 + 1.5 + 3 + 1,
       'Reversed Pattern B/L mid-loop deopt (float element) + next/last matches Perl');

    my $deopt_rev_const = sub () {
        local $_ = 'keep';
        my $s = 0;
        for (reverse ('a', 'bb', 'ccc', 1234)) {
            $s += length($_);
        }
        return ($s, $_);
    };
    is_deeply([$deopt_rev_const->()], [4 + 3 + 2 + 1, 'keep'],
              'Reversed Pattern L with $_ preserves $_');
}

# 6. Non-zero stack mark + mid-loop deopt in forward/reversed Pattern L (CPAN regressions)
{
    my $bin_lit = sub () {
        my $val = 0;
        my @wrap = (10, 20, do {
            for my $bit ('1', '0', '1') {
                $val = $val * 2 + $bit;
            }
            $val;
        });
        return \@wrap;
    };
    is_deeply($bin_lit->(), [10, 20, 5],
              'Forward Pattern L mid-loop deopt with non-zero stack mark matches Perl');

    my $rev_bin_lit = sub () {
        my $val = 0;
        my @wrap = (10, 20, do {
            for my $bit (reverse('1', '0', '1', '1')) {
                $val = $val * 2 + $bit;
            }
            $val;
        });
        return \@wrap;
    };
    is_deeply($rev_bin_lit->(), [10, 20, 13],
              'Reversed Pattern L mid-loop deopt with non-zero stack mark matches Perl');

    my @objs = ({ id => 1 }, { id => 2 }, { id => 3 }, { id => 4 });
    my $target = $objs[2];
    my $slice_eq = sub () {
        local $_ = 'keep_slice';
        my $i = 1;
        $_ eq $target ? last : $i++ for @objs[$i .. $#objs];
        return ($i, $_);
    };
    is_deeply([$slice_eq->()], [2, 'keep_slice'],
              'Forward Pattern L with $_ deopting on ref eq matches Perl');

    {
        package M4Amagic;
        use overload '""' => sub { shift->{s} }, fallback => 1;
        sub new ($c, $s) { bless { s => $s }, $c }
    }
    my $o1 = M4Amagic->new('x');
    my $o2 = M4Amagic->new('yy');
    my $amg_loop = sub () {
        local $_ = 'outer_amg';
        my $tot = 0;
        for ($o1, $o2) {
            $tot += length($_);
        }
        return ($tot, $_);
    };
    is_deeply([$amg_loop->()], [3, 'outer_amg'],
              'Forward Pattern L with $_ deopting on overloaded object visits all items');
}

done_testing();
