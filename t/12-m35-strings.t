#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;
use utf8;
use Test::More;

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} //= 1;
}

use Perl::JIT;

# 1. String eq/ne/lt/gt + length + ord over array & range loops
{
    my @words = qw(alpha beta gamma delta epsilon alpha beta);
    my $scan = sub {
        my ($arr) = @_;
        my $hits = 0;
        my $len_sum = 0;
        my $ord_sum = 0;
        for my $w (@$arr) {
            $len_sum += length($w);
            $ord_sum += ord($w);
            $hits++ if $w eq 'alpha' || ($w ne 'beta' && $w gt 'c');
        }
        return ($hits, $len_sum, $ord_sum);
    };

    my @exp = (0, 0, 0);
    for my $w (@words) {
        $exp[1] += length($w);
        $exp[2] += ord($w);
        $exp[0]++ if $w eq 'alpha' || ($w ne 'beta' && $w gt 'c');
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    my @got = $scan->(\@words);
    is_deeply(\@got, \@exp, 'eq/ne/gt/length/ord loop matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'String scan loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'String scan loop had 0 mid_deopts');
}

# 2. index() 2-arg and 3-arg + empty needle + not found
{
    my @hay = ('hello world', 'foo bar foo', 'abc', '');
    my $idx_loop = sub {
        my ($arr) = @_;
        my $sum = 0;
        for my $s (@$arr) {
            $sum += index($s, 'o');
            $sum += index($s, 'o', 5);
            $sum += index($s, '');
            $sum += index($s, '', 100);
        }
        return $sum;
    };

    my $exp = 0;
    for my $s (@hay) {
        $exp += index($s, 'o');
        $exp += index($s, 'o', 5);
        $exp += index($s, '');
        $exp += index($s, '', 100);
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($idx_loop->(\@hay), $exp, 'index() 2-arg and 3-arg matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'index() loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'index() loop had 0 mid_deopts');
}

# 3. String append (.=), concat ($s = $s . $x), multiconcat ($s = "$a:$b"), and SV assignment
{
    my @items = qw(a bb ccc dddd);
    my $cat_loop = sub {
        my ($arr) = @_;
        my $s1 = '';
        my $s2 = '';
        my $s3 = '';
        my $last = '';
        my $sep = ':';
        for my $x (@$arr) {
            $s1 .= $x;
            $s2 = $s2 . $x;
            $s3 .= "$x$sep";
            $last = $x;
        }
        return ($s1, $s2, $s3, $last);
    };

    my @exp = ('', '', '', '');
    for my $x (@items) {
        $exp[0] .= $x;
        $exp[1] = $exp[1] . $x;
        $exp[2] .= "$x:";
        $exp[3] = $x;
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    my @got = $cat_loop->(\@items);
    is_deeply(\@got, \@exp, 'concat/append/multiconcat/SV-assign matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'String concat loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'String concat loop had 0 mid_deopts');
}

# 4. UTF-8 and undef/numeric elements deopt or handle cleanly without corruption
{
    my @mixed = ('abc', "caf\x{e9}", 123, undef, 'xyz');
    my $len_mixed = sub {
        my ($arr) = @_;
        my $sum = 0;
        for my $x (@$arr) {
            $sum += defined($x) ? length($x) : -1;
        }
        return $sum;
    };

    my $exp = 0;
    for my $x (@mixed) {
        $exp += defined($x) ? length($x) : -1;
    }

    is($len_mixed->(\@mixed), $exp, 'Mixed ASCII/UTF-8/IV/undef length() matches Perl');
}

# 5. Hash-value string comparisons & inlined leaf string method
{
    {
        package M35StrObj;
        sub new ($c, $k, $v) { bless { k => $k, v => $v }, $c }
        sub tag_eq ($self, $want) { return $self->{k} eq $want }
    }
    my @objs = map { M35StrObj->new($_ % 2 ? 'ok' : 'err', "v$_") } (1..20);
    my $oo_str = sub {
        my ($arr) = @_;
        my $cnt = 0;
        my $len = 0;
        for my $o (@$arr) {
            $cnt++ if $o->tag_eq('ok');
            $len += length($o->{v});
        }
        return ($cnt, $len);
    };

    my @exp = (0, 0);
    for my $o (@objs) {
        $exp[0]++ if $o->tag_eq('ok');
        $exp[1] += length($o->{v});
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    is_deeply([$oo_str->(\@objs)], \@exp, 'Inlined string method + hash field length matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'OO string loop compiled');
}

done_testing();
