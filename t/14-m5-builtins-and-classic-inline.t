#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;
use Test::More;

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} //= 1;
}

use Perl::JIT;

# 1. Classic Perl 5 inlining: my ($self, $x) = @_; and my $self = shift;
{
    package M5Classic;
    sub new { my ($c, $x, $y) = @_; bless { x => $x, y => $y }, $c }
    sub get_x { my $self = shift; return $self->{x}; }
    sub add_xy { my ($self, $k) = @_; return $self->{x} + $self->{y} * $k; }
}

{
    my @objs = map { M5Classic->new($_, $_ + 1) } (1..20);
    my $classic_loop = sub ($arr) {
        my $s = 0;
        for my $o (@$arr) {
            $s += $o->get_x() + $o->add_xy(2);
        }
        return $s;
    };
    my $exp = 0;
    for my $o (@objs) {
        $exp += $o->get_x() + $o->add_xy(2);
    }
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($classic_loop->(\@objs), $exp, 'Classic @_ / shift pure-leaf method inlining matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'Classic OO loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'Classic OO loop had 0 mid_deopts');

    no warnings 'redefine';
    local *M5Classic::get_x = sub { my $self = shift; return $self->{x} * 10; };
    my $exp2 = 0;
    for my $o (@objs) {
        $exp2 += $o->get_x() + $o->add_xy(2);
    }
    is($classic_loop->(\@objs), $exp2, 'Redefined classic method caught by preheader guard');
}

# 2. scalar(@a), scalar(@$r), $#a
{
    my @arr = (10, 20, 30, 40);
    my $ref = [1, 2, 3, 4, 5, 6];
    my $len_loop = sub ($r) {
        my $s = 0;
        for my $i (0..4) {
            $s += scalar(@arr) + scalar(@$r) + $#arr;
        }
        return $s;
    };
    my $exp = 0;
    for my $i (0..4) {
        $exp += scalar(@arr) + scalar(@$ref) + $#arr;
    }
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($len_loop->($ref), $exp, 'scalar(@a), scalar(@$r), $#a match Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'Array length loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'Array length loop had 0 mid_deopts');
}

# 3. exists $h{$k} (const & dyn key) and exists $href->{$k}
{
    my %h = (a => 1, b => undef, c => 0);
    my $hr = { x => 10, z => undef };
    my @keys = qw(a b c d x z);
    my $exists_loop = sub ($klist, $href) {
        my $cnt = 0;
        for my $k (@$klist) {
            $cnt += 1 if exists $h{a};
            $cnt += 2 if exists $h{$k};
            $cnt += 4 if exists $href->{$k};
        }
        return $cnt;
    };
    my $exp = 0;
    for my $k (@keys) {
        $exp += 1 if exists $h{a};
        $exp += 2 if exists $h{$k};
        $exp += 4 if exists $hr->{$k};
    }
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($exists_loop->(\@keys, $hr), $exp, 'exists $h{const}, exists $h{$k}, exists $href->{$k} match Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'exists loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'exists loop had 0 mid_deopts');
}

# 4. if (ref($x))
{
    my @mixed = (1, 'str', undef, {}, [], bless({ a => 1 }, 'M5RefPkg'));
    my $ref_loop = sub ($arr) {
        my $rcnt = 0;
        for my $x (@$arr) {
            $rcnt++ if ref($x);
        }
        return $rcnt;
    };
    my $exp = 0;
    for my $x (@mixed) {
        $exp++ if ref($x);
    }
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($ref_loop->(\@mixed), $exp, 'if (ref($x)) matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'ref($x) loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'ref($x) loop had 0 mid_deopts');
}

# 5. push @out, $x (IV, NV, SV + readonly deopt)
{
    my @in = (10, 20, 30);
    my @out;
    my $push_iv = sub () {
        for my $i (1..4) {
            my $v = $i * 3;
            push @out, $v;
        }
    };
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    $push_iv->();
    is_deeply(\@out, [3, 6, 9, 12], 'push @out, $iv matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'push @out, $iv loop compiled');

    my @out_sv;
    my $push_sv = sub ($arr) {
        for my $x (@$arr) {
            push @out_sv, $x;
        }
    };
    my $c1 = Perl::JIT::stats()->{regions_compiled};
    $push_sv->(\@in);
    is_deeply(\@out_sv, [10, 20, 30], 'push @out_sv, $elem matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c1, 1, 'push @out_sv, $elem loop compiled');

    # Deopt cleanly if pushing to a readonly array
    my @ro = (1);
    Internals::SvREADONLY(@ro, 1);
    my $push_ro = sub ($n) {
        for my $i (1..$n) {
            push @ro, $i;
        }
    };
    eval { $push_ro->(2); };
    like($@, qr/Modification of a read-only value attempted/, 'push to readonly array croaks via deopt');
}

done_testing();
