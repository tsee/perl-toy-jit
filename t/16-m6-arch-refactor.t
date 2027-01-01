use strict;
use warnings;
use v5.44;
use Test::More;

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} //= 1;
}

use Perl::JIT;

# 1. Single-latch canonicalization: while loops with multiple `next` backedges
{
    my $while_multi_next = sub ($n) {
        my ($i, $sum) = (0, 0);
        while ($i < $n) {
            $i += 1;
            if ($i == 3) {
                next;
            }
            if ($i == 7) {
                $sum += 100;
                next;
            }
            if ($i > 12) {
                $sum += 1;
                next;
            }
            $sum += $i;
        }
        return $sum;
    };

    my ($ei, $exp) = (0, 0);
    while ($ei < 20) {
        $ei += 1;
        if ($ei == 3) { next; }
        if ($ei == 7) { $exp += 100; next; }
        if ($ei > 12) { $exp += 1; next; }
        $exp += $ei;
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    is($while_multi_next->(20), $exp, 'while loop with 3 next statements matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'Multi-next while loop compiled via latch_bb');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'Multi-next while loop had 0 mid_deopts');

    # Trailing `if` at end of while loop (conditional branch targeting cond_start)
    my $while_trailing_if = sub ($n) {
        my ($i, $evens) = (0, 0);
        while ($i < $n) {
            $i += 1;
            next if $i == 5;
            if ($i > 2) {
                $evens += $i;
            }
        }
        return $evens;
    };
    my ($ti, $texp) = (0, 0);
    while ($ti < 15) {
        $ti += 1;
        next if $ti == 5;
        if ($ti > 2) { $texp += $ti; }
    }
    my $c1 = Perl::JIT::stats()->{regions_compiled};
    my $m1 = Perl::JIT::stats()->{mid_deopts};
    is($while_trailing_if->(15), $texp, 'while loop with next + trailing if matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c1, 1, 'while loop with next + trailing if compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m1, 'while loop with next + trailing if had 0 mid_deopts');
}

# 2. Structural LISTOP mark-stack: compound expressions & nested calls in push / entersub
{
    sub m6_inc ($x) { $x + 1 }
    sub m6_add2 ($a, $b) { $a + $b }

    {
        package M6Item;
        sub new { my ($cls, $x, $y) = @_; bless { x => $x, y => $y }, $cls }
        sub calc { my ($self, $k) = @_; return $self->{x} * $k + $self->{y} }
    }

    my @out_expr;
    my $push_expr = sub ($n) {
        for my $i (1 .. $n) {
            push @out_expr, $i * 2 + 1;
        }
    };
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    $push_expr->(5);
    is_deeply(\@out_expr, [3, 5, 7, 9, 11], 'push @out, $i * 2 + 1 matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c0, 1, 'push with compound arithmetic expression compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'push with compound arithmetic expression had 0 mid_deopts');

    my @objs = map { M6Item->new($_, $_ * 10) } 1 .. 4;
    my @exp_meth = map { $_->calc(3) } @objs;
    my @out_meth;
    my $push_nested = sub ($list) {
        for my $o (@$list) {
            push @out_meth, $o->calc(3);
        }
    };
    my $c1 = Perl::JIT::stats()->{regions_compiled};
    my $m1 = Perl::JIT::stats()->{mid_deopts};
    $push_nested->(\@objs);
    is_deeply(\@out_meth, \@exp_meth, 'push @out, $o->calc(3) (nested mark stack) matches Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c1, 1, 'push with nested inlined method call compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m1, 'push with nested inlined method call had 0 mid_deopts');

    my @strs = qw(a bb ccc dddd);
    my $nested_calls = sub ($arr) {
        my $sum = 0;
        for my $s (@$arr) {
            $sum += m6_add2(m6_inc(length($s)), length($s) * 2);
        }
        return $sum;
    };
    my $exp = 0;
    for my $s (@strs) { $exp += m6_add2(m6_inc(length($s)), length($s) * 2); }
    my $c2 = Perl::JIT::stats()->{regions_compiled};
    my $m2 = Perl::JIT::stats()->{mid_deopts};
    is($nested_calls->(\@strs), $exp, 'Nested inlined calls with length() arg match Perl');
    is(Perl::JIT::stats()->{regions_compiled} - $c2, 1, 'Nested inlined calls compiled via mark stack');
    is(Perl::JIT::stats()->{mid_deopts}, $m2, 'Nested inlined calls had 0 mid_deopts');
}

done_testing();
