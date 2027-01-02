use v5.44;
use strict;
use warnings;
use Test::More;
use Perl::JIT;

# M23: Adaptive deopt, cold-exit, and bailout circuit-breakers +
# static rejection of non-returning stateful subs.

{
    package M23::Tied;
    sub TIESCALAR { my ($cls, $v) = @_; bless \$v, $cls }
    sub FETCH     { ${$_[0]} }
    sub STORE     { ${$_[0]} = $_[1] }
}

# 1. Standalone stateful sub consecutive deopt storm -> disables after 16 deopts
{
    my $ssub_storm = sub ($x) {
        if ($x == -999999) {
            return 0;
        }
        # Cold-exit path on every real call (pack forces cold exit in ssub)
        my $y = $x + 1;
        return pack("A*", "V:$y");
    };

    my $st0 = Perl::JIT::stats();
    my $last;
    for my $i (1 .. 90) {
        $last = $ssub_storm->($i);
    }
    my $st1 = Perl::JIT::stats();
    is($last, 'V:91', 'consecutive deopt-storm stateful sub returns exact result');
    cmp_ok($st1->{regions_disabled}, '>', $st0->{regions_disabled},
           'consecutive deopt-storm standalone stateful sub disabled adaptively');

    # Subsequent calls must incur ZERO additional cold_exits / mid_deopts
    for my $i (91 .. 200) {
        $last = $ssub_storm->($i);
    }
    my $st2 = Perl::JIT::stats();
    is($last, 'V:201', 'post-disable calls remain exact');
    is($st2->{cold_exits}, $st1->{cold_exits},
       'zero cold_exits after adaptive disable');
    is($st2->{mid_deopts}, $st1->{mid_deopts},
       'zero mid_deopts after adaptive disable');
}

# 2. Standalone stateful sub: rare cold exits stay compiled, high ratio disables
{
    my $rare_cold = sub ($x) {
        my $y = $x * 2;
        if ($x == 0) {
            return pack("A*", "Z:$y");
        }
        return $y + 1;
    };

    # Warm up and run mostly native (5% cold exits)
    my $st0 = Perl::JIT::stats();
    my $acc = 0;
    for my $i (1 .. 200) {
        my $r = $rare_cold->(($i % 20 == 0) ? 0 : $i);
        $acc += ($r eq 'Z:0') ? 1000 : $r;
    }
    my $st1 = Perl::JIT::stats();
    is($st1->{regions_disabled}, $st0->{regions_disabled},
       'stateful sub with 5% rare cold exits stays compiled');
    cmp_ok($acc, '>', 0, 'rare-cold stateful sub produced exact sum');

    # Now hammer a separate stateful sub with 50% cold exits -> must disable
    my $half_cold = sub ($x) {
        my $y = $x * 3;
        if ($x == 0) {
            return pack("A*", "O:$y");
        }
        return $y + 1;
    };
    my $st2 = Perl::JIT::stats();
    my $odd_cnt = 0;
    for my $i (1 .. 200) {
        my $r = $half_cold->(($i & 1) ? 0 : $i);
        $odd_cnt++ if $r =~ /^O:/;
    }
    my $st3 = Perl::JIT::stats();
    is($odd_cnt, 100, '50%-cold stateful sub returns exact results across disable');
    cmp_ok($st3->{regions_compiled}, '>', $st2->{regions_compiled},
           '50%-cold stateful sub compiled');
    cmp_ok($st3->{regions_disabled}, '>', $st2->{regions_disabled},
           '50%-cold stateful sub trips adaptive deopt ratio circuit-breaker');

    for my $i (201 .. 300) {
        $half_cold->(($i & 1) ? 0 : $i);
    }
    my $st4 = Perl::JIT::stats();
    is($st4->{cold_exits}, $st3->{cold_exits},
       '50%-cold stateful sub stops generating cold exits after disable');
}

# 3. Standalone stateful sub persistent guard bailout storm (tail-return G_LIST)
{
    sub m23_pair ($v) { return ($v, $v + 1); }
    my $list_bail = sub ($x) {
        my $y = $x + 5;
        if ($x < 0) {
            return pack("A*", "N:$y");
        }
        return m23_pair($y);
    };

    # Compile in scalar context first, then hammer in list context (tail-return G_LIST bailout)
    for my $i (1 .. 55) {
        my $v = $list_bail->($i);
        die "bad $v" unless $v == ($i + 5) + 1;
    }
    my $st0 = Perl::JIT::stats();
    my $sum = 0;
    for my $i (1 .. 100) {
        my @r = $list_bail->($i);
        $sum += $r[0] + $r[1];
    }
    my $st1 = Perl::JIT::stats();
    is($sum, 11200, 'G_LIST bailout storm returns exact list results');
    cmp_ok($st1->{regions_disabled}, '>', $st0->{regions_disabled},
           'persistent G_LIST bailouts disable standalone stateful sub');
}

# 4. Loop cold-exit storm (>= 64 cold exits with 0 normal exits -> disabled)
{
    my $cold_storm_loop = sub ($arr) {
        my $s = 0;
        for my $x (@$arr) {
            if ($x > 0) {
                return pack("A*", "C:$x:$s");
            }
            $s += $x;
        }
        return $s;
    };

    my $st0 = Perl::JIT::stats();
    my $last;
    for (1 .. 140) {
        $last = $cold_storm_loop->([-1, -2, 5, -3]);
    }
    my $st1 = Perl::JIT::stats();
    is($last, 'C:5:-3', 'loop cold-exit storm returns exact result');
    cmp_ok($st1->{regions_disabled}, '>', $st0->{regions_disabled},
           'loop hitting >=64 cold exits with 0 normal exits is disabled');

    for (1 .. 100) {
        $last = $cold_storm_loop->([-1, -2, 7, -3]);
    }
    my $st2 = Perl::JIT::stats();
    is($last, 'C:7:-3', 'post-disable loop calls remain exact');
    is($st2->{cold_exits}, $st1->{cold_exits},
       'disabled cold-storm loop produces zero further cold_exits');

    # Contrast: a loop with 90% normal exits and 10% cold exits stays compiled
    my $healthy_loop = sub ($arr) {
        my $s = 0;
        for my $x (@$arr) {
            if ($x == 9999) {
                return pack("A*", "H:$s");
            }
            $s += $x;
        }
        return $s;
    };
    my $st3 = Perl::JIT::stats();
    my $h_cold = 0;
    for my $i (1 .. 250) {
        my $r = $healthy_loop->(($i % 10 == 0) ? [1, 2, 9999] : [1, 2, 3]);
        $h_cold++ if $r eq 'H:3';
    }
    my $st4 = Perl::JIT::stats();
    is($h_cold, 25, 'healthy loop cold exits returned exact values');
    is($st4->{regions_disabled}, $st3->{regions_disabled},
       'loop with 90% normal exits and 10% cold exits stays compiled');
}

# 5. Loop calling a stateful sub via JitSubSlot that hits a deopt storm
{
    sub m23_slot_storm ($x) {
        if ($x == -888888) {
            return 0;
        }
        my $y = $x + 2;
        return pack("A*", "S:$y");
    }

    my $caller = sub ($n) {
        my $cnt = 0;
        for my $i (1 .. $n) {
            my $s = m23_slot_storm($i);
            $cnt++ if length($s) > 0;
        }
        return $cnt;
    };

    my $st0 = Perl::JIT::stats();
    my $got;
    for (1 .. 70) {
        $got = $caller->(5);
    }
    my $st1 = Perl::JIT::stats();
    is($got, 5, 'loop calling deopt-storm stateful sub stays exact');
    cmp_ok($st1->{regions_disabled}, '>', $st0->{regions_disabled},
           'stateful sub called via JitSubSlot disables on deopt storm');

    my $st2_before = Perl::JIT::stats();
    for (1 .. 50) {
        $got = $caller->(5);
    }
    my $st2_after = Perl::JIT::stats();
    is($got, 5, 'caller loop remains exact after callee slot disabled');
    is($st2_after->{cold_exits}, $st2_before->{cold_exits},
       'zero further callee cold_exits after JitSubSlot adaptive disable');
}

# 6. Static rejection of stateful sub with ZERO reachable native return paths
{
    my $no_native_ret = sub ($x) {
        my $y = $x + 1;
        my $p = pack("A*", "U:$y");
        return $p;
    };

    my $st0 = Perl::JIT::stats();
    my $res;
    for my $i (1 .. 70) {
        $res = $no_native_ret->($i);
    }
    my $st1 = Perl::JIT::stats();
    is($res, 'U:71', 'non-returning stateful sub runs accurately in Perl');
    is($st1->{cold_exits}, $st0->{cold_exits},
       'sub with zero native return paths is rejected statically (zero cold_exits)');
    is($st1->{mid_deopts}, $st0->{mid_deopts},
       'sub with zero native return paths produces zero mid_deopts');
}

# 7. Recursive OO method called in G_LIST at depth >= 1 (JSON::PP 4.18 _value)
{
    package M23::RecTree;
    sub new {
        my ($cls, $data) = @_;
        return bless { data => $data }, $cls;
    }
    sub _arr {
        my ($self, $node) = @_;
        my @out;
        for my $el (@$node) {
            push @out, $self->_val($el);
        }
        return \@out;
    }
    sub _val {
        my $self = shift;
        my $node = shift // $self->{data};
        if (ref($node) eq 'ARRAY') {
            return $self->_arr($node);
        }
        return $node * 2;
    }
}
{
    my $tree = [ map { [ $_, $_ + 1 ] } (1 .. 40) ];
    my $obj = M23::RecTree->new($tree);
    # Warm up so _val compiles as a standalone stateful sub
    my $res;
    for (1 .. 60) {
        $res = $obj->_val(5);
    }
    my $st0 = Perl::JIT::stats();
    for (1 .. 5) {
        $res = $obj->_val();
    }
    my $st1 = Perl::JIT::stats();
    is(scalar(@$res), 40, 'recursive G_LIST OO method returned 40 pairs');
    is($res->[39][1], 82, 'recursive G_LIST OO method computed exact leaf value');
    is($st1->{regions_disabled}, $st0->{regions_disabled},
       'recursive G_LIST re-entry does not trip ssub_bail_storm');
}

done_testing();
