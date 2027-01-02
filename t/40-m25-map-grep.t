use v5.44;
use strict;
use warnings;
use Test::More;
use Scalar::Util qw(blessed reftype);
use Perl::JIT;

# =====================================================================
# 1. Pure map: list, scalar, void, empty, IV/NV/BOOL/SV, arithmetic
# =====================================================================
{
    my $map_arith = sub ($arr) {
        my @out = map { $_ * 3 + 1 } @$arr;
        return \@out;
    };
    my $map_scalar = sub ($arr) {
        my $n = map { $_ + 2 } @$arr;
        return $n;
    };
    my $map_void = sub ($arr) {
        map { $_ + 1 } @$arr;
        return 1;
    };
    my $map_div = sub ($arr) {
        my @out = map { ($_ + 0.5) / 2.0 } @$arr;
        return \@out;
    };
    my $map_mod_neg = sub ($arr) {
        my @out = map { -($_ % 5) } @$arr;
        return \@out;
    };

    my $st0 = Perl::JIT::stats();
    my ($r1, $r2, $r3, $r4, $r5);
    for (1 .. 60) {
        $r1 = $map_arith->([1, 2, 3, 4]);
        $r2 = $map_scalar->([10, 20, 30]);
        $r3 = $map_void->([1, 2]);
        $r4 = $map_div->([1, 3]);
        $r5 = $map_mod_neg->([7, 11, 15]);
    }
    my $st1 = Perl::JIT::stats();

    is_deeply($r1, [4, 7, 10, 13], 'pure map list arithmetic exact');
    is($r2, 3, 'pure map scalar count exact');
    is($r3, 1, 'pure map void context exact');
    is_deeply($r4, [0.75, 1.75], 'pure map float division exact');
    is_deeply($r5, [-2, -1, 0], 'pure map modulo + negate exact');
    cmp_ok($st1->{regions_compiled}, '>=', $st0->{regions_compiled} + 4,
           'pure map sites compiled natively');

    # Empty list handling
    is_deeply($map_arith->([]), [], 'pure map empty list returns empty list');
    is($map_scalar->([]), 0, 'pure map empty scalar returns 0');

    # Overflow bailout (IV_MAX + 1 promotes to NV cleanly via Perl fallback)
    my $big = (1 << 62);
    my $ov = $map_arith->([$big]);
    cmp_ok($ov->[0], '>', $big, 'pure map IV overflow bails out cleanly');
}

# =====================================================================
# 2. Pure map: alias semantics, multideref, dynamic key, short-circuit
# =====================================================================
{
    my $map_alias_elem = sub ($arr) {
        for (map { $_ } @$arr) {
            $_ += 10;
        }
    };
    my $map_alias_hv = sub ($recs) {
        for (map { $_->{v} } @$recs) {
            $_ *= 2;
        }
    };
    my $map_dyn_key = sub ($recs, $k) {
        my @vals = map { $_->{$k} // -1 } @$recs;
        return \@vals;
    };
    my $map_cond = sub ($arr) {
        my @vals = map { $_ > 0 ? $_ * 2 : 0 } @$arr;
        return \@vals;
    };
    my $map_and_or = sub ($arr) {
        my @a = map { $_ && $_ + 10 } @$arr;
        my @b = map { $_ || 99 } @$arr;
        return (\@a, \@b);
    };

    my @nums = (1, 2, 3);
    my @recs = ({ v => 1, a => 5 }, { v => 2 }, { v => 3, a => 0 });
    for (1 .. 60) {
        my @tmp = (1, 2);
        $map_alias_elem->(\@tmp);
        my @tr = ({ v => 1 }, { v => 2 });
        $map_alias_hv->(\@tr);
        $map_dyn_key->(\@recs, 'a');
        $map_cond->([-2, 0, 3, 5]);
        $map_and_or->([0, 2, 5]);
    }

    $map_alias_elem->(\@nums);
    is_deeply(\@nums, [11, 12, 13], 'pure map { $_ } preserves element aliasing');

    $map_alias_hv->(\@recs);
    is_deeply([map { $_->{v} } @recs], [2, 4, 6],
              'pure map { $_->{v} } preserves hash-value aliasing');

    is_deeply($map_dyn_key->(\@recs, 'a'), [5, -1, 0],
              'pure map dynamic hash key + // short-circuit exact');
    is_deeply($map_cond->([-3, 0, 4, 7]), [0, 0, 8, 14],
              'pure map ternary expression exact');

    my ($a_res, $b_res) = $map_and_or->([0, 4, 0, 7]);
    is_deeply($a_res, [0, 14, 0, 17], 'pure map && short-circuit exact');
    is_deeply($b_res, [99, 4, 99, 7], 'pure map || short-circuit exact');
}

# =====================================================================
# 3. Pure grep: list, scalar, void, empty, alias, predicates, OO + isa
# =====================================================================
{
    package M25::Base;
    sub new { my ($c, $v) = @_; bless { v => $v }, $c }
    package M25::Sub;
    our @ISA = ('M25::Base');
    package M25::Other;
    sub new { my ($c, $v) = @_; bless [ $v ], $c }
    package M25::Mut;
    our @ISA = ();
    sub new { my ($c) = @_; bless {}, $c }
}
{
    my $grep_num_list = sub ($arr) {
        my @out = grep { $_ > 3 } @$arr;
        return \@out;
    };
    my $grep_num_scalar = sub ($arr) {
        my $cnt = grep { $_ > 3 } @$arr;
        return $cnt;
    };
    my $grep_str = sub ($arr, $want) {
        my @out = grep { defined($_) && $_ eq $want } @$arr;
        return \@out;
    };
    my $grep_len_ord = sub ($arr) {
        my @out = grep { length($_) >= 3 && ord($_) == 97 } @$arr;
        return \@out;
    };
    my $grep_or_exists = sub ($recs) {
        my @out = grep { exists($_->{hot}) || ($_->{v} // 0) > 10 } @$recs;
        return scalar(@out);
    };
    my $grep_oo = sub ($objs) {
        my $n_blessed = grep { defined(blessed($_)) } @$objs;
        my $n_isa     = grep { $_ isa M25::Base } @$objs;
        my $n_hash    = grep { (reftype($_) // '') eq 'HASH' } @$objs;
        return [$n_blessed, $n_isa, $n_hash];
    };

    my @objs = (
        M25::Base->new(1),
        M25::Sub->new(2),
        M25::Other->new(3),
        { plain => 1 },
        42,
    );
    my $st0 = Perl::JIT::stats();
    my ($gl, $gs, $gstr, $glo, $gor, $goo);
    for (1 .. 60) {
        $gl   = $grep_num_list->([1, 4, 2, 5, 3, 6]);
        $gs   = $grep_num_scalar->([1, 4, 2, 5, 3, 6]);
        $gstr = $grep_str->([undef, 'foo', 'bar', 'foo'], 'foo');
        $glo  = $grep_len_ord->(['ab', 'abc', 'bcd', 'aaaa']);
        $gor  = $grep_or_exists->([{ hot => 0 }, { v => 5 }, { v => 20 }]);
        $goo  = $grep_oo->(\@objs);
    }
    my $st1 = Perl::JIT::stats();

    is_deeply($gl, [4, 5, 6], 'pure grep list numeric exact');
    is($gs, 3, 'pure grep scalar numeric exact');
    is_deeply($gstr, ['foo', 'foo'], 'pure grep defined && eq exact');
    is_deeply($glo, ['abc', 'aaaa'], 'pure grep length && ord exact');
    is($gor, 2, 'pure grep exists || // exact');
    is_deeply($goo, [3, 2, 3], 'pure grep defined(blessed), isa, reftype exact');
    cmp_ok($st1->{regions_compiled}, '>=', $st0->{regions_compiled} + 5,
           'pure grep sites compiled natively');

    # Empty list
    is_deeply($grep_num_list->([]), [], 'pure grep empty list returns empty');
    is($grep_num_scalar->([]), 0, 'pure grep empty scalar returns 0');

    # Alias semantics on grep result
    my @al = (1, 5, 2, 6);
    my $grep_alias = sub ($arr) {
        for (grep { $_ > 3 } @$arr) {
            $_ *= 10;
        }
    };
    for (1 .. 60) {
        my @t = (1, 4);
        $grep_alias->(\@t);
    }
    $grep_alias->(\@al);
    is_deeply(\@al, [1, 50, 2, 60], 'pure grep preserves element aliasing');

    # @ISA mutation invalidates JitIsaPic inside grep
    my $mut = M25::Mut->new();
    my $isa_grep = sub ($arr) {
        my $c = grep { $_ isa M25::Base } @$arr;
        return $c;
    };
    for (1 .. 60) { $isa_grep->([$mut]); }
    is($isa_grep->([$mut]), 0, 'grep isa before @ISA mutation is 0');
    {
        no warnings 'once';
        @M25::Mut::ISA = ('M25::Base');
    }
    is($isa_grep->([$mut]), 1, 'grep isa after @ISA mutation invalidates PIC');
}

# =====================================================================
# 4. Tied scalar bailout in pure grep
# =====================================================================
{
    package M25::TiedNum;
    sub TIESCALAR { my ($c, $v) = @_; bless { v => $v, fetches => 0 }, $c }
    sub FETCH     { my ($self) = @_; $self->{fetches}++; return $self->{v} }
}
{
    my $grep_t = sub ($arr) {
        my $n = grep { $_ > 5 } @$arr;
        return $n;
    };
    for (1 .. 60) { $grep_t->([1, 10]); }

    tie my $ts, 'M25::TiedNum', 42;
    my $obj = tied($ts);
    my $n = $grep_t->([1, $ts, 2]);
    is($n, 1, 'pure grep bails cleanly on tied scalar');
    cmp_ok($obj->{fetches}, '>=', 1, 'tied FETCH ran after pure grep bailout');
}

# =====================================================================
# 5. Callout map & grep: direct sub, stateless sub adapter, poly method,
#    multi-value & 0-value return, $_ localization, die unwind, tail deopt
# =====================================================================
{
    package M25::WorkerA;
    sub new { my ($c, $k) = @_; bless { k => $k, calls => 0 }, $c }
    sub scale ($self, $x) { return $x * $self->{k}; }
    sub compute ($self, $x, $y) {
        my $s = $self->scale($x);
        $self->{calls} = $self->{calls} + 1;
        return $s + $y;
    }

    package M25::WorkerB;
    our @ISA = ('M25::WorkerA');
    sub scale ($self, $x) { return $x * $self->{k} + 1; }
}
{
    sub m25_double ($x) { return $x * 2; }
    sub m25_pair ($x)   { return ($x, $x * 10); }
    sub m25_empty ($x)  { return; }
    sub m25_reads_def   { return $_ * 5; }
    sub m25_is_even ($x){ return ($x % 2) == 0; }

    my $wa = M25::WorkerA->new(3);
    my $wb = M25::WorkerB->new(4);
    my @reqs = ([$wa, 5, 1], [$wb, 5, 2], [$wa, 2, 0], [$wb, 3, 1]);

    my $map_oo = sub ($r) {
        my @out = map { $_->[0]->compute($_->[1], $_->[2]) } @$r;
        return \@out;
    };
    my $map_direct = sub ($arr) {
        my @out = map { m25_double($_) } @$arr;
        return \@out;
    };
    my $map_multi_list = sub ($arr) {
        my @out = map { m25_pair($_) } @$arr;
        return \@out;
    };
    my $map_multi_scalar = sub ($arr) {
        my $n = map { m25_pair($_) } @$arr;
        return $n;
    };
    my $map_zero_list = sub ($arr) {
        my @out = map { m25_empty($_) } @$arr;
        return \@out;
    };
    my $map_zero_scalar = sub ($arr) {
        my $n = map { m25_empty($_) } @$arr;
        return $n;
    };
    my $map_def = sub ($arr) {
        my @out = map { m25_reads_def() } @$arr;
        return \@out;
    };
    my $grep_call = sub ($arr) {
        my @out = grep { m25_is_even($_) } @$arr;
        return \@out;
    };

    my ($oo_r, $dir_r, $ml_r, $ms_r, $zl_r, $zs_r, $def_r, $gc_r);
    for (1 .. 60) {
        $oo_r  = $map_oo->(\@reqs);
        $dir_r = $map_direct->([1, 2, 3]);
        $ml_r  = $map_multi_list->([2, 3]);
        $ms_r  = $map_multi_scalar->([2, 3, 4]);
        $zl_r  = $map_zero_list->([1, 2]);
        $zs_r  = $map_zero_scalar->([1, 2, 3]);
        $def_r = $map_def->([2, 4, 6]);
        $gc_r  = $grep_call->([1, 2, 3, 4, 5, 6]);
    }
    my $st_warm = Perl::JIT::stats();
    $oo_r = $map_oo->(\@reqs);
    my $st_after = Perl::JIT::stats();

    is_deeply($oo_r, [16, 23, 6, 14], 'callout map polymorphic OO compute exact');
    is($st_after->{entry_bailouts}, $st_warm->{entry_bailouts},
       'callout map polymorphic OO steady-state 0 entry bailouts');
    is($st_after->{mid_deopts}, $st_warm->{mid_deopts},
       'callout map polymorphic OO steady-state 0 mid-deopts');
    is_deeply($dir_r, [2, 4, 6], 'callout map direct stateless sub exact');
    is_deeply($ml_r, [2, 20, 3, 30], 'callout map multi-value list exact');
    is($ms_r, 6, 'callout map multi-value scalar count exact');
    is_deeply($zl_r, [], 'callout map 0-value list returns empty');
    is($zs_r, 0, 'callout map 0-value scalar count returns 0');
    is_deeply($def_r, [10, 20, 30], 'callout map syncs GvSV(PL_defgv) for callee reading $_');
    is_deeply($gc_r, [2, 4, 6], 'callout grep predicate exact');

    # $_ localization restored on both normal exit and die/exception unwind
    sub m25_may_die ($x) {
        die "boom:$x\n" if $x == 3;
        return $x + 100;
    }
    my $map_die = sub ($arr) {
        my @out = map { m25_may_die($_) } @$arr;
        return \@out;
    };
    for (1 .. 60) { $map_die->([1, 2]); }

    local $_ = 'outer_sentinel';
    my $ok_r = $map_die->([4, 5]);
    is_deeply($ok_r, [104, 105], 'callout map normal exit exact');
    is($_, 'outer_sentinel', 'outer $_ restored after callout map');

    my $died = eval { $map_die->([1, 2, 3, 4]); 1 };
    is($died, undef, 'callout map propagates callee die');
    is($@, "boom:3\n", 'callout map preserves $@ message');
    is($_, 'outer_sentinel', 'outer $_ restored after callout map die unwind');

    # Mid-iteration tail deopt NEVER re-executes side effects from iterations 0..i-1!
    my $side_calls = 0;
    sub m25_side ($x) {
        $side_calls++;
        return defined($x) ? $x + 10 : -1;
    }
    my $map_tail_deopt = sub ($arr) {
        # $_->[0] fails BEFORE m25_side is called when element 3 is undef (not an arrayref)
        my @out = map { m25_side($_->[0]) } @$arr;
        return \@out;
    };
    my $map_post_call_guard = sub ($arr) {
        # Guarded arithmetic AFTER callout is rejected statically so side effects never double-fire
        my @out = map { m25_side($_) + 10 } @$arr;
        return \@out;
    };
    for (1 .. 60) {
        $map_tail_deopt->([[1], [2]]);
        $map_post_call_guard->([1, 2]);
    }

    $side_calls = 0;
    my $st_td0 = Perl::JIT::stats();
    my $td_r = $map_tail_deopt->([[1], [2], [3], undef, [5]]);
    my $st_td1 = Perl::JIT::stats();
    is_deeply($td_r, [11, 12, 13, -1, 15], 'tail deopt returned all 5 elements');
    is($side_calls, 5, 'jit_mg_deopt_tail executed every iteration exactly once (0..2 not re-run)');
    cmp_ok($st_td1->{mid_deopts}, '>', $st_td0->{mid_deopts},
           'callout map pre-call guard failure triggered jit_mg_deopt_tail mid-deopt');

    $side_calls = 0;
    my $big = (1 << 62) * 2 - 1;
    my $pc_r = $map_post_call_guard->([1, 2, 3, $big, 5]);
    is($side_calls, 5, 'post-callout fallible op never double-executes side effects');
    is($pc_r->[0], 21, 'post-callout map element 0 exact');
    cmp_ok($pc_r->[3], '>', $big, 'post-callout map overflow element 3 exact');
}

# =====================================================================
# 6. Native G_LIST dispatch for standalone stateful subs (return $v vs return;)
# =====================================================================
{
    my $ssub_glist = sub ($x) {
        my $y = $x + 1;
        if ($x < 0) {
            return;
        }
        return $y * 10;
    };
    for (1 .. 60) { $ssub_glist->(1); }
    my $st0 = Perl::JIT::stats();
    my @r1 = $ssub_glist->(4);
    my @r0 = $ssub_glist->(-1);
    my $s0 = $ssub_glist->(-1);
    my $st1 = Perl::JIT::stats();

    is_deeply(\@r1, [50], 'standalone stateful sub native G_LIST 1-value return exact');
    is_deeply(\@r0, [], 'standalone stateful sub native G_LIST empty return yields ()');
    is($s0, undef, 'standalone stateful sub G_SCALAR empty return yields undef');
    is($st1->{regions_disabled}, $st0->{regions_disabled},
       'standalone stateful sub G_LIST does not trigger bailout disable');

    # Multi-item list map body with tail callout (B::Deparse / SQL::Abstract pattern)
    my %kv = map +($_ => m25_double($_)), (1, 2, 3);
    is_deeply(\%kv, { 1 => 2, 2 => 4, 3 => 6 },
              'multi-item map +($_ => call($_)) preserves prefix elements');
}

done_testing();
