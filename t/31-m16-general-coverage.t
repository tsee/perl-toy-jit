use v5.44;
use strict;
use warnings;
use Test::More;
use B ();
use Perl::JIT;

# =========================================================================
# Part 1: M16a-1 exception-unwind PL_comppad/PL_curpad preservation
# =========================================================================

{
    my ($buf, $pos, $len, $flag_utf8);

    sub m16_unwind_skip {
        while ($pos < $len) {
            my $c = substr($buf, $pos, 1);
            if ($c eq ' ') {
                $pos++;
            }
            else {
                last;
            }
        }
    }

    sub m16_unwind_parse_str {
        my $out = '';
        while ($pos < $len) {
            my $c = substr($buf, $pos, 1);
            $pos++;
            if ($c eq '"') {
                return $out;
            }
            if ($c eq '!') {
                die "m16_bad_char\n";
            }
            $out .= $c;
        }
        die "m16_unterminated\n";
    }

    sub m16_unwind_value {
        m16_unwind_skip();
        my $c = substr($buf, $pos, 1);
        $pos++;
        if ($c eq '"') {
            return m16_unwind_parse_str();
        }
        if ($c eq '[') {
            my @arr;
            while ($pos < $len) {
                m16_unwind_skip();
                if (substr($buf, $pos, 1) eq ']') {
                    $pos++;
                    return \@arr;
                }
                push @arr, m16_unwind_value();
            }
            die "m16_unclosed_array\n";
        }
        die "m16_unexpected\n";
    }

    sub m16_unwind_entry {
        ($buf) = @_;
        $pos = 0;
        $len = length($buf);
        $flag_utf8 = undef;
        return m16_unwind_value();
    }

    # Warm up so stateful sub + loop wrappers compile.
    my $last_res;
    for (1 .. 70) {
        $last_res = m16_unwind_entry('["alpha" "beta"]');
    }
    is_deeply($last_res, ['alpha', 'beta'], 'M16a-1 nested stateful/loop parser baseline');

    # Caller with a large pad (>= 40 lexicals) catches an exception thrown from
    # inside nested JIT loop + stateful sub across an outer CXt_SUB frame.
    sub m16_large_pad_catcher {
        my ($s01, $s02, $s03, $s04, $s05, $s06, $s07, $s08, $s09, $s10) = (1 .. 10);
        my ($s11, $s12, $s13, $s14, $s15, $s16, $s17, $s18, $s19, $s20) = (11 .. 20);
        my ($s21, $s22, $s23, $s24, $s25, $s26, $s27, $s28, $s29, $s30) = (21 .. 30);
        my ($s31, $s32, $s33, $s34, $s35, $s36, $s37, $s38, $s39, $s40) = (31 .. 40);
        my $caught = '';
        eval {
            m16_unwind_entry('["ok" "boom!"]');
        };
        $caught = $@ // '';
        my $sum = $s01 + $s10 + $s20 + $s30 + $s40;
        return ($caught, $sum);
    }

    my ($err, $pad_sum) = m16_large_pad_catcher();
    is($err, "m16_bad_char\n", 'M16a-1 exception caught across outer CXt_SUB');
    is($pad_sum, 101, 'M16a-1 caller PL_curpad preserved intact after unwind');
    is(B::svref_2object(\&m16_unwind_value)->DEPTH, 0,
       'M16a-1 recursive stateful sub CvDEPTH restored to 0 after unwind');
    is(B::svref_2object(\&m16_unwind_parse_str)->DEPTH, 0,
       'M16a-1 inner stateful sub CvDEPTH restored to 0 after unwind');
}

# =========================================================================
# Part 2: M16a-2 cleared non-SVt_NULL undef scalars in truthiness fast paths
# =========================================================================

{
    # Create scalars upgraded to SVt_IV, SVt_NV, SVt_PV, then cleared to undef.
    my $u_iv = 42;      $u_iv = undef;
    my $u_nv = 3.14;    $u_nv = undef;
    my $u_pv = 'hello'; $u_pv = undef;
    my $t_pv = 'yes';

    sub m16_truthy_loop {
        my ($n, $a, $b, $c, $d) = @_;
        my $cnt = 0;
        for my $i (1 .. $n) {
            $cnt += 1 if $a;
            $cnt += 2 if $b;
            $cnt += 4 if $c;
            $cnt += 8 if $d;
            $cnt += 16 unless $a || $b || $c;
        }
        return $cnt;
    }

    sub m16_truthy_sub {
        my ($x) = @_;
        return $x ? 1 : 0;
    }

    # Warm up first, then check zero mid-deopts on cleared non-SVt_NULL undefs.
    my $r1 = m16_truthy_loop(70, $u_iv, $u_nv, $u_pv, $t_pv);
    my $mid_before = Perl::JIT::stats()->{mid_deopts};
    my $r2 = m16_truthy_loop(100, $u_iv, $u_nv, $u_pv, $t_pv);
    my $mid_after  = Perl::JIT::stats()->{mid_deopts};
    is($r1, 70 * 24, 'M16a-2 cleared undef truthiness loop warmup result');
    is($r2, 100 * 24, 'M16a-2 cleared undef truthiness loop steady-state result');
    is($mid_after, $mid_before, 'M16a-2 zero mid-deopts on cleared IV/NV/PV undefs');

    # Sub-JIT truthiness on cleared non-SVt_NULL undefs.
    for (1 .. 70) { m16_truthy_sub($t_pv); }
    my $bail_before = Perl::JIT::stats()->{entry_bailouts};
    is(m16_truthy_sub($u_iv), 0, 'M16a-2 sub-JIT truthy on cleared SVt_IV undef');
    is(m16_truthy_sub($u_nv), 0, 'M16a-2 sub-JIT truthy on cleared SVt_NV undef');
    is(m16_truthy_sub($u_pv), 0, 'M16a-2 sub-JIT truthy on cleared SVt_PV undef');
    is(m16_truthy_sub($t_pv), 1, 'M16a-2 sub-JIT truthy on true PV');
    is(Perl::JIT::stats()->{entry_bailouts}, $bail_before,
       'M16a-2 zero sub-JIT bailouts on cleared undef scalars');
}

# =========================================================================
# Part 3: M16b loop-JIT @$aref pop/shift/$# and computed aelem/helem/exists
# =========================================================================

{
    sub m16_pop_shift_aref {
        my ($q) = @_;
        my $sum = 0;
        while ($#$q >= 0) {
            my $tail = pop @$q;
            $sum += $tail;
            if ($#$q >= 0) {
                my $head = shift @$q;
                $sum += $head * 2;
            }
        }
        return $sum;
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $ps_res = 0;
    for (1 .. 70) {
        my $q = [1, 2, 3, 4, 5, 6];
        $ps_res = m16_pop_shift_aref($q);
    }
    # pops: 6, 5, 4 (sum=15); shifts: 1, 2, 3 (2*sum=12); total=27
    is($ps_res, 27, 'M16b pop/shift/@$aref and $#$aref loop result');
    ok(Perl::JIT::stats()->{regions_compiled} > $c0,
       'M16b pop/shift/$#$aref loop compiled');

    # Void-context pop/shift on @$aref
    sub m16_pop_shift_void {
        my ($q, $k) = @_;
        while ($#$q >= $k) {
            pop @$q;
            shift @$q if $#$q >= $k;
        }
        return scalar(@$q);
    }
    my $vr = 0;
    for (1 .. 70) {
        my $q = [1 .. 10];
        $vr = m16_pop_shift_void($q, 4);
    }
    is($vr, 4, 'M16b void-context pop/shift @$aref trims to target length');

    # Pattern B iter var holding arrayrefs: pop @$a inside for my $a (@queues)
    sub m16_pop_iter_aref {
        my ($queues) = @_;
        my $acc = 0;
        for my $a (@$queues) {
            $acc += pop(@$a) if $#$a >= 0;
        }
        return $acc;
    }
    my $ir = 0;
    for (1 .. 70) {
        my @qs = ([1, 10], [2, 20], [3, 30], []);
        $ir = m16_pop_iter_aref(\@qs);
    }
    is($ir, 60, 'M16b pop @$a on Pattern B iter variable');

    # Deopt safety: undef ref under strict throws via deopt; tied/readonly bails cleanly
    {
        my $u = undef;
        my $ok_u = eval { m16_pop_shift_aref($u); 1 };
        ok(!$ok_u && $@ =~ /undefined value as an ARRAY reference/,
           'M16b $#$undef deopts safely and throws strict error');
    }
    {
        package M16TiedArr;
        sub TIEARRAY  { bless [@_[1..$#_]], $_[0] }
        sub FETCHSIZE { scalar(@{$_[0]}) }
        sub POP       { pop @{$_[0]} }
        sub SHIFT     { shift @{$_[0]} }
        sub FETCH     { $_[0][$_[1]] }
    }
    {
        tie my @ta, 'M16TiedArr', 1, 2, 3, 4;
        is(m16_pop_shift_aref(\@ta), 4 + 2*1 + 3 + 2*2,
           'M16b tied @$aref deopts cleanly to Perl');
    }
    {
        my $ro = [1, 2, 3];
        Internals::SvREADONLY(@$ro, 1);
        my $died = !eval { m16_pop_shift_aref($ro); 1 };
        ok($died, 'M16b readonly @$aref pop throws via deopt');
        Internals::SvREADONLY(@$ro, 0);
    }

    # Computed-index array reads ($a->[$i + 1], $arr[$i + 1]) and
    # computed-key hash reads/exists ($h->{"k$i"}, $hash{"k$i"}).
    sub m16_computed_aelem_helem {
        my ($aref, $href, $n) = @_;
        my @arr  = (100, 200, 300, 400, 500, 600);
        my %hash = (k0 => 10, k1 => 20, k2 => 30, k3 => 40);
        my $sum  = 0;
        my $hits = 0;
        for my $i (0 .. $n - 1) {
            my $av = $aref->[$i + 1];
            my $lv = $arr[$i + 1];
            $sum += ($av // 0) + ($lv // 0);
            if (exists $href->{"k$i"}) {
                $hits++;
                $sum += $href->{"k$i"};
            }
            if (exists $hash{"k$i"}) {
                $hits += 10;
                $sum += $hash{"k$i"};
            }
        }
        return ($sum, $hits);
    }

    my $c1 = Perl::JIT::stats()->{regions_compiled};
    my $mid1 = Perl::JIT::stats()->{mid_deopts};
    my ($csum, $chits);
    my $a_in = [10, 20, 30, 40, 50, 60];
    my $h_in = { k0 => 1, k1 => 2, k2 => 3, k4 => 5 };
    for (1 .. 70) {
        ($csum, $chits) = m16_computed_aelem_helem($a_in, $h_in, 4);
    }
    # aref[1..4] = 20+30+40+50 = 140
    # arr[1..4]  = 200+300+400+500 = 1400
    # href k0..k3: k0,k1,k2 exist -> 1+2+3 = 6 (hits=3)
    # hash k0..k3: k0..k3 exist -> 10+20+30+40 = 100 (hits=40)
    is($csum, 1646, 'M16b computed aelem/helem/exists loop sum');
    is($chits, 43, 'M16b computed exists hit counts');
    ok(Perl::JIT::stats()->{regions_compiled} > $c1,
       'M16b computed aelem/helem/exists loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $mid1,
       'M16b zero mid-deopts on steady-state computed aelem/helem/exists');

    # Out-of-bounds positive index returns undef; negative index deopts cleanly.
    my ($csum_oob, $chits_oob) = m16_computed_aelem_helem([10, 20], { k0 => 5 }, 5);
    # aref[1..5] = 20 + 0*4 = 20; arr[1..5] = 200+300+400+500+600 = 2000;
    # href k0=5 (1); hash k0..k3=100 (40)
    is($csum_oob, 2125, 'M16b out-of-bounds positive computed aelem returns undef');
    is($chits_oob, 41, 'M16b partial hash exists hits accurate');

    # Mid-expression deopt with JT_AV / JT_HV live on operand stack (negative index / SV overflow).
    sub m16_mid_stack_deopt {
        my ($aref, $href, $delta, $kbase) = @_;
        my $acc = 0;
        for my $i (0 .. 3) {
            $acc += ($aref->[$i + $delta] // 0);
            $acc += ($href->{"${kbase}$i"} // 0);
        }
        return $acc;
    }
    for (1 .. 70) {
        m16_mid_stack_deopt([10, 20, 30, 40], { x0 => 1, x1 => 2, x2 => 3, x3 => 4 }, 0, 'x');
    }
    # Negative index triggers deopt at OP_AELEM with JT_AV on stack!
    is(m16_mid_stack_deopt([10, 20, 30, 40], { x0 => 1, x1 => 2, x2 => 3, x3 => 4 }, -2, 'x'),
       30 + 40 + 10 + 20 + 1 + 2 + 3 + 4,
       'M16b negative computed index deopts cleanly with JT_AV on stack');
    # Signed 64-bit overflow in index expression while JT_AV is on stack!
    my $big = (1 << 62);
    is(m16_mid_stack_deopt([10, 20], {}, $big, 'x'), 0,
       'M16b overflow inside index expression deopts cleanly with JT_AV on stack');
}

# =========================================================================
# Part 4: M16c sub-JIT outer @ARRAY, $#$ref/$#OUTER, scalar(@$ref)/@OUTER
# =========================================================================

{
    my @OUTER_TBL = ('zero', 'one', 'two', 'three');
    my @EMPTY_TBL = ();

    sub m16_sub_outer_elem   { return $OUTER_TBL[2]; }
    sub m16_sub_outer_oob    { return $OUTER_TBL[9]; }
    sub m16_sub_outer_arylen { return $#OUTER_TBL; }
    sub m16_sub_empty_arylen { return $#EMPTY_TBL; }
    sub m16_sub_outer_len    { return scalar(@OUTER_TBL); }
    sub m16_sub_outer_bool   { return @OUTER_TBL ? 1 : 0; }
    sub m16_sub_empty_bool   { return @EMPTY_TBL ? 1 : 0; }
    sub m16_sub_level_defgv  { return $#{ $_[0]->{offset} }; }
    sub m16_sub_level_padsv  { my ($self) = @_; return $#{ $self->{offset} }; }
    sub m16_sub_arylen_ref   { my ($arr) = @_; return $#$arr; }
    sub m16_sub_len_ref      { return scalar(@{$_[0]->{items}}); }
    sub m16_sub_bool_ref     { return @{$_[0]->{items}} ? 1 : 0; }
    sub m16_sub_aelem_comp   { my ($a, $i) = @_; return $a->[$i + 1]; }
    sub m16_sub_helem_comp   { my ($h, $k) = @_; return $h->{$k}; }

    my $obj = { offset => [10, 20, 30, 40], items => [5, 6] };
    my $obj_empty = { offset => [], items => [] };
    my $arr = [100, 200, 300];
    my $h   = { foo => 'bar', baz => 99 };

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    for (1 .. 70) {
        m16_sub_outer_elem();
        m16_sub_outer_oob();
        m16_sub_outer_arylen();
        m16_sub_empty_arylen();
        m16_sub_outer_len();
        m16_sub_outer_bool();
        m16_sub_empty_bool();
        m16_sub_level_defgv($obj);
        m16_sub_level_padsv($obj);
        m16_sub_arylen_ref($arr);
        m16_sub_len_ref($obj);
        m16_sub_bool_ref($obj);
        m16_sub_aelem_comp($arr, 1);
        m16_sub_helem_comp($h, 'foo');
    }
    my $c1 = Perl::JIT::stats()->{regions_compiled};
    cmp_ok($c1 - $c0, '>=', 14, 'M16c all 14 sub-JIT accessors compiled');

    my $b0 = Perl::JIT::stats()->{entry_bailouts};
    is(m16_sub_outer_elem(), 'two', 'M16c sub-JIT outer @ARRAY element');
    is(m16_sub_outer_oob(), undef, 'M16c sub-JIT outer @ARRAY out-of-bounds undef');
    is(m16_sub_outer_arylen(), 3, 'M16c sub-JIT $#OUTER');
    is(m16_sub_empty_arylen(), -1, 'M16c sub-JIT $#EMPTY == -1');
    is(m16_sub_outer_len(), 4, 'M16c sub-JIT scalar(@OUTER)');
    is(m16_sub_outer_bool(), 1, 'M16c sub-JIT @OUTER truthy');
    is(m16_sub_empty_bool(), 0, 'M16c sub-JIT @EMPTY falsy');
    is(m16_sub_level_defgv($obj), 3, 'M16c sub-JIT $#{ $_[0]->{offset} }');
    is(m16_sub_level_defgv($obj_empty), -1, 'M16c sub-JIT $#{ $_[0]->{offset} } empty == -1');
    is(m16_sub_level_padsv($obj), 3, 'M16c sub-JIT $#{ $self->{offset} }');
    is(m16_sub_arylen_ref($arr), 2, 'M16c sub-JIT $#$arr');
    is(m16_sub_arylen_ref([]), -1, 'M16c sub-JIT $#[] == -1');
    is(m16_sub_len_ref($obj), 2, 'M16c sub-JIT scalar(@{$_[0]->{items}})');
    is(m16_sub_len_ref($obj_empty), 0, 'M16c sub-JIT scalar(@{$_[0]->{items}}) empty == 0');
    is(m16_sub_bool_ref($obj), 1, 'M16c sub-JIT @{$_[0]->{items}} ? 1 : 0 non-empty');
    is(m16_sub_bool_ref($obj_empty), 0, 'M16c sub-JIT @{$_[0]->{items}} ? 1 : 0 empty');
    is(m16_sub_aelem_comp($arr, 1), 300, 'M16c sub-JIT computed $a->[$i + 1]');
    is(m16_sub_helem_comp($h, 'baz'), 99, 'M16c sub-JIT runtime $h->{$k}');
    is(Perl::JIT::stats()->{entry_bailouts}, $b0,
       'M16c zero entry bailouts on valid steady-state calls');

    # Autovivification bailout: $#{ $h->{offset} } on missing key MUST autovivify []
    my $missing_obj = {};
    is(m16_sub_level_defgv($missing_obj), -1,
       'M16c $#{ $_[0]->{offset} } on missing key returns -1 via bailout');
    ok(exists $missing_obj->{offset} && ref($missing_obj->{offset}) eq 'ARRAY',
       'M16c $#{ $_[0]->{offset} } preserves Perl autovivification');

    my $missing_obj2 = {};
    is(m16_sub_level_padsv($missing_obj2), -1,
       'M16c $#{ $self->{offset} } on missing key returns -1 via bailout');
    ok(exists $missing_obj2->{offset} && ref($missing_obj2->{offset}) eq 'ARRAY',
       'M16c $#{ $self->{offset} } preserves Perl autovivification');

    # Non-arrayref bailout throws Perl error cleanly
    my $bad_ok = eval { m16_sub_arylen_ref({ not => 'array' }); 1 };
    ok(!$bad_ok, 'M16c $#$hashref bails out and throws Perl error');

    # Negative index bailout in sub-JIT computed aelem
    is(m16_sub_aelem_comp($arr, -2), 300, 'M16c negative index bails out cleanly');

    # CvCLONED closures capturing distinct outer @ARRAYs
    sub make_array_closures {
        my @captured = @_;
        return (
            sub { return $captured[1]; },
            sub { return $#captured; },
            sub { return scalar(@captured); },
        );
    }
    my ($get_a, $max_a, $len_a) = make_array_closures('a0', 'a1', 'a2');
    my ($get_b, $max_b, $len_b) = make_array_closures('b0', 'b1', 'b2', 'b3', 'b4');
    for (1 .. 70) {
        $get_a->();
        $max_a->();
        $len_a->();
    }
    is($get_a->(), 'a1', 'M16c CvCLONED closure A outer @ARRAY elem');
    is($get_b->(), 'b1', 'M16c CvCLONED closure B outer @ARRAY elem');
    is($max_a->(), 2, 'M16c CvCLONED closure A $#captured');
    is($max_b->(), 4, 'M16c CvCLONED closure B $#captured');
    is($len_a->(), 3, 'M16c CvCLONED closure A scalar(@captured)');
    is($len_b->(), 5, 'M16c CvCLONED closure B scalar(@captured)');

    # Mutation of outer @OUTER_TBL is visible immediately
    push @OUTER_TBL, 'four';
    is(m16_sub_outer_arylen(), 4, 'M16c $#OUTER reflects live array growth');
    is(m16_sub_outer_len(), 5, 'M16c scalar(@OUTER) reflects live array growth');
    pop @OUTER_TBL;
}

# =========================================================================
# Part 5: M16 compiler-review P0/P1/P2 regression tests
# =========================================================================

{
    # P0 #2: Mutating op while JT_HV is on operand stack must not compile/UAF.
    sub m16_uaf_undef_key {
        my ($n) = @_;
        my $acc = 0;
        for my $i (1 .. $n) {
            my $hr = { a => $i };
            my $v = $hr->{ (undef $hr) // 'a' };
            $acc += ($v // 0);
        }
        return $acc;
    }
    my $c_uaf0 = Perl::JIT::stats()->{regions_compiled};
    my $uaf_res = m16_uaf_undef_key(70);
    is(Perl::JIT::stats()->{regions_compiled}, $c_uaf0,
       'M16 audit P0 #2: $hr->{ undef($hr) } rejected (no bare JT_HV across undef)');
    ok(defined $uaf_res, 'M16 audit P0 #2: $hr->{ undef($hr) } completes cleanly');

    # P1 #4: Stateful-sub OP_PADRANGE + OP_AASSIGN atomicity when dst holds SvROK.
    {
        my ($sa, $sb, $sn);
        sub m16_aassign_atomic {
            ($sa, $sb) = ($sa + 1, $sn);
            return $sa;
        }
        sub m16_aassign_driver {
            my ($iters, $init_b) = @_;
            $sa = 0;
            $sb = $init_b;
            $sn = 10;
            my $last = 0;
            for my $i (1 .. $iters) {
                $last = m16_aassign_atomic();
            }
            return ($last, $sa, $sb);
        }
        my ($l1, $a1, $b1) = m16_aassign_driver(70, 0);
        is($a1, 70, 'M16 audit P1 #4: warmup atomic aassign count');
        # Now $sb starts as a reference (SvROK): must NOT double-increment $sa on deopt!
        my ($l2, $a2, $b2) = m16_aassign_driver(1, { ref => 1 });
        is($a2, 1, 'M16 audit P1 #4: ($sa, $sb) = ($sa + 1, $sn) atomic when $sb is SvROK');
        is($b2, 10, 'M16 audit P1 #4: $sb updated cleanly via deopt');
    }

    # P2 #7: Deep recursion warning at depth 100 preserved when calling sub-JIT from loop.
    {
        sub m16_rec_count {
            my ($n) = @_;
            return $n <= 0 ? 0 : 1 + m16_rec_count($n - 1);
        }
        sub m16_rec_caller {
            my ($iters, $depth) = @_;
            my $s = 0;
            for my $i (1 .. $iters) {
                $s += m16_rec_count($depth);
            }
            return $s;
        }
        is(m16_rec_caller(70, 5), 350, 'M16 audit P2 #7: shallow sub-JIT recursion');
        my $warned = '';
        local $SIG{__WARN__} = sub { $warned .= $_[0] };
        is(m16_rec_caller(1, 105), 105, 'M16 audit P2 #7: depth 105 returns exact result');
        like($warned, qr/Deep recursion on subroutine/,
             'M16 audit P2 #7: Deep recursion warning preserved at depth 100');
    }
}

done_testing();
