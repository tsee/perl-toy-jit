use v5.36;
use strict;
use warnings;
use Test::More;

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} //= 1;
}

use Perl::JIT;
use Hash::Util ();

ok(Perl::JIT::abi_ok(), 'Perl::JIT ABI ok');

# 1. Fresh array & hash population + aelemfastlex_store with 0 mid_deopts
{
    my @out;
    my @fixed = (0, 0, 0);
    my $href = {};
    my $fill = sub ($n, $h, $k) {
        for (my $i = 0; $i < $n; $i++) {
            $out[$i] = $i * 2;
            $fixed[0] = $i + 1;
            $h->{sum} = $i * 3;
            $h->{$k}  = $i * 4;
        }
        return $fixed[0];
    };
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    my $r = $fill->(20, $href, 'dyn');
    is($r, 20, 'aelemfastlex_store wrote final value');
    is($out[19], 38, 'Fresh lexical @out[$i] populated');
    is($href->{sum}, 57, 'Fresh HV const-key store populated');
    is($href->{dyn}, 76, 'Fresh HV dyn-key store populated');
    ok(Perl::JIT::stats()->{regions_compiled} > $c0, 'Store loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'Fresh container stores had 0 mid_deopts');
}

# 2. In-place array & hash overwrite (IV and NV) with 0 mid_deopts
{
    my $a = [10, 20, 30, 40];
    my $h = { x => 1, y => 2.5 };
    my $overwrite = sub ($aref, $href) {
        for (my $i = 0; $i < 4; $i++) {
            $aref->[$i] = $i * 100 + 1;
            $href->{x}  = $i + 10;
            $href->{y}  = $i + 0.5;
        }
        return $href->{x} + $href->{y};
    };
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    my $res = $overwrite->($a, $h);
    is($res, 16.5, 'In-place IV and NV overwrites match Perl');
    is_deeply($a, [1, 101, 201, 301], 'Array ref elements overwritten in place');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'In-place overwrites had 0 mid_deopts');
}

# 3. Compound +=, -=, *=, ++, -- on AV/HV/padav including I64 overflow -> NV
{
    my @arr = (10, 20, 30);
    my $a = [5, 6];
    my $h = { c => 100, f => 1.5 };
    my $compound = sub ($aref, $href) {
        for (my $i = 0; $i < 5; $i++) {
            $aref->[0] += 2;
            $aref->[1]--;
            $href->{c} -= 3;
            $href->{f} *= 2.0;
            $arr[1]++;
            $arr[2] += $i;
        }
        return "$aref->[0]:$aref->[1]:$href->{c}:$href->{f}:$arr[1]:$arr[2]";
    };
    is($compound->($a, $h), '15:1:85:48:25:40', 'Compound +=/-=/*=/++/-- on AV/HV/padav match Perl');

    my $ovf_h = { big => (1 << 62) + (1 << 61) };
    my $ovf_sub = sub ($href) {
        my $step = (1 << 62);
        for my $i (0 .. 2) {
            $href->{big} += $step;
        }
        return $href->{big};
    };
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    my $ovf_res = $ovf_h->{big};
    $ovf_res += (1 << 62) for 1 .. 3;
    is($ovf_sub->($ovf_h), $ovf_res, 'Compound += I64 overflow promotes to NV cleanly');
    ok(Perl::JIT::stats()->{mid_deopts} > $m0, 'Compound I64 overflow triggered deopt');
}

# 4. GVN aliasing safety: store must invalidate prior/aliased GVN loads
{
    my $a = [10, 20, 30];
    my $alias_test = sub ($x, $y) {
        my $s = 0;
        for (my $i = 0; $i < 3; $i++) {
            $x->[$i] = $x->[$i] + 1;
            $s += $x->[$i];
            $x->[$i] = 99;
            $s += $y->[$i];
        }
        return $s;
    };
    is($alias_test->($a, $a), (11 + 99) + (21 + 99) + (31 + 99),
       'Aliased container read after store observes updated value 99');
}

# 5. Semantic hazard deopt tests
{
    # 5a. Locked hash missing key write croaks
    my %rh = (a => 1);
    Hash::Util::lock_keys(%rh);
    my $rh_sub = sub ($href, $k) {
        for (my $i = 0; $i < 3; $i++) {
            $href->{$k} = $i;
        }
    };
    $rh_sub->(\%rh, 'a');
    is($rh{a}, 2, 'Locked hash valid key write succeeds');
    my $ok = eval { $rh_sub->(\%rh, 'missing'); 1 };
    ok(!$ok && $@ =~ /Attempt to access disallowed key/, 'Locked hash missing key write croaks');

    # 5b. Readonly array/element croaks
    my @ro_arr = (1, 2);
    Internals::SvREADONLY(@ro_arr, 1);
    my $ro_sub = sub ($aref) {
        for (my $i = 0; $i < 2; $i++) {
            $aref->[2] = 42;
        }
    };
    my $ro_ok = eval { $ro_sub->(\@ro_arr); 1 };
    ok(!$ro_ok && $@ =~ /Modification of a read-only value/, 'Readonly array write croaks via deopt');

    # 5c. Tied array & tied hash STORE called exact count
    {
        package TieStoreCount;
        sub TIEARRAY  { bless { s => 0, v => [] }, $_[0] }
        sub FETCHSIZE { scalar @{ $_[0]->{v} } }
        sub FETCH     { $_[0]->{v}[$_[1]] }
        sub STORE     { $_[0]->{s}++; $_[0]->{v}[$_[1]] = $_[2] }
        sub TIEHASH   { bless { s => 0, h => {} }, $_[0] }
        sub FETCH_H   { $_[0]->{h}{$_[1]} }
        sub STORE_H   { $_[0]->{s}++; $_[0]->{h}{$_[1]} = $_[2] }
    }
    {
        package TieHashCount;
        sub TIEHASH { bless { s => 0, h => {} }, $_[0] }
        sub FETCH   { $_[0]->{h}{$_[1]} }
        sub STORE   { $_[0]->{s}++; $_[0]->{h}{$_[1]} = $_[2] }
    }
    my (@ta, %th);
    my $ta_obj = tie @ta, 'TieStoreCount';
    my $th_obj = tie %th, 'TieHashCount';
    my $tie_sub = sub ($aref, $href) {
        for (my $i = 0; $i < 4; $i++) {
            $aref->[$i] = $i * 2;
            $href->{k}  = $i;
        }
    };
    $tie_sub->(\@ta, \%th);
    is($ta_obj->{s}, 4, 'Tied array STORE called 4 times');
    is($th_obj->{s}, 4, 'Tied hash STORE called 4 times');
    is($th{k}, 3, 'Tied hash final value matches');

    # 5d. Overwriting blessed object triggers DESTROY with materialized lexicals
    my $destroyed = 0;
    {
        package WatchDestroy;
        sub new     { bless { id => $_[1] }, $_[0] }
        sub DESTROY { $destroyed++ }
    }
    my $dh = { slot => WatchDestroy->new(1) };
    my $destroy_sub = sub ($href) {
        my $acc = 0;
        for (my $i = 0; $i < 3; $i++) {
            $acc += $i;
            $href->{slot} = 100 + $i;
        }
        return $acc;
    };
    is($destroy_sub->($dh), 3, 'Blessed overwrite loop preserves lexical accumulator');
    is($destroyed, 1, 'Overwriting blessed object invoked DESTROY');
    is($dh->{slot}, 102, 'Blessed slot overwritten cleanly');

    # 5e. Negative index store matches Perl
    my $neg_a = [10, 20, 30];
    my $neg_sub = sub ($aref) {
        my $idx = -1;
        for (my $i = 0; $i < 3; $i++) {
            $aref->[$idx] = 5 + $i;
        }
    };
    $neg_sub->($neg_a);
    is($neg_a->[2], 7, 'Negative array index store matches Perl');

    # 5f. Pattern B growing iterated array safely deopts without UAF
    my @grow = (1, 2, 3);
    my $grow_sub = sub {
        my $s = 0;
        for my $x (@grow) {
            $s += $x;
            $grow[3] = 10 if $x == 1;
        }
        return $s;
    };
    is($grow_sub->(), 16, 'Pattern B growing iterated array deopts safely and matches Perl');

    # 5g. Mixed compound container write followed by pad compound write & scalar-context +=
    my $mix_a = [10];
    my $mix_sub = sub ($aref) {
        my $acc = 0;
        my $v = 0;
        for (my $i = 0; $i < 4; $i++) {
            $aref->[0] += 2;
            $acc += 3;
            $v = ($aref->[0] += 1);
        }
        return "$aref->[0]:$acc:$v";
    };
    is($mix_sub->($mix_a), '22:12:22',
       'Compound container write + pad write + scalar-context += do not leak is_sv_lval');
}

done_testing();
