use v5.44;
use strict;
use warnings;
use feature 'refaliasing';
no warnings 'experimental::refaliasing';
use Test::More;
use Perl::JIT;

Perl::JIT::enable();

# ---------------------------------------------------------------------------
# P0-1: M11 JIR_CALL_SUB_JIT box_svs stringification (no heap corruption / stale POK)
# ---------------------------------------------------------------------------
{
    sub m12a_my_len ($x) { my $l = length($x); return $l; }
    for (1 .. 60) { m12a_my_len('warm'); }

    my $sum = 0;
    for my $iter (1 .. 60) {
        $sum = 0;
        for my $i (1 .. 200) {
            $sum += m12a_my_len($i);
        }
    }
    # 1..9: 9*1=9, 10..99: 90*2=180, 100..200: 101*3=303 => 492
    is($sum, 492, 'P0-1: JIR_CALL_SUB_JIT IV boxing clears SVf_POK and avoids heap corruption');

    sub m12a_my_len_f ($x) { my $l = length($x); return $l; }
    for (1 .. 60) { m12a_my_len_f('warm'); }
    my $fsum = 0;
    for my $iter (1 .. 60) {
        $fsum = 0;
        my $x = 1.5;
        for my $i (1 .. 10) {
            $fsum += m12a_my_len_f($x);
            $x += 10.0;
        }
    }
    # "1.5"(3), "11.5"(4)x9 -> 3 + 36 = 39
    is($fsum, 39, 'P0-1: JIR_CALL_SUB_JIT NV boxing handles stringification safely');
}

# ---------------------------------------------------------------------------
# P0-2: Pattern B JIR_CALL_PERL UAF on @arr = () and delete $arr[0]
# ---------------------------------------------------------------------------
{
    my @arr;
    sub m12a_clear_arr {
        my $dummy = sprintf('%d', scalar(@arr));
        @arr = ();
        return $dummy;
    }

    my $sum = 0;
    for my $iter (1 .. 60) {
        @arr = (100, 200, 300);
        $sum = 0;
        for my $e (@arr) {
            m12a_clear_arr();
            $sum += $e;
        }
    }
    is($sum, 100, 'P0-2a: Pattern B pins iter_elem across JIR_CALL_PERL @arr = ()');

    my @arr2;
    sub m12a_delete_elem {
        my ($idx) = @_;
        my $dummy = sprintf('%d', $idx);
        delete $arr2[0] if $idx == 0;
        return $dummy;
    }

    my $sum2 = 0;
    for my $iter (1 .. 60) {
        @arr2 = (10, 20, 30);
        $sum2 = 0;
        my $k = 0;
        for my $e (@arr2) {
            m12a_delete_elem($k);
            $sum2 += $e;
            $k++;
        }
    }
    is($sum2, 60, 'P0-2b: Pattern B detects delete $arr[0] without AvFILLp change or UAF');
}

# ---------------------------------------------------------------------------
# P0-3: JIR_RELOAD_IV/NV dualvar, readonly, and mid-loop refaliasing
# ---------------------------------------------------------------------------
{
    # 3a. Stale PV dualvar after callee stringifies unboxed written IV
    my $dv = 1;
    my $logged = '';
    sub m12a_log_dv { $logged = sprintf('%s', "$dv"); }

    for my $iter (1 .. 60) {
        $dv = 1;
        for my $i (1 .. 5) {
            m12a_log_dv();
            $dv += 10;
        }
    }
    is("$dv", '51', 'P0-3a: stringified written IV has no stale PV after JIR_CALL_PERL');
    is($dv + 0, 51, 'P0-3a: numeric value exact');

    # 3b. Callee freezes written IV via SvREADONLY mid-loop
    sub m12a_freeze_arg {
        my $tmp = sprintf('%d', $_[1]);
        Internals::SvREADONLY($_[0], 1) if $_[1] == 1;
        return $tmp;
    }
    my $ro_err = '';
    for my $iter (1 .. 60) {
        my $x = 10;
        my $do_freeze = ($iter == 60) ? 1 : 0;
        eval {
            for my $i (1 .. 3) {
                if ($do_freeze && $i == 2) {
                    m12a_freeze_arg($x, 1);
                }
                else {
                    m12a_freeze_arg($x, 0);
                }
                $x += 5;
            }
        };
        $ro_err = $@ if $@;
    }
    like($ro_err, qr/read-only/i,
         'P0-3b: JIR_RELOAD_IV catches SVf_READONLY set inside JIR_CALL_PERL');

    # 3c. Mid-loop refaliasing \$h->{x} = \$_[0]
    my $h = { x => 0 };
    sub m12a_alias_it {
        my $tmp = sprintf('%d', $_[1]);
        if ($_[1] == 1) {
            \$h->{x} = \$_[0];
        }
        return $tmp;
    }
    my @seen;
    for my $iter (1 .. 60) {
        my $n = 0;
        $h = { x => 0 };
        @seen = ();
        my $do_al = ($iter == 60) ? 1 : 0;
        for my $i (1 .. 3) {
            if ($do_al && $i == 1) {
                m12a_alias_it($n, 1);
            }
            else {
                m12a_alias_it($n, 0);
            }
            $n += 10;
            push @seen, $h->{x};
        }
    }
    is_deeply(\@seen, [10, 20, 30],
              'P0-3c: JIR_RELOAD_IV detects mid-loop refaliasing and preserves alias');
}

# ---------------------------------------------------------------------------
# P0-4: M9 sub-JIT OP_RV2AV, multi-value OP_RETURN, and OP_SHIFT + $_[i]
# ---------------------------------------------------------------------------
{
    # 4a. scalar(@$aref) must NOT be miscompiled as scalar(@_)
    sub m12a_aref_len ($aref) { return scalar(@$aref); }
    my $al = 0;
    for (1 .. 60) { $al = m12a_aref_len([10, 20, 30, 40, 50]); }
    is($al, 5, 'P0-4a: sub-JIT does not miscompile scalar(@$aref) as scalar(@_)');

    # 4b. Multi-value return ($a, $b) must NOT drop elements in list context
    sub m12a_pair ($a, $b) { return ($a, $b); }
    my @pr;
    for (1 .. 60) { @pr = m12a_pair(10, 20); }
    is_deeply(\@pr, [10, 20], 'P0-4b: sub-JIT rejects multi-value return ($a, $b)');

    # 4c. my $self = shift; followed by $_[0] and $_[0]->{k}
    package M12A::ShiftObj {
        sub new { bless { k => $_[1] }, $_[0] }
        sub get_arg0 {
            my $self = shift;
            return $_[0];
        }
        sub get_arg0_k {
            my $self = shift;
            return $_[0]->{k};
        }
    }
    my $o1 = M12A::ShiftObj->new(111);
    my $o2 = M12A::ShiftObj->new(222);
    my ($g0, $gk);
    for (1 .. 60) {
        $g0 = $o1->get_arg0(42);
        $gk = $o1->get_arg0_k($o2);
    }
    is($g0, 42, 'P0-4c: sub-JIT OP_AELEMFAST accounts for prologue shift');
    is($gk, 222, 'P0-4c: sub-JIT OP_MULTIDEREF $_[0]->{k} accounts for prologue shift');
}

# ---------------------------------------------------------------------------
# P0-5: JIR_CALL_PERL pass-by-ref of JIT_VAR_LOOP_LOCAL (\$loc capture)
# ---------------------------------------------------------------------------
{
    my @refs;
    sub m12a_cap_ref {
        my $tmp = sprintf('%s', $_[0]);
        push @refs, \$_[0];
        return $tmp;
    }

    for my $iter (1 .. 60) {
        @refs = ();
        for my $i (1 .. 3) {
            my $loc = $i * 10;
            m12a_cap_ref($loc);
        }
    }
    is_deeply([ map { $$_ } @refs ], [10, 20, 30],
              'P0-5a: numeric loop-local captured by reference stays distinct per iter');

    for my $iter (1 .. 60) {
        @refs = ();
        for my $i (1 .. 3) {
            my $sloc = "v$i";
            m12a_cap_ref($sloc);
        }
    }
    is_deeply([ map { $$_ } @refs ], ['v1', 'v2', 'v3'],
              'P0-5b: SV loop-local captured by reference stays distinct per iter');
}

# ---------------------------------------------------------------------------
# P0-6: Ternary join type propagation in fe_infer_types
# ---------------------------------------------------------------------------
{
    my @got;
    sub m12a_take {
        my $tmp = sprintf('%s', defined $_[0] ? $_[0] : 'UNDEF');
        push @got, $tmp;
        return $tmp;
    }

    for my $iter (1 .. 60) {
        @got = ();
        for my $i (1 .. 4) {
            my $v = ($i > 2) ? 10 : 20;
            m12a_take($v);
        }
    }
    is_deeply(\@got, [20, 20, 10, 10],
              'P0-6: loop-local initialized from ternary propagates type and spills before call');
}

# ---------------------------------------------------------------------------
# P0-7: JIR_CALL_SUB_JIT aliasing guard with refaliased hash field
# ---------------------------------------------------------------------------
{
    package M12A::Box {
        sub get_x ($self) { my $t = $self->{x}; return $t; }
    }
    my $warm = bless { x => 1 }, 'M12A::Box';
    for (1 .. 60) { $warm->get_x(); }

    my $n = 0;
    my $o = bless { x => 0 }, 'M12A::Box';
    \$o->{x} = \$n;

    my $acc = 0;
    for my $iter (1 .. 60) {
        $n   = 0;
        $acc = 0;
        for (1 .. 5) {
            $n += 10;
            $acc += $o->get_x();
        }
    }
    is($acc, 150, 'P0-7: JIR_CALL_SUB_JIT guards against refaliased unboxed outer var');
}

# ---------------------------------------------------------------------------
# P1-8: jit_sv_subst_ascii self-replacement ($s =~ s/pat/$s/) no memcpy overlap
# ---------------------------------------------------------------------------
{
    my $res = '';
    for my $iter (1 .. 60) {
        my $s = 'abcdef';
        $s .= 'x' x 64;
        $s = substr($s, 0, 6);
        for (1 .. 2) {
            $s =~ s/ab/$s/;
        }
        $res = $s;
    }
    is($res, 'abcdefcdefcdefcdef', 'P1-8: self-replacement s/ab/$s/ produces exact result without overlap UB');
}

# ---------------------------------------------------------------------------
# P1-9: sub-JIT non-atomic heap write before fallthrough merge unboxing
# ---------------------------------------------------------------------------
{
    package M12A::PartialSet {
        sub gs { @_ > 1 ? ($_[0]->{x} = $_[1]) : 0 }
    }
    my $o = bless { x => 1 }, 'M12A::PartialSet';
    for (1 .. 60) { $o->gs(2); }
    $o->{x} = 'a';
    for (1 .. 2) {
        my $ig = $o->gs("$o->{x}!");
    }
    is($o->{x}, 'a!!', 'P1-9: sub-JIT does not double-execute heap write on fallthrough unbox');
}

# ---------------------------------------------------------------------------
# P1-10: GVN rewriting of JIR_CALL_SUB_JIT and JIR_CALL_PERL val_ids
# ---------------------------------------------------------------------------
{
    sub m12a_dbl ($x) { return $x * 2; }
    for (1 .. 60) { m12a_dbl(3); }

    my $s = 'hello';
    my $tot = 0;
    for my $iter (1 .. 60) {
        $tot = 0;
        for (1 .. 5) {
            $tot += m12a_dbl(length($s)) + m12a_dbl(length($s));
        }
    }
    is($tot, 100, 'P1-10a: GVN rewrites JIR_CALL_SUB_JIT arg_vals cleanly');

    my $facc = 0;
    sub m12a_take_f { my $x = sprintf('%.1f', $_[0]); $facc += $_[0]; return $x; }
    for my $iter (1 .. 60) {
        $facc = 0;
        my $f = 0.5;
        for my $i (1 .. 3) {
            $f = $i;
            $f = $i;
            m12a_take_f($f);
        }
    }
    is($facc, 6, 'P1-10b: GVN rewrites JIR_CALL_PERL arg_vals/spill_vals cleanly');
}

# ---------------------------------------------------------------------------
# P1-12b: Pattern A iterator $_[0] aliasing through JIR_CALL_PERL
# ---------------------------------------------------------------------------
{
    sub m12a_inc_iter {
        my $tmp = sprintf('%d', $_[0]);
        $_[0] += 10;
        return $tmp;
    }

    my $sum = 0;
    for my $iter (1 .. 60) {
        $sum = 0;
        for my $i (1 .. 3) {
            m12a_inc_iter($i);
            $sum += $i;
        }
    }
    is($sum, 36, 'P1-12b: Pattern A iterator mutated via $_[0] inside JIR_CALL_PERL matches Perl');
}

# ---------------------------------------------------------------------------
# P2-14: PL_sub_generation bump from unrelated sub does not kill sub-JIT
# ---------------------------------------------------------------------------
{
    sub m12a_add1 ($x) { return $x + 1; }
    for (1 .. 60) { m12a_add1(1); }

    my $tot = 0;
    for my $iter (1 .. 60) {
        $tot = 0;
        for my $i (1 .. 10) {
            $tot += m12a_add1($i);
        }
    }
    my $b0 = Perl::JIT::stats()->{entry_bailouts};
    eval 'sub m12a_unrelated_sub_def { return 99; }';
    for my $iter (1 .. 20) {
        $tot = 0;
        for my $i (1 .. 10) {
            $tot += m12a_add1($i);
        }
    }
    is($tot, 65, 'P2-14: result exact after unrelated sub definition');
    is(Perl::JIT::stats()->{entry_bailouts}, $b0,
       'P2-14: unrelated PL_sub_generation bump refreshes call guard with zero bailouts');
}

# ---------------------------------------------------------------------------
# P0: Stateless sub-JIT pre-write snapshot (HTTP::Message::_elem pattern)
# ---------------------------------------------------------------------------
{
    package Audit::ElemObj {
        sub new ($class, $v) { bless { _method => $v }, $class }
        sub _elem {
            my $self = shift;
            my $elem = shift;
            my $old  = $self->{$elem};
            $self->{$elem} = $_[0] if @_;
            return $old;
        }
        sub swap_param ($self, $old_arg, $new_val) {
            $self->{_method} = $new_val;
            return $old_arg;
        }
    }

    my $obj = Audit::ElemObj->new('GET');
    for (1 .. 60) {
        my $g = $obj->_elem('_method');
        die "unexpected $g" if $g ne 'GET';
    }
    is($obj->_elem('_method', 'DELETE'), 'GET',
       'stateless sub-JIT _elem setter returns pre-write $old instead of overwritten value');
    is($obj->_elem('_method'), 'DELETE',
       'stateless sub-JIT _elem setter stored new value');

    # Also test direct loop-JIT call to _elem setter and aliased param copy
    my @seen;
    my $obj2 = Audit::ElemObj->new('A');
    for my $k (1 .. 60) {
        push @seen, $obj2->_elem('_method', "V$k");
    }
    is($seen[0],  'A',   'direct loop call to _elem returns initial old value');
    is($seen[-1], 'V59', 'direct loop call to _elem returns previous iteration value');
    is($obj2->_elem('_method'), 'V60', 'final stored value exact');

    my $obj3 = Audit::ElemObj->new('ORIG');
    for (1 .. 60) { $obj3->swap_param('X', 'ORIG'); }
    is($obj3->swap_param($obj3->{_method}, 'UPDATED'), 'ORIG',
       'copied lexical parameter is not clobbered when aliasing mutated hash slot');
    is($obj3->{_method}, 'UPDATED', 'hash slot updated');
}

# ---------------------------------------------------------------------------
# P0: SVphv_HASKFLAGS UTF-8-flagged ASCII/Latin-1 keys in inline HEK probes
# (caught by Graph::Easy::label on extended CPAN corpus)
# ---------------------------------------------------------------------------
{
    my $k_lbl = 'label';
    utf8::upgrade($k_lbl);
    my $k_lat = "\xe4";
    utf8::upgrade($k_lat);
    my %uh = ( $k_lbl => 'My Graph', $k_lat => 'Umlaut' );

    # Stateless sub-JIT fetch + exists
    my $sub_fetch  = sub ($h) { return $h->{label} // 'MISS' };
    my $sub_exists = sub ($h) { return exists($h->{label}) ? 1 : 0 };
    # Stateful sub-JIT fetch + exists (with local + //= so it stays stateful)
    my $ssub_fetch = sub ($h) {
        my $v = $h->{label};
        $v //= 'MISS';
        return $v;
    };
    # Loop JIT fetch + exists (both ASCII utf8-flagged and Latin-1 key)
    my $loop_probe = sub ($arr) {
        my $hits = 0;
        for my $h (@$arr) {
            my $v = $h->{label};
            $hits++ if defined($v) && $v eq 'My Graph';
            $hits++ if exists($h->{label});
            $hits++ if exists($h->{"\xe4"}) && ($h->{"\xe4"} // '') eq 'Umlaut';
        }
        return $hits;
    };

    my @arr = (\%uh, \%uh, \%uh);
    my $st0 = Perl::JIT::stats();
    my ($sf, $se, $ssf, $lp);
    for (1 .. 100) {
        $sf  = $sub_fetch->(\%uh);
        $se  = $sub_exists->(\%uh);
        $ssf = $ssub_fetch->(\%uh);
        $lp  = $loop_probe->(\@arr);
    }
    my $st1 = Perl::JIT::stats();
    is($sf,  'My Graph', 'stateless sub-JIT finds UTF-8-flagged ASCII key in HASKFLAGS HV');
    is($se,  1,          'stateless sub-JIT exists() finds UTF-8-flagged ASCII key');
    is($ssf, 'My Graph', 'stateful sub-JIT finds UTF-8-flagged ASCII key in HASKFLAGS HV');
    is($lp,  9,          'loop JIT fetch + exists finds UTF-8-flagged ASCII & Latin-1 keys');
    is($st1->{mid_deopts}, $st0->{mid_deopts},
       'HASKFLAGS HV fallback produces zero mid-deopts');
}

done_testing();
