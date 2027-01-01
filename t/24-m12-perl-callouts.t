use v5.44;
use strict;
use warnings;
use Test::More;
use JSON::PP ();
use Perl::JIT;

Perl::JIT::enable();

sub compiled_count { return Perl::JIT::stats()->{regions_compiled}; }

# ---------------------------------------------------------------------------
# 1. Direct function JIR_CALL_PERL: void & scalar context, 0..10 args,
#    IV / NV / SV / BOOL marshaling
# ---------------------------------------------------------------------------
{
    my $void_calls = 0;
    # Use join/sprintf inside callees so they cannot be Tier-1 inlined or Tier-2 sub-JITted
    sub m12_void_bump {
        $void_calls += 1;
        my $tmp = sprintf('%d', $void_calls);
        return $tmp;
    }
    sub m12_sum10 {
        my ($a0, $a1, $a2, $a3, $a4, $a5, $a6, $a7, $a8, $a9) = @_;
        my $tag = join(':', $a8, $a9 ? 'T' : 'F');
        return sprintf('%.1f|%s', $a0 + $a1 + $a2 + $a3 + $a4 + $a5 + $a6 + $a7, $tag);
    }

    my $c0 = compiled_count();
    my $d0 = Perl::JIT::stats()->{mid_deopts};
    my $last = '';
    for my $iter (1 .. 60) {
        my $acc = 0;
        my $f   = 0.5;
        my $s   = 'ok';
        for my $i (1 .. 5) {
            m12_void_bump();
            $last = m12_sum10($i, 2, 3, 4, $f, 1.5, $acc, 1, $s, ($i > 2));
            $acc += $i;
        }
    }
    cmp_ok(compiled_count(), '>', $c0, 'Pattern A loop with void+10-arg JIR_CALL_PERL compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $d0, 'void+10-arg JIR_CALL_PERL had zero mid-deopts');
    is($void_calls, 300, 'void JIR_CALL_PERL called exact number of times');
    # On i=5: acc=10, sum = 5+2+3+4+0.5+1.5+10+1 = 27.0, tag = ok:T
    is($last, '27.0|ok:T', '10-arg IV/NV/SV/BOOL marshaling exact');
}

# ---------------------------------------------------------------------------
# 2. Method JIR_CALL_PERL: polymorphism, AUTOLOAD, and Pkg->new(...) in push
# ---------------------------------------------------------------------------
{
    package M12::Base {
        sub new {
            my ($class, %args) = @_;
            return bless { v => ($args{v} // 0), tag => ($args{tag} // '') }, $class;
        }
        sub compute {
            my ($self, $k) = @_;
            return sprintf('%s:%d', $self->{tag}, $self->{v} + $k);
        }
    }
    package M12::Sub {
        our @ISA = ('M12::Base');
        sub compute {
            my ($self, $k) = @_;
            return sprintf('%s:%d', $self->{tag}, $self->{v} * $k);
        }
    }
    package M12::Auto {
        our $AUTOLOAD;
        sub new { bless { n => $_[1] }, $_[0] }
        sub AUTOLOAD {
            my ($self, $k) = @_;
            (my $m = $AUTOLOAD) =~ s/.*:://;
            return if $m eq 'DESTROY';
            return sprintf('%s=%d', $m, $self->{n} + $k);
        }
    }

    my @objs;
    my $c0 = compiled_count();
    for my $iter (1 .. 60) {
        @objs = ();
        for my $i (1 .. 6) {
            if ($i > 3) {
                push @objs, M12::Sub->new(v => $i, tag => 'S');
            }
            else {
                push @objs, M12::Base->new(v => $i, tag => 'B');
            }
        }
    }
    cmp_ok(compiled_count(), '>', $c0, 'push @objs, Class->new(...) loop compiled');
    is(scalar(@objs), 6, 'Class->new(...) push built 6 objects');

    my $c1 = compiled_count();
    my $out = '';
    for my $iter (1 .. 60) {
        $out = '';
        for my $o (@objs) {
            $out .= $o->compute(3) . ';';
        }
    }
    cmp_ok(compiled_count(), '>', $c1, 'polymorphic Pattern B method JIR_CALL_PERL compiled');
    is($out, 'B:4;B:5;B:6;S:12;S:15;S:18;', 'polymorphic Base/Sub dispatch exact');

    my @autos = map { M12::Auto->new($_) } 1 .. 4;
    my $aout = '';
    for my $iter (1 .. 60) {
        $aout = '';
        for my $a (@autos) {
            $aout .= $a->magic_meth(10) . ',';
        }
    }
    is($aout, 'magic_meth=11,magic_meth=12,magic_meth=13,magic_meth=14,',
       'AUTOLOAD method JIR_CALL_PERL dispatch exact');
}

# ---------------------------------------------------------------------------
# 3. Shared lexical spill & reload (IV->IV, NV->NV, and IV->PV clean deopt)
# ---------------------------------------------------------------------------
{
    my $shared_iv = 0;
    my $shared_nv = 0.0;
    my $call_cnt  = 0;

    my $mut_ok = sub {
        my ($step) = @_;
        $call_cnt++;
        $shared_iv += $step;
        $shared_nv += 0.25;
        return join('', 'ok', $step);
    };
    sub m12_bump_shared {
        $call_cnt++;
        $shared_iv += $_[0];
        $shared_nv += 0.5;
        my $s = sprintf('%d', $shared_iv);
        return $s;
    }

    my $c0 = compiled_count();
    my $d0 = Perl::JIT::stats()->{mid_deopts};
    for my $iter (1 .. 60) {
        $shared_iv = 0;
        $shared_nv = 0.5;
        my $i = 0;
        while ($i < 5) {
            $shared_iv += 1;
            $shared_nv += 0.5;
            m12_bump_shared(2);
            $i++;
        }
    }
    cmp_ok(compiled_count(), '>', $c0, 'shared-lexical spill/reload loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $d0, 'type-preserving shared mutation had zero mid-deopts');
    is($shared_iv, 15, 'outer IV lexical spilled before and reloaded after JIR_CALL_PERL');
    is($shared_nv, 5.5, 'outer NV lexical spilled before and reloaded after JIR_CALL_PERL');

    # Now mutate outer IV lexical into a PV string mid-loop: must deopt cleanly
    # AFTER the call with NO double execution and NO stale IV writeback!
    my $poison_calls = 0;
    my $poison_target = 0;
    sub m12_poison_iv {
        my ($step) = @_;
        $poison_calls++;
        if ($step == 3) {
            $poison_target = 'not_an_int';
        }
        else {
            $poison_target += 10;
        }
        return sprintf('%s', $poison_target);
    }

    my $c1 = compiled_count();
    my $d1 = Perl::JIT::stats()->{mid_deopts};
    for my $iter (1 .. 60) {
        $poison_target = 0;
        my $trigger = ($iter == 60) ? 3 : 99;
        for my $i (1 .. 5) {
            if ($i == $trigger) {
                m12_poison_iv(3);
                last;
            }
            else {
                $poison_target += 1;
                m12_poison_iv(0);
            }
        }
    }
    cmp_ok(compiled_count(), '>', $c1, 'IV->PV poison reload loop compiled');
    cmp_ok(Perl::JIT::stats()->{mid_deopts}, '>', $d1,
           'JIR_RELOAD_IV triggered mid-deopt when callee turned IV into PV');
    # 59 iterations * 5 calls + iter 60 (i=1,2 normal + i=3 poison) = 298 exact calls!
    is($poison_calls, 59 * 5 + 3,
       'post-call JIR_RELOAD_IV mid-deopt did NOT double-execute the Perl call');
    is($poison_target, 'not_an_int',
       'post-call JIR_RELOAD_IV mid-deopt preserved mutated PV with no stale IV writeback');
}

# ---------------------------------------------------------------------------
# 4. Pass-by-reference $_[i] aliasing through JIR_CALL_PERL
# ---------------------------------------------------------------------------
{
    sub m12_inc_arg {
        $_[0] += $_[1];
        my $x = sprintf('%d', $_[0]);
        return $x;
    }

    my $c0 = compiled_count();
    my $val = 0;
    for my $iter (1 .. 60) {
        $val = 10;
        for my $i (1 .. 5) {
            m12_inc_arg($val, $i);
            $val += 1;
        }
    }
    cmp_ok(compiled_count(), '>', $c0, 'pass-by-ref $_[0] aliasing loop compiled');
    # 10 + (1+1) + (2+1) + (3+1) + (4+1) + (5+1) = 10 + 20 = 30
    is($val, 30, 'JIR_CALL_PERL passed pad lexical by reference and reloaded mutation');
}

# ---------------------------------------------------------------------------
# 5. Pattern B iter_av mutation safety (push/pop on iterated array mid-call)
# ---------------------------------------------------------------------------
{
    my @live_arr;
    my $mut_calls = 0;
    sub m12_mutate_iter_arr {
        my ($x, $do_mut) = @_;
        $mut_calls++;
        if ($do_mut && $x == 2) {
            push @live_arr, 100, 200;
        }
        return sprintf('%d', $x);
    }

    my $d0 = Perl::JIT::stats()->{mid_deopts};
    my $total = 0;
    for my $iter (1 .. 60) {
        @live_arr = (1, 2, 3);
        my $do_mut = ($iter == 60) ? 1 : 0;
        $total = 0;
        for my $el (@live_arr) {
            m12_mutate_iter_arr($el, $do_mut);
            $total += $el;
        }
    }
    cmp_ok(Perl::JIT::stats()->{mid_deopts}, '>', $d0,
           'Pattern B post-call iter_av stability check mid-deopted on array growth');
    is($total, 1 + 2 + 3 + 100 + 200,
       'Pattern B continued cleanly in Perl and visited newly pushed elements');
    is($mut_calls, 59 * 3 + 5,
       'Pattern B iter_av mid-deopt did NOT double-execute the mutating Perl call');
}

# ---------------------------------------------------------------------------
# 6. Exception (die) unwinding across Pattern A, B, C, and regex PL_curpm
# ---------------------------------------------------------------------------
{
    sub m12_maybe_die {
        my ($x, $boom) = @_;
        die "m12_boom:$x\n" if $boom;
        return sprintf('%d', $x);
    }

    # 6a. Pattern A throw + outer var spill verification
    my $ca = compiled_count();
    my $pa_sum = 0;
    my $pa_err = '';
    for my $iter (1 .. 60) {
        $pa_sum = 0;
        my $boom = ($iter == 60) ? 1 : 0;
        eval {
            for my $i (1 .. 5) {
                $pa_sum += $i;
                if ($boom && $i == 3) {
                    m12_maybe_die($i, 1);
                }
                else {
                    m12_maybe_die($i, 0);
                }
            }
        };
        $pa_err = $@ if $@;
    }
    cmp_ok(compiled_count(), '>', $ca, 'Pattern A throw loop compiled');
    is($pa_err, "m12_boom:3\n", 'Pattern A die inside JIR_CALL_PERL unwound cleanly');
    is($pa_sum, 1 + 2 + 3, 'Pattern A spilled written pad vars before die');

    # 6b. Pattern B throw (exercises iter_av refcnt release on throw)
    my $cb = compiled_count();
    my $pb_sum = 0;
    my $pb_err = '';
    for my $iter (1 .. 60) {
        my @arr = (10, 20, 30, 40);
        $pb_sum = 0;
        my $boom = ($iter == 60) ? 1 : 0;
        eval {
            for my $v (@arr) {
                $pb_sum += $v;
                if ($boom && $v == 20) {
                    m12_maybe_die($v, 1);
                }
                else {
                    m12_maybe_die($v, 0);
                }
            }
        };
        $pb_err = $@ if $@;
    }
    cmp_ok(compiled_count(), '>', $cb, 'Pattern B throw loop compiled');
    is($pb_err, "m12_boom:20\n", 'Pattern B die inside JIR_CALL_PERL unwound cleanly');
    is($pb_sum, 30, 'Pattern B spilled written pad vars before die');

    # 6c. Pattern C throw + regex PL_curpm restoration in enclosing eval
    my $cc = compiled_count();
    my $outer_str = 'outer_capture';
    $outer_str =~ /(outer)_(capture)/;
    my $pc_sum = 0;
    my $pc_err = '';
    my $sample = '7';
    for my $iter (1 .. 60) {
        $pc_sum = 0;
        my $boom = ($iter == 60) ? 1 : 0;
        eval {
            my $k = 0;
            while ($k < 5) {
                if ($sample =~ /[0-9]/) {
                    $pc_sum += $k;
                }
                if ($boom && $k == 4) {
                    m12_maybe_die($k, 1);
                }
                else {
                    m12_maybe_die($k, 0);
                }
                $k++;
            }
        };
        $pc_err = $@ if $@;
    }
    cmp_ok(compiled_count(), '>', $cc, 'Pattern C regex+throw loop compiled');
    is($pc_err, "m12_boom:4\n", 'Pattern C die inside JIR_CALL_PERL unwound cleanly');
    is($pc_sum, 0 + 1 + 2 + 3 + 4, 'Pattern C spilled written pad vars before die');
    is($1, 'outer', 'outer $1 intact after die unwind from regex+JIR_CALL_PERL loop');
    is($2, 'capture', 'outer $2 intact after die unwind from regex+JIR_CALL_PERL loop');
}

# ---------------------------------------------------------------------------
# 7. push @$a, expr (OP_RV2AV) + list-context push @a/@$a, perl_call(...)
#    (0, 1, N items, tied array PUSH, readonly array croak)
# ---------------------------------------------------------------------------
{
    sub m12_multi_ret {
        my ($k) = @_;
        my $unused = sprintf('%d', $k);
        return () if $k % 3 == 0;
        return ($k) if $k % 3 == 1;
        return ($k, $k * 10, $k * 100);
    }

    my $c0 = compiled_count();
    my $aref;
    for my $iter (1 .. 60) {
        $aref = [];
        for my $i (1 .. 6) {
            push @$aref, m12_multi_ret($i);
        }
    }
    cmp_ok(compiled_count(), '>', $c0, 'push @$aref, list_call() loop compiled');
    is_deeply($aref, [1, 2, 20, 200, 4, 5, 50, 500],
              'push @$aref handles 0, 1, and 3 returned items in list context');

    # Plain expression push @$aref, $i * 2
    my $aref2;
    for my $iter (1 .. 60) {
        $aref2 = [];
        for my $i (1 .. 4) {
            push @$aref2, $i * 2;
        }
    }
    is_deeply($aref2, [2, 4, 6, 8], 'push @$aref, expr works via OP_RV2AV');

    # Tied array PUSH through list-context JIR_CALL_PERL
    {
        package M12::TieArr {
            sub TIEARRAY { bless { log => [], push_calls => 0 }, $_[0] }
            sub PUSH {
                my $self = shift;
                $self->{push_calls}++;
                push @{$self->{log}}, @_;
            }
            sub FETCHSIZE { scalar @{$_[0]->{log}} }
        }
        my @tied;
        my $obj = tie @tied, 'M12::TieArr';
        my $tref = \@tied;
        for my $iter (1 .. 60) {
            @{$obj->{log}} = ();
            $obj->{push_calls} = 0;
            for my $i (1 .. 3) {
                push @$tref, m12_multi_ret($i);
            }
        }
        is_deeply($obj->{log}, [1, 2, 20, 200],
                  'tied push @$tref, list_call() invokes PUSH with exact items');
        is($obj->{push_calls}, 3, 'tied PUSH called once per loop iteration (including 0-item return)');
    }

    # Readonly arrayref croak inside list-context push @$ro, call()
    {
        my $ro = [];
        Internals::SvREADONLY(@$ro, 1);
        my $err = '';
        for my $iter (1 .. 60) {
            my $target = ($iter == 60) ? $ro : [];
            eval {
                for my $i (1 .. 2) {
                    push @$target, m12_multi_ret($i);
                }
            };
            $err = $@ if $@;
        }
        like($err, qr/read-only/i, 'readonly push @$ro, list_call() throws cleanly');
    }
}

# ---------------------------------------------------------------------------
# 8. Ternary value-stack PHI merge & IV/NV stores into JT_SV pad variables
# ---------------------------------------------------------------------------
{
    sub m12_left  { return sprintf('L%d', $_[0]); }
    sub m12_right { return sprintf('R%d', $_[0]); }

    my $c0 = compiled_count();
    my $joined = '';
    my $flag_sv;
    my $num_sv;
    for my $iter (1 .. 60) {
        $joined  = '';
        $flag_sv = undef;
        $num_sv  = undef;
        for my $i (1 .. 6) {
            my $pick = ($i > 3) ? m12_left($i) : m12_right($i);
            $joined .= $pick . ',';
            if ($i == 4) {
                $flag_sv = 1;
                $num_sv  = 2.5;
            }
        }
    }
    cmp_ok(compiled_count(), '>', $c0,
           'ternary JIR_CALL_PERL merge + IV/NV store into JT_SV compiled');
    is($joined, 'R1,R2,R3,L4,L5,L6,', 'ternary value-stack PHI merge exact');
    is($flag_sv, 1, 'IV store into undef-initialized JT_SV pad var exact');
    is($num_sv, 2.5, 'NV store into undef-initialized JT_SV pad var exact');
}

# ---------------------------------------------------------------------------
# 9. Mutually recursive descent parser with JIT loops calling each other
# ---------------------------------------------------------------------------
{
    my ($src, $pos, $len);

    sub m12_parse_val;
    sub m12_parse_list {
        my $arr = [];
        $pos++; # skip '['
        while ($pos < $len) {
            my $c = substr($src, $pos, 1);
            if ($c eq ']') {
                $pos++;
                return $arr;
            }
            if ($c eq ',') {
                $pos++;
                next;
            }
            push @$arr, m12_parse_val();
        }
        die "unterminated list";
    }
    sub m12_parse_val {
        my $c = substr($src, $pos, 1);
        if ($c eq '[') {
            return m12_parse_list();
        }
        my $start = $pos;
        while ($pos < $len && substr($src, $pos, 1) =~ /[0-9]/) {
            $pos++;
        }
        return 0 + substr($src, $start, $pos - $start);
    }

    my $c0 = compiled_count();
    my $parsed;
    for my $iter (1 .. 60) {
        $src = '[1,[2,3,[4,5]],6,[7,[8,9]]]';
        $pos = 0;
        $len = length($src);
        $parsed = m12_parse_val();
    }
    cmp_ok(compiled_count(), '>', $c0, 'mutually recursive parser loops compiled');
    is_deeply($parsed, [1, [2, 3, [4, 5]], 6, [7, [8, 9]]],
              'mutually recursive JIT loops parsed nested structure accurately');
}

# ---------------------------------------------------------------------------
# 10. Mortal cleanup & DESTROY accounting across 2,000 JIR_CALL_PERL calls
# ---------------------------------------------------------------------------
{
    my $destroyed = 0;
    package M12::Tracked {
        sub new     { bless { id => $_[1] }, $_[0] }
        sub DESTROY { $destroyed++ }
    }
    sub m12_make_tracked {
        my ($n) = @_;
        my $o = M12::Tracked->new($n);
        return $o;
    }

    my $c0 = compiled_count();
    my $last_id = 0;
    for my $iter (1 .. 60) {
        for my $i (1 .. 50) {
            my $tmp = m12_make_tracked($i);
            $last_id = $tmp->{id};
        }
    }
    cmp_ok(compiled_count(), '>', $c0, 'mortal-returning JIR_CALL_PERL loop compiled');
    is($last_id, 50, 'object returned via JIR_CALL_PERL readable');
    is($destroyed, 3000, 'all 3000 temporary objects from JIR_CALL_PERL destroyed cleanly');
}

# ---------------------------------------------------------------------------
# 11. End-to-end JSON::PP all 6 loops (string, white, number x2, object, array)
# ---------------------------------------------------------------------------
{
    my $payload = '{"items":[' . join(',', map {
        qq({"id":$_,"name":"item_$_","vals":[1,2.5,true,false,null,"x"],"nested":{"k":$_}})
    } 1 .. 60) . ']}';

    my $st0 = Perl::JIT::stats();
    my @decs;
    for (1 .. 5) {
        push @decs, JSON::PP::decode_json($payload);
    }
    my $dec = $decs[-1];
    my $st1 = Perl::JIT::stats();
    is(scalar(@{$dec->{items}}), 60, 'JSON::PP decoded 60 nested object+array items');
    is_deeply($dec->{items}[59]{vals}, [1, 2.5, JSON::PP::true, JSON::PP::false, undef, 'x'],
              'JSON::PP array() with mixed scalar/bool/null/string exact');
    is($dec->{items}[59]{nested}{k}, 60, 'JSON::PP nested object() exact');
    is($st1->{entry_bailouts}, $st0->{entry_bailouts},
       'JSON::PP all 6 loops had zero entry bailouts');
    is($st1->{mid_deopts}, $st0->{mid_deopts},
       'JSON::PP all 6 loops had zero mid-deopts');
    is($st1->{regions_disabled}, $st0->{regions_disabled},
       'JSON::PP all 6 loops stayed enabled');
}

done_testing();
