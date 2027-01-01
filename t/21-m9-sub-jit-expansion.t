use v5.44;
use strict;
use warnings;
use Test::More;
use Hash::Util qw(lock_keys);

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 2; }
use Perl::JIT;

# 1. Moo / Mojo / classic accessor styles: shift, $_[0], variadic padrange, fluent setters
{
    package AccessorDemo {
        sub new ($class, %args) {
            return bless \%args, $class;
        }
        sub get_shift {
            my $self = shift;
            return $self->{x};
        }
        sub get_a0 {
            $_[0]->{y};
        }
        sub get_self_a0 {
            $_[0];
        }
        sub gs_a0 {
            if (@_ > 1) {
                $_[0]->{x} = $_[1];
            }
            $_[0]->{x};
        }
        sub gs_padrange {
            my ($self, $v) = @_;
            if (@_ > 1) {
                $self->{y} = $v;
                return $self;
            }
            return $self->{y};
        }
        sub gs_shift_fluent {
            my $self = shift;
            return $self->{z} unless @_;
            $self->{z} = shift;
            return $self;
        }
        sub set_tail_val {
            my ($self, $v) = @_;
            $self->{w} = $v;
        }
        sub arr_getset {
            my ($self, $v) = @_;
            if (@_ > 1) {
                $self->[1] = $v;
                return $self;
            }
            return $self->[1];
        }
        sub norm_prefix {
            my $self = shift;
            return lc(substr($self->{name}, 0, 5));
        }
        sub has_dot {
            my $self = shift;
            return index($self->{name}, '.') >= 0 ? 1 : 0;
        }
        sub upper_a0 {
            my $self = shift;
            return uc($self->{tag});
        }
        sub maybe_undef {
            my $self = shift;
            return $self->{x} if $self->{x} > 0;
            return undef;
        }
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $b0 = Perl::JIT::stats()->{entry_bailouts};

    my $obj = AccessorDemo->new(x => 10, y => 20, z => 'init', w => 0, name => 'Hello.World', tag => 'abc');
    my $arr = bless [100, 200, 300], 'AccessorDemo';

    my ($last_gs, $last_a0, $last_sa0, $last_sx, $last_rs, $last_gz, $last_sw, $last_ga, $last_np, $last_hd, $last_ua);
    for my $i (1 .. 10) {
        $last_gs  = $obj->get_shift;
        $last_a0  = $obj->get_a0;
        $last_sa0 = $obj->get_self_a0;

        my $gx = $obj->gs_a0;
        $last_sx = $obj->gs_a0($gx + 1);

        my $gy = $obj->gs_padrange;
        $last_rs = $obj->gs_padrange($gy + 2);

        $obj->gs_shift_fluent("v$i"); # void context!
        $last_gz = $obj->gs_shift_fluent;

        $last_sw = $obj->set_tail_val($i * 5);

        my $ga = $arr->arr_getset;
        $arr->arr_getset($ga + 3);
        $last_ga = $arr->arr_getset;

        $last_np = $obj->norm_prefix;
        $last_hd = $obj->has_dot;
        $last_ua = $obj->upper_a0;
        my $mu   = $obj->maybe_undef;
    }

    my $st = Perl::JIT::stats();
    is($last_gs, 19, 'get_shift compiled and exact');
    is($last_a0, 38, 'get_a0 compiled and exact');
    is($last_sa0, $obj, 'get_self_a0 compiled and exact');
    is($last_sx, 20, 'gs_a0 set/get exact');
    is($last_rs, $obj, 'gs_padrange fluent return exact');
    is($last_gz, 'v10', 'gs_shift_fluent void-set + get exact');
    is($last_sw, 50, 'set_tail_val returns assigned value');
    is($last_ga, 230, 'arr_getset arrayref setter/getter');
    is($last_np, 'hello', 'norm_prefix lc(substr($self->{name},0,5))');
    is($last_hd, 1, 'has_dot index() on hash field');
    is($last_ua, 'ABC', 'upper_a0 uc() on hash field');
    is($obj->maybe_undef, 20, 'maybe_undef positive branch');
    $obj->gs_a0(0);
    is($obj->maybe_undef, undef, 'maybe_undef returns undef cleanly');

    cmp_ok($st->{regions_compiled}, '>=', $c0 + 12,
           'All 12 Moo/Mojo accessor and string-helper subs compiled');
    is($st->{entry_bailouts}, $b0,
       'Variadic getter/setter transitions had zero entry bailouts');

    # Edge cases: restricted hash must bail cleanly to Perl on disallowed key
    my $lobj = bless { x => 1 }, 'AccessorDemo';
    lock_keys(%$lobj);
    is($lobj->gs_a0, 1, 'Restricted hash getter works');
    is($lobj->gs_a0(9), 9, 'Restricted hash allowed key setter works');
    my $ok = eval { $lobj->gs_padrange(42); 1 };
    my $err = $@;
    ok(!$ok && $err =~ /Attempt to access disallowed key/,
       'Restricted hash disallowed key write bails to Perl and croaks');

    # Verify calls inside another sub's argument list (CxLVAL / OPpENTERSUB_INARGS) work without bailout
    my $b_in = Perl::JIT::stats()->{entry_bailouts};
    my sub pass_through ($v) { return $v }
    is(pass_through($obj->get_a0), 40, 'Accessor called inside sub argument list returns exact value');
    is(Perl::JIT::stats()->{entry_bailouts}, $b_in,
       'Accessor called inside sub argument list had zero entry bailouts');

    # Non-ASCII deopt on lc/uc/substr sub
    my $uobj = AccessorDemo->new(name => "caf\x{00e9}.bar", tag => "caf\x{00e9}");
    is($uobj->norm_prefix, "caf\x{00e9}.", 'Unicode norm_prefix bails cleanly and matches Perl');
    is($uobj->upper_a0, "CAF\x{00c9}", 'Unicode upper_a0 bails cleanly and matches Perl');
}

# 2. Native early OP_RETURN inside Pattern A, B, C, and L loops (JIR_RET_SUB)
{
    my sub find_iv_pat_a ($limit, $target) {
        for my $i (1 .. $limit) {
            if ($i * $i == $target) {
                return $i;
            }
        }
        return -1;
    }

    my sub find_obj_pat_b ($list, $want_id) {
        for my $o (@$list) {
            if ($o->{id} == $want_id) {
                return $o->{label};
            }
        }
        return "MISSING";
    }

    my sub scan_pat_c ($str, $stop_ch) {
        my $i = 0;
        my $n = length($str);
        my $acc = "";
        if ($n > 0) {
            while ($i < $n) {
                my $ch = substr($str, $i, 1);
                $i++;
                if ($ch eq $stop_ch) {
                    return $acc;
                }
                $acc .= $ch;
            }
        }
        return $acc;
    }

    my sub find_pat_list ($a, $b, $c, $want) {
        for my $x ($a, $b, $c) {
            return $x if $x eq $want;
        }
        return "NONE";
    }

    my @objs = map { { id => $_, label => "lbl_$_" } } 1 .. 40;
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $d0 = Perl::JIT::stats()->{mid_deopts};
    my $ce0 = Perl::JIT::stats()->{cold_exits};

    for my $r (1 .. 6) {
        is(find_iv_pat_a(50, 144), 12, 'Pattern A early return IV') if $r == 6;
        is(find_iv_pat_a(10, 144), -1, 'Pattern A fallthrough return') if $r == 6;
        is(find_obj_pat_b(\@objs, 27), 'lbl_27', 'Pattern B early return SV') if $r == 6;
        is(find_obj_pat_b(\@objs, 999), 'MISSING', 'Pattern B fallthrough') if $r == 6;
        is(scan_pat_c("hello:world", ":"), "hello", 'Pattern C nested-if early return SV') if $r == 6;
        is(scan_pat_c("abcdef", ":"), "abcdef", 'Pattern C fallthrough') if $r == 6;
        is(find_pat_list("aa", "bb", "cc", "bb"), "bb", 'Pattern L early return SV') if $r == 6;
        if ($r < 6) {
            find_iv_pat_a(50, 144);
            find_obj_pat_b(\@objs, 27);
            scan_pat_c("hello:world", ":");
            find_pat_list("aa", "bb", "cc", "bb");
        }
    }

    # Void context & list context calls to loops with JIR_RET_SUB
    find_iv_pat_a(50, 144);
    my @lst = find_obj_pat_b(\@objs, 15);
    is_deeply(\@lst, ['lbl_15'], 'JIR_RET_SUB in list context pushes 1 value');

    my $st = Perl::JIT::stats();
    cmp_ok($st->{regions_compiled}, '>=', $c0 + 4, 'All 4 early-return loops compiled');
    is($st->{mid_deopts}, $d0, 'Early-return loops had zero mid-deopts');
    is($st->{cold_exits}, $ce0, 'Early-return loops had zero cold exits');

    # Soundness: loop with OP_RETURN inside eval {} must bail cleanly (not skip CXt_EVAL!)
    my sub return_inside_eval ($n) {
        my $r = eval {
            for my $i (1 .. $n) {
                return $i if $i == 3;
            }
            return 99;
        };
        return $r + 100;
    }
    my $ev_res = 0;
    for my $r (1 .. 6) {
        $ev_res = return_inside_eval(10);
    }
    is($ev_res, 103, 'OP_RETURN inside eval {} returns from eval, not outer sub');

    # Soundness: returning a loop-local JT_SV copies before clearing pad slot (no UAF/leak)
    package RetLocalTrack {
        our $ALIVE = 0;
        sub new ($class, $v) { $ALIVE++; bless { v => $v }, $class }
        sub DESTROY ($self) { $ALIVE-- }
    }
    my sub return_loop_local_str ($n) {
        for my $i (1 .. $n) {
            my $tmp = "item_$i";
            return $tmp if $i == 4;
        }
        return "";
    }
    my $rl = "";
    for my $r (1 .. 6) {
        $rl = return_loop_local_str(10);
    }
    is($rl, "item_4", 'JIR_RET_SUB returning loop-local SV preserves value after clearing pad slot');

    # Soundness: outer variable writeback before JIR_RET_SUB
    my $outer_seen = 0;
    my sub writeback_before_ret ($n) {
        for my $i (1 .. $n) {
            $outer_seen += $i;
            return $i if $i == 5;
        }
        return 0;
    }
    for my $r (1 .. 6) {
        $outer_seen = 0;
        my $rv = writeback_before_ret(10);
        is($rv, 5, 'writeback_before_ret return value') if $r == 6;
        is($outer_seen, 15, 'outer variable written back before JIR_RET_SUB') if $r == 6;
    }
}

# 3. substr/index with OP_NULL-wrapped OP_MULTIDEREF inside loops (fe_listop_argc fix)
{
    my @recs = map { { s => "PREFIX_${_}_SUFFIX" } } 1 .. 20;
    my $out = "";
    my $ix_sum = 0;
    my $c0 = Perl::JIT::stats()->{regions_compiled};
    for my $r (1 .. 5) {
        $out = "";
        $ix_sum = 0;
        for my $rec (@recs) {
            $out .= substr($rec->{s}, 0, 3);
            $ix_sum += index($rec->{s}, '_');
        }
    }
    is(length($out), 60, 'Loop substr($rec->{s}, 0, 3) produced exact length');
    is($ix_sum, 120, 'Loop index($rec->{s}, "_") produced exact sum');
    cmp_ok(Perl::JIT::stats()->{regions_compiled}, '>', $c0,
           'Loop with multideref inside substr/index compiled');
}

done_testing();
