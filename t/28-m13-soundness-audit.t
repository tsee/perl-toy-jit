use v5.44;
use strict;
use warnings;
use Test::More;
use Perl::JIT;
use Scalar::Util qw(blessed);

# =====================================================================
# 1. Active CV / JitRegion survival on `undef &self` (Finding #1)
# =====================================================================
{
    my $undef_armed = 0;
    my $counter = 0;

    sub m13_kill_helper {
        if ($undef_armed) {
            $undef_armed = 0;
            no warnings 'redefine';
            *m13_self_undef_target = sub { return "replaced"; };
        }
        $counter++;
        return;
    }

    sub m13_self_undef_target {
        my $loc = "alive";
        m13_kill_helper();
        return $loc;
    }

    sub m13_drive_undef ($n) {
        my $last = "";
        for my $i (1 .. $n) {
            $last = m13_self_undef_target();
        }
        return $last;
    }

    my $r1 = m13_drive_undef(80);
    is($r1, "alive", "stateful sub warm before replacing active sub");

    # Replace *m13_self_undef_target mid-execution: drops glob ref to active CV
    $undef_armed = 1;
    my $r2 = m13_drive_undef(1);
    is($r2, "alive", "replacing active sub mid-execution finishes cleanly without UAF");
    is(m13_drive_undef(1), "replaced", "subsequent call sees replaced sub");
    is($counter, 81, "helper ran exact count");
}

# =====================================================================
# 2. CvCLONED closures sharing first_op do not alias or UAF (Finding #2)
# =====================================================================
{
    sub make_m13_closure ($seed) {
        my $state = $seed;
        return sub {
            $state++;
            return $state;
        };
    }

    my $f1 = make_m13_closure(10);
    my $f2 = make_m13_closure(1000);
    no warnings 'redefine';
    *m13_cl1 = $f1;
    *m13_cl2 = $f2;
    undef $f1;
    undef $f2;

    sub drive_cl1 ($n) {
        my $v = 0;
        for my $i (1 .. $n) { $v = m13_cl1(); }
        return $v;
    }
    sub drive_cl2 ($n) {
        my $v = 0;
        for my $i (1 .. $n) { $v = m13_cl2(); }
        return $v;
    }

    is(drive_cl1(80), 90,   "CvCLONED closure 1 updates own captured pad");
    is(drive_cl2(80), 1080, "CvCLONED closure 2 does not alias closure 1");

    # Free closure 1 completely; closure 2 must still work without UAF
    undef &m13_cl1;
    is(drive_cl2(20), 1100, "CvCLONED closure 2 healthy after closure 1 freed");
}

# =====================================================================
# 3. Mid-expression cold deopt preserves PL_markstack_ptr (Finding #3)
# =====================================================================
{
    my $val = 10;
    my $str = "abcdef";
    my $idx = 1;

    sub m13_ret_add {
        return $val + 1;
    }
    sub m13_ret_substr {
        return substr($str, $idx, 1);
    }
    sub m13_ret_preinc {
        return ++$val;
    }

    sub drive_marks ($n) {
        my ($a, $b, $c);
        for my $i (1 .. $n) {
            $a = m13_ret_add();
            $b = m13_ret_substr();
            $c = m13_ret_preinc();
        }
        return ($a, $b, $c);
    }

    # Warm up
    drive_marks(70);

    # Trigger mid-expression deopts while OP_RETURN's mark is live:
    # float add, UTF-8/OOB substr, string preinc
    $val = 1.5;
    $str = "abc\x{2603}def";
    $idx = 3;
    my ($ra, $rb, $rc) = drive_marks(1);
    is($ra, 2.5, "deopt inside `return \$val + 1` restores markstack");
    is($rb, "\x{2603}", "deopt inside `return substr(...)` restores markstack");
    is($rc, 2.5, "deopt inside `return ++\$val` restores markstack");
}

# =====================================================================
# 4. Mixed JT_BOOL/JT_SV PHI, JT_I64 `||`, and cold short-circuit (Finding #4)
# =====================================================================
{
    my ($x, $y, $n) = ("", "a", 4);

    sub m13_mixed_or {
        my $r = $x || ($y eq "a");
        return $r;
    }
    sub m13_int_or {
        my $r = ($n + 1) || $y;
        return $r;
    }
    sub m13_cold_sc {
        return ($x || $y) . "!";
    }

    sub drive_sc ($cnt) {
        my ($r1, $r2, $r3);
        for my $i (1 .. $cnt) {
            $r1 = m13_mixed_or();
            $r2 = m13_int_or();
            $r3 = m13_cold_sc();
        }
        return ($r1, $r2, $r3);
    }

    my ($r1, $r2, $r3) = drive_sc(80);
    ok($r1, "mixed SV || BOOL truthy when y eq 'a'");
    is($r2, 5, "JT_I64 || preserves integer value (5, not 1)");
    is($r3, "a!", "cold OP_CONCAT after short-circuit OR preserves operand");

    $x = "hello";
    ($r1, $r2, $r3) = drive_sc(5);
    is($r1, "hello", "mixed SV || BOOL returns SV when x truthy");
    is($r3, "hello!", "cold OP_CONCAT after short-circuit OR preserves truthy LHS");
}

# =====================================================================
# 5. Overloaded bool & throwing DESTROY in stateful sub locals (Finding #5)
# =====================================================================
package M13::FalseObj {
    use overload 'bool' => sub { die "bool boom\n" if $_[0]->{boom}; 0 }, fallback => 1;
    sub new ($cls, $boom = 0) { bless { boom => $boom }, $cls }
}
package M13::BoomDestroy {
    our $DESTROYED = 0;
    sub new ($cls, $arm) { bless { arm => $arm }, $cls }
    sub DESTROY ($self) { $DESTROYED++; die "destroy boom\n" if $self->{arm}; }
}

{
    my $obj = M13::FalseObj->new(0);
    sub m13_check_truth {
        return "T" if $obj;
        return "F";
    }
    sub drive_truth ($n) {
        my $r = "";
        for my $i (1 .. $n) { $r = m13_check_truth(); }
        return $r;
    }
    is(drive_truth(80), "F", "overloaded false object respects bool overload in stateful sub");
    $obj = M13::FalseObj->new(1);
    my $bok = eval { drive_truth(1); 1 };
    ok(!$bok, "throwing bool overload in stateful sub caught cleanly");
    like($@, qr/bool boom/, "throwing bool overload message preserved");

    my $arm = 0;
    sub m13_make_boom { return M13::BoomDestroy->new($arm); }
    sub m13_local_boom {
        my $loc = m13_make_boom();
        return "ok";
    }
    sub drive_boom ($n) {
        my $r = "";
        for my $i (1 .. $n) { $r = m13_local_boom(); }
        return $r;
    }
    $M13::BoomDestroy::DESTROYED = 0;
    is(drive_boom(80), "ok", "local DESTROY sub warm");
    is($M13::BoomDestroy::DESTROYED, 80, "local objects destroyed on each stateful sub exit");
    $arm = 1;
    my $cleanup_warn = "";
    {
        local $SIG{__WARN__} = sub { $cleanup_warn .= $_[0]; };
        is(drive_boom(1), "ok", "DESTROY die becomes in-cleanup warning and returns ok");
    }
    like($cleanup_warn, qr/\(in cleanup\) destroy boom/, "DESTROY cleanup warning preserved");
    $arm = 0;
    is(drive_boom(5), "ok", "stateful sub healthy after DESTROY cleanup warning");
}

# =====================================================================
# 6. Per-site sub_gen on aliased redefinition (Finding #6)
# =====================================================================
{
    my $k = 0;
    sub m13_redef_target { $k++; return "OLD"; }
    *m13_redef_alias = \&m13_redef_target;

    sub drive_alias ($n) {
        my $r = "";
        for my $i (1 .. $n) { $r = m13_redef_alias(); }
        return $r;
    }
    sub drive_target ($n) {
        my $r = "";
        for my $i (1 .. $n) { $r = m13_redef_target(); }
        return $r;
    }

    is(drive_alias(80),  "OLD", "alias warm");
    is(drive_target(80), "OLD", "target warm");

    {
        no warnings 'redefine';
        *m13_redef_target = sub { return "NEW"; };
    }

    # Calling alias() first must NOT refresh target()'s call site generation!
    is(drive_alias(5),  "OLD", "alias still invokes original CV");
    is(drive_target(5), "NEW", "redefined target observes NEW even after alias() ran");
}

# =====================================================================
# 7. Deopt @_ isolation in 0-arg stateful sub (Finding #7)
# =====================================================================
{
    my $trigger_cold = 0;
    my $seen_argc = -1;

    sub m13_cold_args {
        if ($trigger_cold) {
            $seen_argc = scalar(@_);
            $_[0] = "MUTATED" if @_;
            return "cold:$seen_argc";
        }
        return "hot";
    }

    sub drive_with_args {
        my $r = "";
        for my $i (1 .. 80) {
            $r = m13_cold_args();
        }
        return $r;
    }

    my @caller_args = ("A", "B", "C");
    is(drive_with_args(@caller_args), "hot", "hot path before cold deopt");
    $trigger_cold = 1;
    is(drive_with_args(@caller_args), "cold:0", "cold deopt in 0-arg stateful sub sees empty \@_");
    is_deeply(\@caller_args, ["A", "B", "C"], "caller \@_ was not mutated");
}

# =====================================================================
# 8. Tied & readonly AV with empty return (Finding #8)
# =====================================================================
package M13::TiedPush {
    sub TIEARRAY ($cls) { bless { calls => [], items => [] }, $cls }
    sub FETCHSIZE ($self) { scalar(@{$self->{items}}) }
    sub PUSH ($self, @vals) {
        push @{$self->{calls}}, scalar(@vals);
        push @{$self->{items}}, @vals;
        return scalar(@{$self->{items}});
    }
}

{
    my $emit_empty = 1;
    sub m13_maybe_empty {
        return if $emit_empty;
        return "X";
    }

    tie my @tied_arr, 'M13::TiedPush';
    sub drive_tied_push ($n) {
        for my $i (1 .. $n) {
            push @tied_arr, m13_maybe_empty();
        }
    }
    drive_tied_push(80);
    my $tobj = tied(@tied_arr);
    is(scalar(@{$tobj->{calls}}), 80, "tied AV receives PUSH even on empty return");
    is($tobj->{calls}[79], 0, "tied AV PUSH received 0 args on hot empty return");

    my @ro_arr = (1, 2);
    Internals::SvREADONLY(@ro_arr, 1);
    my $ro_ok = eval {
        for my $i (1 .. 80) {
            push @ro_arr, m13_maybe_empty();
        }
        1;
    };
    ok($ro_ok, "push to readonly AV with 0 items does not croak");
    is(scalar(@ro_arr), 2, "readonly AV unchanged");
}

# =====================================================================
# 9. 2-arg substr and substr scratch non-aliasing (Finding #9)
# =====================================================================
{
    my $src = "abcdef";
    my $off = 2;

    sub m13_substr2 {
        return substr($src, $off);
    }
    sub m13_substr3 {
        return substr($src, $off++, 1);
    }

    sub drive_substr2 ($n) {
        my $r = "";
        for my $i (1 .. $n) { $r = m13_substr2(); }
        return $r;
    }
    sub drive_substr3_pair ($n) {
        my $eq_cnt = 0;
        for my $i (1 .. $n) {
            $off = 0;
            my $a = m13_substr3();
            my $b = m13_substr3();
            $eq_cnt++ if $a eq $b;
        }
        return $eq_cnt;
    }

    is(drive_substr2(80), "cdef", "2-arg substr not miscompiled as 3-arg");
    is(drive_substr3_pair(80), 0, "consecutive substr returns do not alias static scratch SV");
}

# =====================================================================
# 10. %args ctor list-valued args & skipped tied arg magic (Finding #10)
# =====================================================================
package M13::Ctor {
    sub new ($cls, %args) {
        return bless { a => $args{a}, b => $args{b} }, $cls;
    }
}
package M13::TiedScalar {
    our $FETCHES = 0;
    sub TIESCALAR ($cls, $v) { bless \$v, $cls }
    sub FETCH ($self) { $FETCHES++; return $$self; }
}

{
    sub drive_ctor_list ($n) {
        my $o;
        for my $i (1 .. $n) {
            $o = M13::Ctor->new(a => (), b => (1, 2));
        }
        return $o;
    }
    my $co = drive_ctor_list(80);
    is($co->{a}, "b", "list-valued %args ctor matches Perl key shifting (a => 'b')");
    ok(!defined($co->{b}), "list-valued %args ctor matches Perl (b => undef)");

    tie my $ts, 'M13::TiedScalar', 42;
    my @box = (0);
    $M13::TiedScalar::FETCHES = 0;
    sub drive_ctor_tied ($n) {
        my $o;
        for my $i (1 .. $n) {
            $o = M13::Ctor->new(extra => $ts, a => $ts, a => 99, b => 7);
        }
        return $o;
    }
    my $co2 = drive_ctor_tied(80);
    is($co2->{a}, 99, "duplicate key last-wins with tied overwritten arg");
    ok($M13::TiedScalar::FETCHES >= 160, "skipped and overwritten tied args still invoke FETCH");
}

# =====================================================================
# 11. Stateful sub semantics: multi-ret, swap, local $g, $1, \$local (Finding #11)
# =====================================================================
{
    my ($sa, $sb) = (1, 2);
    our $m13_glob = 10;

    sub m13_multi_ret {
        return ($sa, $sb);
    }
    sub m13_swap {
        ($sa, $sb) = ($sb, $sa);
        return;
    }
    sub m13_local_g {
        local $m13_glob = 99;
        return $m13_glob;
    }
    my $ch = "5";
    sub m13_match_digit {
        return "D" if $ch =~ /[0-9]/;
        return "N";
    }
    my $seq = 0;
    sub m13_escape_local {
        my $loc = ++$seq;
        return \$loc;
    }

    my @mr;
    for my $i (1 .. 80) {
        @mr = ();
        push @mr, m13_multi_ret();
    }
    is_deeply(\@mr, [1, 2], "multi-value return not truncated to single SV");

    sub drive_swap ($n) {
        for my $i (1 .. $n) { m13_swap(); }
    }
    drive_swap(81);
    is_deeply([$sa, $sb], [2, 1], "padrange+aassign swap does not overwrite in place");

    sub drive_local_g ($n) {
        my $r = 0;
        for my $i (1 .. $n) { $r = m13_local_g(); }
        return $r;
    }
    is(drive_local_g(80), 99, "local \$g returns localized value");
    is($m13_glob, 10, "local \$g restored outer global");

    "xyz" =~ /(y)/;
    sub drive_match ($n) {
        my $r = "";
        for my $i (1 .. $n) { $r = m13_match_digit(); }
        return $r;
    }
    is(drive_match(80), "D", "stateful sub OP_MATCH works");
    is($1, "y", "caller \$1 preserved across stateful sub OP_MATCH");

    my @refs;
    sub drive_escape ($n) {
        for my $i (1 .. $n) {
            push @refs, m13_escape_local();
        }
    }
    drive_escape(80);
    is(${$refs[0]}, 1, "escaped local ref 0 retains original value");
    is(${$refs[79]}, 80, "escaped local ref 79 has distinct value");
}

# =====================================================================
# 12. JIR_BLESS GVN invalidation, readonly bless, detached stash, anonhash keys (Finding #12)
# =====================================================================
package M13A::A { sub tag ($self) { "A" } }
package M13A::B { sub tag ($self) { "B" } }
package M13A::StrObj {
    use overload '""' => sub { "OVERKEY" }, fallback => 1;
    sub new ($cls) { bless {}, $cls }
}

{
    sub drive_rebless ($n) {
        my $last = "";
        for my $i (1 .. $n) {
            my $o = bless {}, "M13A::A";
            my $t1 = $o->tag();
            bless $o, "M13A::B";
            my $t2 = $o->tag();
            $last = "$t1-$t2";
        }
        return $last;
    }
    is(drive_rebless(80), "A-B", "GVN does not eliminate stash guard across JIR_BLESS");

    my $ro_ok = eval {
        for my $i (1 .. 80) {
            bless \1, "M13A::B";
        }
        1;
    };
    ok(!$ro_ok, "bless on readonly referent croaks cleanly");
    like($@, qr/Modification of a read-only value/, "readonly bless error message matches Perl");

    # Dynamic anonhash undef key warning + overloaded object key
    my $undef_warns = 0;
    {
        local $SIG{__WARN__} = sub { $undef_warns++ if $_[0] =~ /uninitialized/; };
        my $k = undef;
        my $h;
        for my $i (1 .. 80) {
            $h = { $k => $i };
        }
        ok($undef_warns >= 80, "undef dynamic anonhash key still emits uninitialized warnings");
        is($h->{""}, 80, "undef dynamic anonhash key maps to empty string");
    }

    my $ko = M13A::StrObj->new;
    my $ho;
    for my $i (1 .. 80) {
        $ho = { $ko => $i };
    }
    is($ho->{OVERKEY}, 80, "overloaded object dynamic anonhash key invokes stringification");
}

done_testing;
