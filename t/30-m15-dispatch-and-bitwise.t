use v5.44;
use strict;
use warnings;
use Test::More;
use builtin qw(is_bool);
no warnings 'experimental::builtin';
use Hash::Util qw(lock_keys);
use Scalar::Util qw(dualvar);
use Perl::JIT;

# =========================================================================
# Part 1: M15a-1 zero-JMPENV nested stateful-sub / loop-wrapper unwinding
# =========================================================================

{
    my ($buf, $pos, $len);

    sub m15_skip_ws {
        while ($pos < $len) {
            my $c = substr($buf, $pos, 1);
            if ($c eq ' ' || $c eq "\t") {
                $pos++;
            }
            else {
                last;
            }
        }
    }

    sub m15_parse_item {
        m15_skip_ws();
        if ($pos >= $len) {
            die "m15_eof_error\n";
        }
        my $c = substr($buf, $pos, 1);
        $pos++;
        if ($c eq '(') {
            my $acc = 0;
            while (1) {
                m15_skip_ws();
                my $p = substr($buf, $pos, 1);
                if ($p eq ')') {
                    $pos++;
                    return $acc;
                }
                $acc += m15_parse_item();
            }
        }
        if ($c eq '!') {
            die "m15_boom_at_$pos\n";
        }
        return ord($c) - ord('0');
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $last_v = 0;
    for (1 .. 70) {
        $buf = '( 1 ( 2 ( 3 4 ) ) 5 )';
        $pos = 0;
        $len = length($buf);
        $last_v = m15_parse_item();
    }
    is($last_v, 15, 'M15a-1 nested stateful sub + loop wrapper computes expected sum');
    ok(Perl::JIT::stats()->{regions_compiled} > $c0,
       'M15a-1 nested stateful sub and loop wrapper compiled');

    # Throw from depth 4 inside recursive stateful sub (exercises zero-JMPENV sentinel unwind)
    $buf = '( 1 ( 2 ( 3 ! ) ) )';
    $pos = 0;
    $len = length($buf);
    my $ok = eval { m15_parse_item(); 1 };
    my $err = $@;
    ok(!$ok, 'M15a-1 deep recursive throw caught by eval');
    like($err, qr/^m15_boom_at_\d+/, 'M15a-1 exact exception message propagated');

    # Subsequent calls after exception must see clean CvDEPTH and fresh pads
    for (1 .. 10) {
        $buf = '( ( 4 5 ) ( 6 ) )';
        $pos = 0;
        $len = length($buf);
        $last_v = m15_parse_item();
    }
    is($last_v, 15, 'M15a-1 recursive stateful sub cleanly recovers after deep throw');

    # Throw from EOF branch too
    $buf = '( 1 ( 2 ';
    $pos = 0;
    $len = length($buf);
    $ok = eval { m15_parse_item(); 1 };
    is($@, "m15_eof_error\n", 'M15a-1 EOF throw inside nested loop cleanly unwinds');
}

# =========================================================================
# Part 2: M15a-2 inline 0-arg slot dispatch, redefinition, PV/IV pad stores
# =========================================================================

{
    my $slot_val = 10;
    sub m15_redef_callee {
        my $x = $slot_val;
        my $s = "";
        if ($x == 1) {
            $s = "a";
        }
        elsif ($x == 2) {
            $s = "multi";
        }
        elsif ($x == 3) {
            $s = "\x{2603}";
        }
        return $x . ":" . $s;
    }

    sub m15_slot_caller {
        my $out = "";
        for my $i (0 .. 3) {
            $slot_val = $i;
            my $r = m15_redef_callee();
            $out .= $r . ";";
        }
        return $out;
    }

    my $res = "";
    for (1 .. 70) {
        $res = m15_slot_caller();
    }
    is($res, "0:;1:a;2:multi;3:\x{2603};",
       'M15a-2 inline 0-arg slot dispatch handles 0-byte, 1-byte, multi-byte, and UTF-8 pad stores');

    # Redefining the 0-arg callee must invalidate the inline slot dispatch
    {
        no warnings 'redefine';
        *m15_redef_callee = sub { return "redefined_" . $slot_val; };
    }
    is(m15_slot_caller(),
       'redefined_0;redefined_1;redefined_2;redefined_3;',
       'M15a-2 callee redefinition invalidates inline 0-arg slot dispatch');
}

# =========================================================================
# Part 3: M15a-3 single-byte PV tracking & preheader RO entry_var cache
# =========================================================================

{
    my $ro_delim = '"';
    my $ro_flag  = 1;
    my $ro_re    = qr/[a-z]/;

    sub m15_scan_kb ($text) {
        my $n   = length($text);
        my $i   = 0;
        my $q   = 0;
        my $lc  = 0;
        my $out = "";
        my $ch  = "";
        while ($i < $n) {
            $ch = substr($text, $i, 1);
            $i++;
            if (defined($ch) && $ch eq $ro_delim) {
                $q++;
            }
            elsif ($ro_flag && $ch =~ $ro_re) {
                $lc++;
                $out .= $ch;
            }
        }
        return ($q, $lc, $out);
    }

    my ($q, $lc, $out);
    for (1 .. 70) {
        ($q, $lc, $out) = m15_scan_kb('a"bC"d123"e');
    }
    is($q,   3,      'M15a-3 kb single-byte eq against RO outer delim');
    is($lc,  4,      'M15a-3 kb single-byte cclass match + RO truthy flag');
    is($out, 'abde', 'M15a-3 kb single-byte append matches stock');

    # UTF-8 input must bail/fallback cleanly and produce exact Perl results
    ($q, $lc, $out) = m15_scan_kb("a\"b\x{e9}\"c");
    is($q,   2,     'M15a-3 UTF-8 string quote count matches stock');
    is($lc,  3,     'M15a-3 UTF-8 string ASCII [a-z] count matches stock');
    is($out, 'abc', 'M15a-3 UTF-8 string output matches stock');

    # Mutation of RO outer lexicals via a cold Perl call inside a loop must invalidate ro_clean
    my $mut_delim = ':';
    my $mut_flag  = 0;
    sub m15_mutate_ro {
        $mut_delim = ';';
        $mut_flag  = 1;
        return 1;
    }
    sub m15_ro_invalidation ($text) {
        my $n = length($text);
        my $i = 0;
        my $hits = 0;
        my $fl   = 0;
        my $ch   = "";
        while ($i < $n) {
            $ch = substr($text, $i, 1);
            $i++;
            if ($ch eq '!') {
                m15_mutate_ro();
                next;
            }
            if ($ch eq $mut_delim) {
                $hits++;
            }
            if ($mut_flag) {
                $fl++;
            }
        }
        return ($hits, $fl);
    }

    my ($h1, $f1);
    for (1 .. 70) {
        $mut_delim = ':';
        $mut_flag  = 0;
        ($h1, $f1) = m15_ro_invalidation('a:b:c');
    }
    is($h1, 2, 'M15a-3 preheader RO cache warm hits before mutation');
    is($f1, 0, 'M15a-3 preheader RO truthy flag warm before mutation');

    # Trigger cold call mid-loop that mutates both $mut_delim and $mut_flag
    $mut_delim = ':';
    $mut_flag  = 0;
    ($h1, $f1) = m15_ro_invalidation(':;!;;:');
    # Before '!': ':' hits (1), ';' misses, fl=0
    # At '!': mut_delim=';', mut_flag=1
    # After '!': ';' hits (2), ';' hits (3), ':' misses, fl=3
    is($h1, 3, 'M15a-3 ro_clean invalidates cached RO delim after Perl call');
    is($f1, 3, 'M15a-3 ro_clean invalidates cached RO truthy flag after Perl call');

    # kb_byte invalidation when $ch is overwritten with a non-1-byte string mid-loop
    sub m15_kb_overwrite ($text) {
        my $n = length($text);
        my $i = 0;
        my $hits = 0;
        my $ch = "";
        while ($i < $n) {
            $ch = substr($text, $i, 1);
            $i++;
            if ($ch eq 'x') {
                $ch = 'xx';
            }
            if ($ch eq 'x') {
                $hits++;
            }
        }
        return $hits;
    }
    my $ov = 0;
    for (1 .. 70) {
        $ov = m15_kb_overwrite('axbxc');
    }
    is($ov, 0, 'M15a-3 kb_byte invalidated when target SV is overwritten with 2-byte PV');
}

# =========================================================================
# Part 4: M15b-1 sub-JIT outer lexical %HASH / @ARRAY reads & exists
# =========================================================================

{
    my %MAKERS = (
        Foo => { is_class => 1, tag => 'alpha' },
        Bar => { is_class => 0, tag => 'beta' },
    );
    my @TABLE = (10, 20, 30, 40);
    $TABLE[200] = 300;

    sub m15_is_class {
        my ($c) = @_;
        return $MAKERS{$c} && $MAKERS{$c}{is_class};
    }
    sub m15_has_maker {
        my ($c) = @_;
        return exists $MAKERS{$c};
    }
    sub m15_has_foo {
        return exists $MAKERS{Foo};
    }
    sub m15_get_table_dyn {
        my ($i) = @_;
        return $TABLE[$i];
    }
    sub m15_get_table_const {
        return $TABLE[200];
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $b0 = Perl::JIT::stats()->{entry_bailouts};
    for (1 .. 70) {
        die "ic1" unless m15_is_class('Foo') == 1;
        die "ic2" unless m15_is_class('Bar') == 0;
        die "ic3" if m15_is_class('Missing');
        die "hm1" unless m15_has_maker('Bar');
        die "hm2" if m15_has_maker('Missing');
        die "hf1" unless m15_has_foo();
        die "td1" unless m15_get_table_dyn(1) == 20;
        die "tc1" unless m15_get_table_const() == 300;
    }
    ok(Perl::JIT::stats()->{regions_compiled} - $c0 >= 5,
       'M15b-1 outer %HASH/@ARRAY sub-JIT functions compiled');
    is(Perl::JIT::stats()->{entry_bailouts}, $b0,
       'M15b-1 outer %HASH/@ARRAY warm calls had 0 bailouts');

    # Exact bool return from exists $MAKERS{$c}
    my $ex_t = m15_has_maker('Foo');
    my $ex_f = m15_has_maker('Nope');
    ok(is_bool($ex_t) && $ex_t,  'M15b-1 exists $OUTER{$k} true preserves builtin::is_bool');
    ok(is_bool($ex_f) && !$ex_f, 'M15b-1 exists $OUTER{$k} false preserves builtin::is_bool');

    # Live mutation of outer %MAKERS and @TABLE is observed immediately
    $MAKERS{Baz} = { is_class => 1 };
    $TABLE[200] = 333;
    is(m15_is_class('Baz'), 1, 'M15b-1 live outer %HASH insertion visible');
    is(m15_get_table_const(), 333, 'M15b-1 live outer @ARRAY update visible');
    is(m15_get_table_dyn(500), undef, 'M15b-1 outer @ARRAY out-of-bounds returns undef');
    is(m15_get_table_dyn(-1), 333, 'M15b-1 outer @ARRAY negative index bails out cleanly');

    # CvCLONED closures over distinct lexical hashes/arrays
    sub m15_make_lookup ($init_h, $init_a) {
        my %h = %$init_h;
        my @a = @$init_a;
        return (
            sub { my ($k) = @_; return exists $h{$k} ? $h{$k} : -1; },
            sub { my ($i) = @_; return $a[$i]; },
        );
    }
    my ($lh1, $la1) = m15_make_lookup({ a => 11, b => 22 }, [100, 200]);
    my ($lh2, $la2) = m15_make_lookup({ a => 99 },          [700, 800]);
    for (1 .. 70) {
        die "lh1" unless $lh1->('a') == 11 && $lh1->('z') == -1;
        die "lh2" unless $lh2->('a') == 99 && $lh2->('b') == -1;
        die "la1" unless $la1->(1) == 200;
        die "la2" unless $la2->(1) == 800;
    }
    is($lh1->('b'), 22,  'M15b-1 CvCLONED closure #1 reads its own outer %h');
    is($lh2->('b'), -1,  'M15b-1 CvCLONED closure #2 reads its own outer %h');
    is($la1->(0),   100, 'M15b-1 CvCLONED closure #1 reads its own outer @a');
    is($la2->(0),   700, 'M15b-1 CvCLONED closure #2 reads its own outer @a');

    # Restricted hash (SVf_READONLY) must bail out cleanly rather than misbehaving
    my %RESTRICTED = (ok => 42);
    lock_keys(%RESTRICTED);
    sub m15_read_restricted { my ($k) = @_; return $RESTRICTED{$k}; }
    for (1 .. 70) {
        die "rk" unless m15_read_restricted('ok') == 42;
    }
    my $rk_ok = eval { m15_read_restricted('bad_key'); 1 };
    ok(!$rk_ok, 'M15b-1 restricted outer %HASH disallowed key throws via Perl fallback');
    like($@, qr/Attempt to access disallowed key/, 'M15b-1 restricted hash error matches Perl');

    # Tied hash must bail out cleanly and invoke FETCH
    package M15::TiedHash {
        sub TIEHASH { bless { n => 0 }, shift }
        sub FETCH   { my ($s, $k) = @_; $s->{n}++; return "tied:$k:$s->{n}" }
        sub EXISTS  { my ($s, $k) = @_; return $k eq 'yes' }
    }
    my %TIED;
    tie %TIED, 'M15::TiedHash';
    sub m15_read_tied { my ($k) = @_; return $TIED{$k}; }
    my $tv;
    for (1 .. 70) {
        $tv = m15_read_tied('x');
    }
    is($tv, 'tied:x:70', 'M15b-1 tied outer %HASH invokes FETCH on every call');
}

# =========================================================================
# Part 5: M15b-1 & M15b-2 numeric bitwise & shift ops (sub-JIT & loop-JIT)
# =========================================================================

{
    # 5a. Sub-JIT classic (no feature 'bitwise'), feature 'bitwise', and use integer bitwise ops
    {
        no feature 'bitwise';
        sub m15_sub_preserve { return $_[0]->{preserve} & 6; }
        sub m15_sub_bit_ops  { my ($a, $b) = @_; return (($a & $b) | ($a ^ $b)) + ($a << 2) + ($b >> 1); }
        sub m15_sub_stacked  {
            my ($x, $y) = @_;
            $x &= 255;
            $x |= $y;
            $x ^= 15;
            $x <<= 1;
            $x >>= 2;
            return $x;
        }
        sub m15_sub_shl_classic { my ($x, $n) = @_; return $x << $n; }
        sub m15_sub_shr_classic { my ($x, $n) = @_; return $x >> $n; }
        sub m15_sub_and_classic { my ($a, $b) = @_; return $a & $b; }
    }
    sub m15_sub_nbit_pure {
        use feature 'bitwise';
        my ($a, $b) = @_;
        return (($a & $b) | ($a ^ $b));
    }
    sub m15_sub_int_ops {
        use integer;
        my ($a, $b, $s) = @_;
        return ((~$a) ^ ($b >> $s)) + ($a << 1);
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $obj = { preserve => 7 };
    my $exp_int_ops = do { use integer; ((~(-5)) ^ (-16 >> 2)) + (-5 << 1) };
    for (1 .. 70) {
        die "p"   unless m15_sub_preserve($obj) == 6;
        die "bo"  unless m15_sub_bit_ops(12, 10) == (14 + 48 + 5);
        die "st"  unless m15_sub_stacked(300, 16) == (((((300 & 255) | 16) ^ 15) << 1) >> 2);
        die "nbp" unless m15_sub_nbit_pure(12, 10) == 14;
        die "io"  unless m15_sub_int_ops(-5, -16, 2) == $exp_int_ops;
        die "sl"  unless m15_sub_shl_classic(1, 62) == 4611686018427387904;
        die "sr"  unless m15_sub_shr_classic(1024, 3) == 128;
        die "ac"  unless m15_sub_and_classic(10, 12) == 8;
    }
    ok(Perl::JIT::stats()->{regions_compiled} - $c0 >= 7,
       'M15b-1 bitwise sub-JIT functions compiled');

    # Edge cases & bailout parity in sub-JIT
    is(m15_sub_and_classic("10", "12"), "10",
       'M15b-1 sub-JIT classic string bitwise bails out and returns string');
    is(m15_sub_and_classic(dualvar(10, "xx"), 12), 8,
       'M15b-1 sub-JIT classic bitwise on dualvar returns numeric IV');
    {
        my $s = 10; my $str = "$s";
        is(m15_sub_and_classic($s, 12), 8,
           'M15b-1 sub-JIT classic bitwise on stringified IV returns numeric IV');
    }
    is(m15_sub_and_classic(-1, 7), 7,
       'M15b-1 sub-JIT negative non-integer & bails out cleanly');
    is(m15_sub_shl_classic(1, 63), 9223372036854775808,
       'M15b-1 sub-JIT 1 << 63 bails out to UV promotion');
    is(m15_sub_shl_classic(2, 62), 9223372036854775808,
       'M15b-1 sub-JIT 2 << 62 high-bit overflow bails out to UV');
    is(m15_sub_shl_classic(8, -1), 4,
       'M15b-1 sub-JIT negative shift count bails out cleanly');
    is(m15_sub_shl_classic(1, 64), 0,
       'M15b-1 sub-JIT shift count 64 bails out cleanly');
    is(m15_sub_shr_classic(-1, 1), 9223372036854775807,
       'M15b-1 sub-JIT negative non-integer >> bails out cleanly');
    is(m15_sub_shr_classic(8, -1), 16,
       'M15b-1 sub-JIT negative >> shift count bails out cleanly');
    is(m15_sub_and_classic(1.5, 3), 1,
       'M15b-1 sub-JIT float operand bails out cleanly');

    # Signed arithmetic shift right & ~ under use integer
    {
        use integer;
        is(m15_sub_int_ops(0, -5, 1), (~0 ^ (-5 >> 1)) + 0,
           'M15b-1 sub-JIT use integer arithmetic >> on negative IV');
        is(m15_sub_int_ops(0, -5, 63), (~0 ^ (-5 >> 63)) + 0,
           'M15b-1 sub-JIT use integer >> 63 produces -1');
    }

    # 5b. Loop-JIT classic, feature 'bitwise', use integer, while-cond, and deopts
    sub m15_loop_fnv1a ($n) {
        use integer;
        my $h = 2166136261;
        for my $i (0 .. $n) {
            my $x = $i ^ 7;
            $h = ($h ^ $x) * 16777619;
            $h ^= ($h >> 13);
            $h &= ~($i << 1);
        }
        return $h;
    }

    sub m15_loop_classic ($n) {
        no feature 'bitwise';
        my $acc = 0;
        for my $i (0 .. $n) {
            my $m = $i & 255;
            $acc = (($acc | $m) ^ ($i << 2)) + ($i >> 1);
        }
        return $acc;
    }

    sub m15_loop_nbit ($n) {
        use feature 'bitwise';
        my $acc = 0;
        for my $i (0 .. $n) {
            $acc ^= ($i & 63) | ($i >> 2);
        }
        return $acc;
    }

    sub m15_loop_while_cond ($x) {
        my $cnt = 0;
        while (($x & 1) == 0 && $x > 0) {
            $x >>= 1;
            $cnt++;
        }
        return $cnt;
    }

    my $lc0 = Perl::JIT::stats()->{regions_compiled};
    my ($r_fnv, $r_cls, $r_nb, $r_wc);
    for (1 .. 70) {
        $r_fnv = m15_loop_fnv1a(200);
        $r_cls = m15_loop_classic(200);
        $r_nb  = m15_loop_nbit(200);
        $r_wc  = m15_loop_while_cond(1 << 20);
    }
    ok(Perl::JIT::stats()->{regions_compiled} - $lc0 >= 4,
       'M15b-2 loop-JIT bitwise loops compiled');

    # Compare against uncompiled reference calculations
    my $exp_fnv = do {
        use integer;
        my $h = 2166136261;
        my $i = 0;
        while ($i <= 200) {
            my $x = $i ^ 7;
            $h = ($h ^ $x) * 16777619;
            $h ^= ($h >> 13);
            $h &= ~($i << 1);
            $i++;
        }
        $h;
    };
    is($r_fnv, $exp_fnv, 'M15b-2 loop-JIT use integer FNV-1a matches reference');
    is($r_wc, 20, 'M15b-2 loop-JIT while ($x & 1) == 0 trailing-zero count');

    my $exp_cls = 0;
    {
        my $i = 0;
        while ($i <= 200) {
            $exp_cls = (($exp_cls | ($i & 255)) ^ ($i << 2)) + ($i >> 1);
            $i++;
        }
    }
    is($r_cls, $exp_cls, 'M15b-2 loop-JIT classic bitwise loop matches reference');

    my $exp_nb = 0;
    {
        use feature 'bitwise';
        my $i = 0;
        while ($i <= 200) {
            $exp_nb ^= ($i & 63) | ($i >> 2);
            $i++;
        }
    }
    is($r_nb, $exp_nb, 'M15b-2 loop-JIT feature bitwise loop matches reference');

    # Mid-loop deopt tests: classic string bitwise, << UV overflow, negative shift
    sub m15_loop_sv_and_num ($arr, $mask) {
        no feature 'bitwise';
        my @out;
        for my $v (@$arr) {
            push @out, ($v & $mask);
        }
        return \@out;
    }
    my $num_arr = [ 10, 14, 15, 7 ];
    my $res_and;
    for (1 .. 70) {
        $res_and = m15_loop_sv_and_num($num_arr, 12);
    }
    is_deeply($res_and, [8, 12, 12, 4], 'M15b-2 loop-JIT SV unbox bitwise &');
    # Now trigger entry/mid-loop deopt on pure strings!
    is_deeply(m15_loop_sv_and_num([ "10", 10, 15 ], "12"), ["10", 8, 12],
              'M15b-2 loop-JIT pure string bitwise entry deopt preserves string semantics');
    is_deeply(m15_loop_sv_and_num([ 10, "10", 15 ], "12"), [8, 8, 12],
              'M15b-2 loop-JIT matches stock Perl mask numification on mixed IV/PV');

    sub m15_loop_pair_and ($pairs) {
        no feature 'bitwise';
        my @out;
        for my $p (@$pairs) {
            push @out, ($p->[0] & $p->[1]);
        }
        return \@out;
    }
    for (1 .. 70) {
        m15_loop_pair_and([ [10, 12], [14, 12] ]);
    }
    is_deeply(m15_loop_pair_and([ [10, 12], ["10", "12"], [15, 7] ]),
              [8, "10", 7],
              'M15b-2 loop-JIT mid-loop deopt on pure string pair preserves string semantics');

    sub m15_loop_shl_deopt ($shifts) {
        my @out;
        for my $s (@$shifts) {
            push @out, (1 << $s);
        }
        return \@out;
    }
    for (1 .. 70) {
        m15_loop_shl_deopt([0, 1, 2, 62]);
    }
    is_deeply(m15_loop_shl_deopt([1, 62, 63, 64, -1]),
              [2, 4611686018427387904, 9223372036854775808, 0, 0],
              'M15b-2 loop-JIT << mid-loop deopt handles 63 (UV), 64, and -1 accurately');
}

# =========================================================================
# Part 6: CPAN corpus regression tests (4-arg substr_left & coderef entersub)
# =========================================================================

{
    # 6a. 4-arg mutating substr($s, 0, 1, '') compiles to OP_SUBSTR_LEFT with
    # OPpARG4_MASK == 4 (both 0 and '' nulled out); must NOT compile as read-only!
    sub m15_drain_substr_left ($in) {
        use integer;
        my $acc = 0;
        for (my $k = 0; length($in) > 0; $k++) {
            my $d = ord substr($in, 0, 1, '');
            $acc += ($d & 0x1f);
            last if $k > 100;
        }
        return ($acc, $in);
    }
    sub m15_sub_substr_left_4arg {
        my ($s) = @_;
        my $ch = substr($s, 0, 1, '');
        return "$ch:$s";
    }
    my ($acc, $rem, $sr);
    for (1 .. 70) {
        ($acc, $rem) = m15_drain_substr_left('abcd');
        $sr = m15_sub_substr_left_4arg('xyz');
    }
    is($acc, 1 + 2 + 3 + 4, 'M15 CPAN reg: 4-arg substr_left mutates input inside bitwise loop');
    is($rem, '',            'M15 CPAN reg: 4-arg substr_left drains string completely');
    is($sr,  'x:yz',        'M15 CPAN reg: 4-arg substr_left in sub-JIT preserves mutation');

    # 6b. Indirect coderef call $cb->($_[0]) in a Mojo::Base-style lazy accessor
    # must NOT be mistaken for a self-recursive OP_ENTERSUB in sub-JIT.
    my $attr = 'lazy';
    my $cb   = sub { return 'built:' . ($_[0]{seed} // 0) };
    my $lazy_acc = sub {
        return exists $_[0]{$attr} ? $_[0]{$attr} : ($_[0]{$attr} = $cb->($_[0])) if @_ == 1;
        $_[0]{$attr} = $_[1];
        $_[0];
    };
    my $last_lazy;
    for my $i (1 .. 70) {
        my $o = { seed => $i };
        $last_lazy = $lazy_acc->($o);
    }
    is($last_lazy, 'built:70',
       'M15 CPAN reg: indirect coderef call $cb->($_[0]) rejected cleanly by sub-JIT');
}

# =========================================================================
# Part 7: M15 Soundness Audit Regression Tests (P0-1 through P0-5)
# =========================================================================

{
    # P0-1: Throwing/readonly local inside a stateful sub called from a
    # no_direct_croak loop must NOT leak g_loop_catch_throw.
    package M15::BoomObj {
        sub new     { bless { arm => $_[1] }, $_[0] }
        sub DESTROY { die "m15_destroy_boom\n" if $_[0]->{arm} }
    }
    my $arm_boom = 0;
    my $make_ro  = 0;
    sub m15_p01_callee {
        my $x;
        if ($arm_boom) {
            $x = M15::BoomObj->new(1);
        }
        elsif ($make_ro) {
            $x = "locked";
            Internals::SvREADONLY($x, 1);
        }
        else {
            $x = "ok";
        }
        return $x;
    }
    sub m15_p01_loop ($n) {
        my $cnt = 0;
        for my $i (1 .. $n) {
            my $r = m15_p01_callee();
            $cnt++;
        }
        return $cnt;
    }
    for (1 .. 70) {
        die "p01" unless m15_p01_loop(2) == 2;
    }
    {
        my @warns;
        local $SIG{__WARN__} = sub { push @warns, $_[0] };
        $arm_boom = 1;
        m15_p01_loop(2);
        $arm_boom = 0;
        ok(scalar(grep { /m15_destroy_boom/ } @warns) >= 1,
           'P0-1: DESTROY inside stateful sub runs cleanly without corrupting unwind state');
    }
    $make_ro = 1;
    my $ok = eval { m15_p01_loop(2); 1 };
    ok($ok && !$@,
       'P0-1: readonly pad-local clear replaces slot cleanly like stock Perl save_clearsv');
    $make_ro = 0;
    # Verify g_loop_catch_throw did NOT leak: a subsequent direct loop throwing via Perl call
    # must throw cleanly instead of returning JIT_LOOP_THROW_SENTINEL to runops!
    sub m15_p01_plain_die { die "m15_after_boom\n" }
    sub m15_p01_direct_loop ($do_die) {
        my $s = 0;
        for my $i (1 .. 5) {
            m15_p01_plain_die() if $do_die && $i == 3;
            $s += $i;
        }
        return $s;
    }
    for (1 .. 70) { m15_p01_direct_loop(0); }
    $ok = eval { m15_p01_direct_loop(1); 1 };
    is($@, "m15_after_boom\n", 'P0-1: g_loop_catch_throw cleanly restored after readonly croak');

    # P0-2: kb_sv_slot must be invalidated by container writes aliasing the substr target
    use feature 'refaliasing';
    no warnings 'experimental::refaliasing';
    sub m15_p02_kb_alias ($text) {
        my @a = ("z");
        \my $ch = \$a[0];
        my $hits = 0;
        for my $i (0 .. length($text) - 1) {
            $ch = substr($text, $i, 1);
            $a[0] = "b";
            $hits++ if $ch eq "a";
        }
        return $hits;
    }
    my $p02_r = -1;
    for (1 .. 70) { $p02_r = m15_p02_kb_alias("aaaa"); }
    is($p02_r, 0, 'P0-2: kb_sv_slot invalidated by container write aliasing substr target');

    # P0-3: ro_* cache must NOT go stale when Pattern B iter aliases a read-only lexical
    sub m15_p03_ro_iter_alias {
        my $ro = "a";
        my @arr;
        \$arr[0] = \$ro;
        my $text = "aa";
        my $hits = 0;
        for my $el (@arr) {
            $el =~ tr/a/b/;
            my $c = substr($text, 0, 1);
            $hits++ if $c eq $ro;
        }
        return $hits;
    }
    my $p03_r = -1;
    for (1 .. 70) { $p03_r = m15_p03_ro_iter_alias(); }
    is($p03_r, 0, 'P0-3: ro_byte cache disabled when Pattern B iter mutates aliased outer lexical');

    # P0-4: ro_clean_slot must be allocated and invalidated by mutating JIR_CALL_SUB_JIT
    sub m15_p04_mutate_hr { $_[0]->{k} = "b"; return 1; }
    sub m15_p04_ro_subjit ($text) {
        my %h = (k => "a");
        \my $ro = \$h{k};
        my $hits = 0;
        my $ch = "";
        for my $i (0 .. length($text) - 1) {
            $ch = substr($text, $i, 1);
            m15_p04_mutate_hr(\%h) if $i == 1;
            $hits++ if $ch eq $ro;
        }
        return $hits;
    }
    my $p04_r = -1;
    for (1 .. 70) { $p04_r = m15_p04_ro_subjit("aaa"); }
    # i=0: $ro="a", $ch="a" -> hit (1)
    # i=1: mutates $h{k}="b" (aliases $ro), $ch="a" ne "b" -> miss
    # i=2: $ro="b", $ch="a" ne "b" -> miss
    is($p04_r, 1, 'P0-4: ro_clean_slot allocated and invalidated by mutating JIR_CALL_SUB_JIT');

    # P0-5: JIT_SLOT_LOOP_WRAPPER inline fast path must preserve caller PL_curcop/PL_op
    # across a mid-loop deopt inside the loop wrapper.
    my $lw_arr = [ 1, 2, 3 ];
    my $lw_sum = 0;
    sub m15_p05_lw {
        my $i = 0;
        my $n = scalar(@$lw_arr);
        while ($i < $n) {
            $lw_sum += $lw_arr->[$i];
            $i++;
        }
    }
    sub m15_p05_caller ($times) {
        my $i = 0;
        while ($i < $times) {
            m15_p05_lw();
            $i++;
        }
        return $lw_sum;
    }
    for (1 .. 70) {
        $lw_sum = 0;
        $lw_arr = [ 1, 2, 3 ];
        m15_p05_caller(2);
    }
    # Now trigger a mid-loop deopt inside m15_p05_lw (overflow/NV element)
    $lw_sum = 0;
    $lw_arr = [ 1, 2.5, 3 ];
    is(m15_p05_caller(2), 13, 'P0-5: JIT_SLOT_LOOP_WRAPPER mid-loop deopt preserves caller state');

    # P1-6: void-context ~ under use integer
    sub m15_p16_void_comp ($n) {
        use integer;
        no warnings 'void';
        my $s = 0;
        for my $i (0 .. $n) {
            ~$i;
            $s += $i;
        }
        return $s;
    }
    my $p16 = 0;
    for (1 .. 70) { $p16 = m15_p16_void_comp(10); }
    is($p16, 55, 'P1-6: void-context ~ under use integer works cleanly');
}

done_testing();
