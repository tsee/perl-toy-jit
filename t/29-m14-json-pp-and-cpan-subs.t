use v5.44;
use strict;
use warnings;
use Test::More;
use builtin qw(is_bool);
no warnings 'experimental::builtin';
use Perl::JIT;

# =========================================================================
# Part 1: M14a inline 1-byte / empty ASCII eq/ne, PV reuse, substr/append
# =========================================================================

{
    # 1a. Inline 0-byte and 1-byte eq/ne in loops (ASCII, UTF-8, dualvar, magic)
    sub m14_scan_eq ($text) {
        my $n = length($text);
        my $i = 0;
        my $q = 0;
        my $empty = 0;
        my $ch = "";
        while ($i < $n) {
            $ch = substr($text, $i, 1);
            $i++;
            if ($ch eq '"') {
                $q++;
            }
            elsif ($ch eq '') {
                $empty++;
            }
        }
        return "$q:$empty:$ch";
    }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $m0 = Perl::JIT::stats()->{mid_deopts};
    my $s = 'a"b"c"d"e"f"g"h"i"j"k"l"m"n"o"p"q"r"s"t"u"v"w"x"y"z"';
    my $r;
    for (1 .. 60) {
        $r = m14_scan_eq($s);
    }
    is($r, '26:0:"', 'M14a loop 1-byte eq + fused substr works');
    ok(Perl::JIT::stats()->{regions_compiled} > $c0, 'M14a scanner loop compiled');
    is(Perl::JIT::stats()->{mid_deopts}, $m0, 'M14a ASCII scanner has 0 mid_deopts');

    # UTF-8 equivalence: Latin-1 vs UTF-8 upgraded chr(0xe9)
    my $u8 = chr(0xe9);
    utf8::upgrade($u8);
    my $lat = chr(0xe9);
    utf8::downgrade($lat);
    my $matched = 0;
    for my $item ($u8, $lat, "x", "", $u8) {
        $matched++ if $item eq $lat;
    }
    is($matched, 3, 'M14a eq handles UTF-8 vs Latin-1 bytes identically to Perl');
}

{
    # 1b. Inline 1-byte append crossing SvLEN growth boundary + large local > 4096
    sub m14_build_str ($src) {
        my $out = "";
        my $n = length($src);
        my $i = 0;
        my $ch = "";
        while ($i < $n) {
            $ch = substr($src, $i, 1);
            $i++;
            $out .= $ch;
        }
        return $out;
    }

    my $small = "hello, world! 0123456789";
    my $big   = "abcdefghij" x 500; # 5000 bytes (> 4096 buffer retention cap)
    my ($rs, $rb);
    for (1 .. 60) {
        $rs = m14_build_str($small);
    }
    $rb = m14_build_str($big);
    is($rs, $small, 'M14a inline 1-byte append builds short string accurately');
    is($rb, $big, 'M14a inline 1-byte append grows cleanly past SvLEN and 4096 bytes');
    is(length($rb), 5000, 'M14a 5000-byte string has exact length');
}

{
    # 1c. Self-aliasing substr ($s = substr($s, 1, 1)) must deopt cleanly, not corrupt
    sub m14_self_substr ($in) {
        my $s = $in;
        my $i = 0;
        while ($i < 2) {
            $s = substr($s, 1, 2);
            $i++;
        }
        return $s;
    }
    my $r;
    for (1 .. 60) {
        $r = m14_self_substr("abcdef");
    }
    is($r, "c", 'M14a self-aliasing substr preserves exact Perl semantics');
}

{
    # 1d. Stateful sub pad-local PV buffer reuse & stale-undef semantics
    my ($s_txt, $s_pos, $s_ch);
    sub m14_next () { return $s_ch = substr($s_txt, $s_pos++, 1); }
    sub m14_tok () {
        my $buf = "";
        my $unused;
        if (defined $unused) {
            return "STALE_BUG";
        }
        if ($s_ch eq '"') {
            m14_next();
            while (defined $s_ch && $s_ch ne '"') {
                $buf .= $s_ch;
                m14_next();
            }
            m14_next();
            return $buf;
        }
        return "";
    }
    sub m14_run_tok ($input) {
        $s_txt = $input;
        $s_pos = 0;
        my @out;
        m14_next();
        while (defined $s_ch && $s_ch ne '') {
            if ($s_ch eq '"') {
                push @out, m14_tok();
            }
            else {
                m14_next();
            }
        }
        return \@out;
    }

    my $in = join(' ', map { qq{"tok$_"} } (1 .. 80));
    my $res;
    for (1 .. 4) {
        $res = m14_run_tok($in);
    }
    is(scalar(@$res), 80, 'M14a stateful sub PV reuse produced all 80 tokens');
    is($res->[0], 'tok1', 'M14a first token exact');
    is($res->[79], 'tok80', 'M14a last token exact');

    # Also test >4096 byte string in stateful sub local (must still clear cleanly)
    my $long_tok = 'z' x 5000;
    my $r2 = m14_run_tok(qq{"$long_tok" "ok"});
    is(length($r2->[0]), 5000, 'M14a stateful sub >4KB local handled accurately');
    is($r2->[1], 'ok', 'M14a subsequent call after >4KB local starts clean');
}

{
    # 1e. Unaliased GV sub redefinition invalidates inline JIT_CGUARD_DIRECT
    sub m14_unaliased_callee ($x) { return $x + 1; }
    sub m14_direct_caller ($n) {
        my $sum = 0;
        for (my $i = 0; $i < $n; $i++) {
            $sum += m14_unaliased_callee($i);
        }
        return $sum;
    }
    my $before;
    for (1 .. 60) { $before = m14_direct_caller(10); }
    is($before, 55, 'M14a inline direct-CV guard before redefine');
    {
        no warnings 'redefine';
        *m14_unaliased_callee = sub ($x) { return $x + 10; };
    }
    is(m14_direct_caller(10), 145, 'M14a inline direct-CV guard catches unaliased GV redefine');
}

# =========================================================================
# Part 2: M14b JT_BOOL returns, dynamic HV keys, CvCLONED closures, OP_REF
# =========================================================================

{
    # 2a. Type::Tiny-style predicate methods returning JT_BOOL
    sub m14_has_parent  { exists $_[0]{parent} }
    sub m14_has_message { defined $_[0]{message} }
    sub m14_is_empty    { !@_ }
    sub m14_is_foo      { $_[0] eq 'foo' }
    sub m14_is_pos      { $_[0] > 0 }
    sub m14_is_ref      { ref $_[0] }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $b0 = Perl::JIT::stats()->{entry_bailouts};
    my $obj1 = { parent => 0, message => "ok" };
    my $obj2 = { message => undef };

    for (1 .. 70) {
        ok(m14_has_parent($obj1), 'exists predicate true') if $_ == 70;
        ok(!m14_has_parent($obj2), 'exists predicate false') if $_ == 70;
        ok(m14_has_message($obj1), 'defined predicate true') if $_ == 70;
        ok(!m14_has_message($obj2), 'defined predicate false') if $_ == 70;
        ok(m14_is_empty(), 'empty predicate true') if $_ == 70;
        ok(!m14_is_empty(1), 'empty predicate false') if $_ == 70;
        ok(m14_is_foo('foo'), 'eq predicate true') if $_ == 70;
        ok(!m14_is_foo('bar'), 'eq predicate false') if $_ == 70;
        ok(m14_is_pos(5), 'gt predicate true') if $_ == 70;
        ok(!m14_is_pos(-1), 'gt predicate false') if $_ == 70;
        ok(m14_is_ref($obj1), 'ref predicate true') if $_ == 70;
        ok(!m14_is_ref('str'), 'ref predicate false') if $_ == 70;
        # Exercise hot calls without spamming TAP
        m14_has_parent($obj1);
        m14_has_message($obj1);
        m14_is_empty();
        m14_is_foo('foo');
        m14_is_pos(5);
        m14_is_ref($obj1);
    }

    ok(Perl::JIT::stats()->{regions_compiled} - $c0 >= 5,
       'M14b JT_BOOL predicate subs compiled');
    is(Perl::JIT::stats()->{entry_bailouts}, $b0,
       'M14b JT_BOOL predicate subs had 0 bailouts');

    # Verify builtin::is_bool preservation
    ok(is_bool(m14_has_parent($obj1)), 'JT_BOOL true return preserves builtin::is_bool');
    ok(is_bool(m14_has_parent($obj2)), 'JT_BOOL false return preserves builtin::is_bool');
    is(m14_has_parent($obj1), 1, 'JT_BOOL true stringifies/numifies to 1');
    is(m14_has_parent($obj2), '', 'JT_BOOL false stringifies to empty string');

    # Direct JIR_CALL_SUB_JIT from a loop calling JT_BOOL predicate
    my @objs = map { ($_ % 2 == 0) ? { parent => $_ } : {} } (1 .. 100);
    my $cnt = 0;
    for my $o (@objs) {
        $cnt++ if m14_has_parent($o);
    }
    is($cnt, 50, 'M14b loop calling JT_BOOL sub-JIT predicate returns exact count');
}

{
    # 2b. Dynamic hash keys in sub-JIT (read, exists, write + bailout edge cases)
    sub m14_hv_get    { my ($h, $k) = @_; return $h->{$k}; }
    sub m14_hv_exists { my ($h, $k) = @_; return exists $h->{$k}; }
    sub m14_hv_set    { my ($h, $k, $v) = @_; $h->{$k} = $v; return $h; }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my %h = (a => 10, b => 'hello');
    for my $i (1 .. 70) {
        m14_hv_set(\%h, "k", $i);
        die "get mismatch" unless m14_hv_get(\%h, "k") == $i;
        die "exists mismatch" unless m14_hv_exists(\%h, "k");
    }
    ok(Perl::JIT::stats()->{regions_compiled} - $c0 >= 3,
       'M14b dynamic HV key get/exists/set subs compiled');
    is(m14_hv_get(\%h, "b"), 'hello', 'M14b dynamic HV get reads string key');
    is(m14_hv_get(\%h, "missing"), undef, 'M14b dynamic HV get missing returns undef');
    ok(!m14_hv_exists(\%h, "missing"), 'M14b dynamic HV exists missing is false');

    # Restricted hash bailout on unknown key write
    use Hash::Util qw(lock_keys);
    my %rh = (ok => 1);
    lock_keys(%rh);
    my $err = '';
    eval { m14_hv_set(\%rh, 'bad_key', 99); };
    $err = $@;
    like($err, qr/disallowed key/, 'M14b dynamic HV write bails out cleanly on restricted hash');
}

{
    # 2c. Mojo::Base-style CvCLONED closure accessors sharing one optree
    sub m14_mk_basic ($attr) {
        return sub { return $_[0]{$attr} if @_ == 1; $_[0]{$attr} = $_[1]; $_[0] };
    }
    sub m14_mk_default ($attr, $value) {
        return sub {
            return exists $_[0]{$attr} ? $_[0]{$attr} : ($_[0]{$attr} = $value) if @_ == 1;
            $_[0]{$attr} = $_[1];
            $_[0];
        };
    }

    my $acc_name = m14_mk_basic('name');
    my $acc_role = m14_mk_basic('role');
    my $acc_temp = m14_mk_basic('temp');
    my $acc_port = m14_mk_default('port', 8080);
    my $acc_host = m14_mk_default('host', 'localhost');

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $b0 = Perl::JIT::stats()->{entry_bailouts};

    for my $i (1 .. 80) {
        my $o = {};
        my $r1 = $acc_name->($o, "u$i");
        die "chain" unless $r1 == $o;
        die "name" unless $acc_name->($o) eq "u$i";
        $acc_role->($o, "r$i");
        die "role" unless $acc_role->($o) eq "r$i";
        $acc_temp->($o, $i);
        die "temp" unless $acc_temp->($o) == $i;
        die "port def" unless $acc_port->($o) == 8080;
        $acc_port->($o, 9000 + $i);
        die "port set" unless $acc_port->($o) == 9000 + $i;
        die "host def" unless $acc_host->($o) eq 'localhost';
    }

    is(Perl::JIT::stats()->{regions_compiled} - $c0, 2,
       'M14b 5 closure clones compiled into exactly 2 shared optree regions');
    is(Perl::JIT::stats()->{entry_bailouts}, $b0,
       'M14b shared CvCLONED closure accessors had 0 entry bailouts');

    # Free one closure clone and verify sibling clones keep working safely
    undef $acc_temp;
    my $o2 = {};
    $acc_name->($o2, 'after_free');
    is($acc_name->($o2), 'after_free', 'M14b sibling clone works after another clone is freed');
    is($acc_port->($o2), 8080, 'M14b default closure clone works cleanly');

    # Mutating captured outer lexical in parent is visible to closure (dynamic pad load)
    my $dyn_val = 'v1';
    my $dyn_acc = sub {
        return exists $_[0]{k} ? $_[0]{k} : ($_[0]{k} = $dyn_val) if @_ == 1;
        $_[0]{k} = $_[1];
        $_[0];
    };
    for (1 .. 70) {
        my $t = {};
        die "v1" unless $dyn_acc->($t) eq 'v1';
    }
    $dyn_val = 'v2';
    is($dyn_acc->({}), 'v2', 'M14b outer lexical load reflects live parent mutation');
}

{
    # 2d. Non-boolean OP_REF in sub-JIT (string return + ref($x) eq 'HASH' + ref || class)
    sub m14_is_hashref { ref($_[0]) eq 'HASH' }
    sub m14_class_of   { ref($_[0]) || $_[0] }
    sub m14_reftype    { ref($_[0]) }

    my $c0 = Perl::JIT::stats()->{regions_compiled};
    my $blessed = bless {}, 'M14::Widget';
    for (1 .. 70) {
        die "hr" unless m14_is_hashref({}) && !m14_is_hashref([]);
        die "co1" unless m14_class_of($blessed) eq 'M14::Widget';
        die "co2" unless m14_class_of('M14::Widget') eq 'M14::Widget';
        die "rt1" unless m14_reftype([]) eq 'ARRAY';
        die "rt2" unless m14_reftype('plain') eq '';
    }
    ok(Perl::JIT::stats()->{regions_compiled} - $c0 >= 3,
       'M14b non-boolean OP_REF subs compiled');
    is(m14_class_of($blessed), 'M14::Widget', 'OP_REF returns blessed class name');
    is(m14_class_of('PlainPkg'), 'PlainPkg', 'OP_REF || fallback works for class name');
    is(m14_reftype(42), '', 'OP_REF returns empty string for non-ref IV');
}

# =========================================================================
# Part 3: M14 Soundness Audit Regression Tests (P0 #1, P0 #2)
# =========================================================================

{
    # P0 #1: Chained OP_AND/OP_OR must return actual LHS value, not JT_BOOL
    sub m14_chain_and_or { my ($a, $b, $c) = @_; ($a && $b) || ($c == 1) }
    sub m14_chain_or_and { my ($a, $b, $c) = @_; ($a || $b) && ($c == 1) }

    my ($r1, $r2, $r3);
    for (1 .. 70) {
        $r1 = m14_chain_and_or('hello', 'world', 0);
        $r2 = m14_chain_and_or(0, 'world', 1);
        $r3 = m14_chain_or_and(0, 0, 1);
    }
    is($r1, 'world', 'P0 #1: ($a && $b) || ($c == 1) returns verbatim string "world"');
    ok(!is_bool($r1), 'P0 #1: short-circuit string result is not coerced to bool');
    ok($r2 && is_bool($r2), 'P0 #1: RHS comparison branch returns bool true');
    is($r3, 0, 'P0 #1: ($a || $b) && ($c == 1) returns verbatim false LHS 0');
    ok(!is_bool($r3), 'P0 #1: short-circuit numeric 0 is not coerced to bool');
}

{
    # P0 #2: PV buffer reuse must preserve builtin::is_bool and dualvar numeric values
    require Scalar::Util;
    my $dv = Scalar::Util::dualvar(42, 'abc');
    my $bt = builtin::true;
    my $bf = builtin::false;

    my $dst_bool = 'initial_pv_buffer';
    my $dst_dv   = 'initial_pv_buffer';
    for my $i (1 .. 70) {
        $dst_bool = ($i % 2) ? $bt : $bf;
        $dst_dv   = $dv;
    }
    ok(is_bool($dst_bool), 'P0 #2: storing builtin::bool into PV buffer preserves is_bool');
    ok(!$dst_bool, 'P0 #2: stored builtin::false has false value');
    is("$dst_dv", 'abc', 'P0 #2: storing dualvar preserves string slot');
    is(0 + $dst_dv, 42, 'P0 #2: storing dualvar preserves numeric slot');

    # Also test overwriting existing HV entry via sub-JIT dynamic HV store
    my %box = (b => 'old_pv', d => 'old_pv');
    for (1 .. 70) {
        m14_hv_set(\%box, 'b', $bt);
        m14_hv_set(\%box, 'd', $dv);
    }
    ok(is_bool($box{b}), 'P0 #2: HV overwrite preserves builtin::is_bool');
    is(0 + $box{d}, 42, 'P0 #2: HV overwrite preserves dualvar numeric value');
}

done_testing();
