use v5.44;
use strict;
use warnings;
use Test::More;
use Scalar::Util qw(dualvar);
use Perl::JIT;

Perl::JIT::enable();

sub compiled_count { return Perl::JIT::stats()->{regions_compiled}; }

# ---------------------------------------------------------------------------
# 1. OP_TRANS and OP_TRANSR in loops
# ---------------------------------------------------------------------------
{
    my $c0 = compiled_count();
    my @out_def;
    for my $iter (1 .. 60) {
        my @hdrs = ('Content_Type', 'X_Request_Id', 'Accept_Encoding', 'plain-header');
        for (@hdrs) {
            tr/A-Z_/a-z-/;
        }
        @out_def = @hdrs if $iter == 60;
    }
    ok(compiled_count() > $c0, 'tr/// on foreach $_ compiled');
    is_deeply(\@out_def, ['content-type', 'x-request-id', 'accept-encoding', 'plain-header'],
              'tr/A-Z_/a-z-/ on foreach $_ produces exact results');

    $c0 = compiled_count();
    my ($cnt_sum, $zero_res) = (0, -1);
    for my $iter (1 .. 60) {
        my @vals = ('Foo_Bar', '12345', 'ABC');
        $cnt_sum = 0;
        for my $s (@vals) {
            my $n = ($s =~ tr/A-Z_/a-z-/);
            if ($n == 0) {
                $zero_res = $n;
            }
            $cnt_sum += $n;
        }
    }
    ok(compiled_count() > $c0, 'scalar-context tr/// in loop compiled');
    is($cnt_sum, 6, 'scalar-context tr/// returns exact replacement count');
    is($zero_res, 0, 'tr/// 0 matches returns numeric 0');
    is("$zero_res", '0', 'tr/// 0 matches stringifies to "0" (not "")');

    # OP_TRANSR (/r): non-destructive, including readonly source
    $c0 = compiled_count();
    my @r_out;
    my @ro_in = ('Alpha_One', 'Beta_Two', 'Gamma_Three');
    Internals::SvREADONLY($_, 1) for @ro_in;
    for my $iter (1 .. 60) {
        @r_out = ();
        for my $s (@ro_in) {
            push @r_out, ($s =~ tr/A-Z_/a-z-/r);
        }
    }
    ok(compiled_count() > $c0, 'OP_TRANSR in loop compiled');
    is_deeply(\@r_out, ['alpha-one', 'beta-two', 'gamma-three'], 'tr///r produces exact copy');
    is_deeply(\@ro_in, ['Alpha_One', 'Beta_Two', 'Gamma_Three'], 'tr///r leaves readonly input untouched');

    # Count-only OP_TRANS (OPpTRANS_IDENTICAL) on readonly strings
    $c0 = compiled_count();
    my $tot_upper = 0;
    for my $iter (1 .. 60) {
        $tot_upper = 0;
        for my $s (@ro_in) {
            $tot_upper += ($s =~ tr/A-Z//);
        }
    }
    ok(compiled_count() > $c0, 'count-only tr/A-Z// on readonly strings compiled');
    is($tot_upper, 6, 'count-only tr/A-Z// counts matches without mutating readonly SV');

    # /d, /s, /ds, /c, /cd, /cs edge cases in loops
    $c0 = compiled_count();
    my @mod_res;
    for my $iter (1 .. 60) {
        my @cases = (
            'a1b2c3',   # 0: tr/0-9//d -> abc
            'a   b  c', # 1: tr/ //s   -> a b c
            'xaax',     # 2: tr/a/x/s  -> xxx (unmapped x breaks squash!)
            'abca',     # 3: tr/abc/x/ds -> x (deleted b,c preserve squash!)
            'acba',     # 4: tr/abc/xy/ds -> xyx
            'a1b2c3',   # 5: tr/a-z/X/c -> aXbXcX
            'a1b2c3',   # 6: tr/a-z//cd -> abc
            'a112b33c', # 7: tr/a-z/X/cs -> aXbXc
            'aabbcc',   # 8: tr/a-z//s -> abc
        );
        my ($n0, $n1, $n2, $n3, $n4, $n5, $n6, $n7, $n8) = (0) x 9;
        for my $i (0 .. 0) {
            $n0 = ($cases[0] =~ tr/0-9//d);
            $n1 = ($cases[1] =~ tr/ //s);
            $n2 = ($cases[2] =~ tr/a/x/s);
            $n3 = ($cases[3] =~ tr/abc/x/ds);
            $n4 = ($cases[4] =~ tr/abc/xy/ds);
            $n5 = ($cases[5] =~ tr/a-z/X/c);
            $n6 = ($cases[6] =~ tr/a-z//cd);
            $n7 = ($cases[7] =~ tr/a-z/X/cs);
            $n8 = ($cases[8] =~ tr/a-z//s);
        }
        @mod_res = (@cases, $n0, $n1, $n2, $n3, $n4, $n5, $n6, $n7, $n8) if $iter == 60;
    }
    ok(compiled_count() > $c0, 'tr/// /d /s /ds /c modifiers loop compiled');
    is_deeply([@mod_res[0 .. 8]],
              ['abc', 'a b c', 'xxx', 'x', 'xyx', 'aXbXcX', 'abc', 'aXbXc', 'abc'],
              'tr/// /d /s /ds /c transformed strings match Perl 5.44');
    is_deeply([@mod_res[9 .. 17]],
              [3, 5, 2, 4, 4, 3, 3, 5, 6],
              'tr/// /d /s /ds /c counts match Perl 5.44');

    # Stacked lvalue target ($h{k} =~ tr/.../)
    $c0 = compiled_count();
    my %h;
    for my $iter (1 .. 60) {
        %h = (a => 'FOO_1', b => 'BAR_2');
        for my $k ('a', 'b') {
            $h{$k} =~ tr/A-Z_/a-z-/;
        }
    }
    ok(compiled_count() > $c0, 'stacked $h{$k} =~ tr/// compiled');
    is_deeply(\%h, { a => 'foo-1', b => 'bar-2' }, 'stacked $h{$k} =~ tr/// mutates hash values');

    # Dualvar 0-match clears numeric IV on mutating tr///
    my $dv_num_after = -1;
    for my $iter (1 .. 60) {
        my @dv = (dualvar(42, '123'));
        for my $s (@dv) {
            $s =~ tr/a-z/A-Z/;
        }
        $dv_num_after = $dv[0] + 0 if $iter == 60;
    }
    is($dv_num_after, 123, 'mutating tr/// with 0 matches clears dualvar IV like stock Perl');

    # Deopt cases: UTF-8, non-POK IV, readonly croak, tied scalar
    my $utf8_out;
    for my $iter (1 .. 60) {
        my @u = ($iter < 55) ? ('ABC') : ("CAF\x{00c9}");
        for my $s (@u) {
            $s =~ tr/A-Z/a-z/;
        }
        $utf8_out = $u[0];
    }
    is($utf8_out, "caf\x{00c9}", 'tr/// cleanly deopts on UTF-8 SV');

    my $iv_out;
    for my $iter (1 .. 60) {
        my @u = ($iter < 55) ? ('123') : (12345);
        for my $s (@u) {
            $s =~ tr/1-3/a-c/;
        }
        $iv_out = $u[0];
    }
    is($iv_out, 'abc45', 'tr/// cleanly deopts on pure IV SV');

    my $ro_err = '';
    eval {
        for my $iter (1 .. 60) {
            my @u = ('abc');
            Internals::SvREADONLY($u[0], 1) if $iter == 58;
            for my $s (@u) {
                $s =~ tr/a-z/A-Z/;
            }
        }
    };
    $ro_err = $@;
    like($ro_err, qr/Modification of a read-only value/, 'mutating tr/// deopts and croaks on readonly SV');
}

# ---------------------------------------------------------------------------
# 2. OP_TRANS and OP_TRANSR in sub-JIT
# ---------------------------------------------------------------------------
{
    sub m10_norm_hdr   { my $s = shift; $s =~ tr/A-Z_/a-z-/; return $s; }
    sub m10_norm_hdr_r { return $_[0] =~ tr/A-Z_/a-z-/r; }
    sub m10_cnt_digits { my $s = shift; return $s =~ tr/0-9//; }
    sub m10_del_ws     { my $s = shift; $s =~ tr/ \t//d; return $s; }

    my $c0 = compiled_count();
    my $orig = 'Content_Type';
    my ($r1, $r2, $r3, $r4);
    for (1 .. 60) {
        $r1 = m10_norm_hdr($orig);
        $r2 = m10_norm_hdr_r($orig);
        $r3 = m10_cnt_digits('a1b2c3d4');
        $r4 = m10_del_ws("a \t b  c");
    }
    cmp_ok(compiled_count() - $c0, '>=', 4, 'all 4 OP_TRANS/OP_TRANSR subs compiled');
    is($r1, 'content-type', 'sub-JIT lexical tr/// returns normalized copy');
    is($orig, 'Content_Type', 'sub-JIT lexical tr/// does not mutate caller arg');
    is($r2, 'content-type', 'sub-JIT $_[0] =~ tr///r works');
    is($r3, 4, 'sub-JIT count-only tr/0-9// returns 4');
    is($r4, 'abc', 'sub-JIT lexical tr///d works');
    is(m10_norm_hdr('X_Custom_Header'), 'x-custom-header', 'sub-JIT lexical tr/// works on readonly literal');
    is(m10_norm_hdr("FOO_\x{00e9}"), "foo-\x{00e9}", 'sub-JIT lexical tr/// bails cleanly on UTF-8');
    is(m10_norm_hdr_r("BAR_\x{00e9}"), "bar-\x{00e9}", 'sub-JIT tr///r bails cleanly on UTF-8');
}

# ---------------------------------------------------------------------------
# 3. OP_SUBST in loops (literal + char-class + anchors + PL_curpm + deopts)
# ---------------------------------------------------------------------------
{
    # Literal s///, s///g, overlapping, growing, shrinking, /gr
    my $c0 = compiled_count();
    my @lit_out;
    for my $iter (1 .. 60) {
        my @a = ('foo bar foo', 'foo bar foo', 'aaaa', 'aaa', 'a~1b~0c', 'aXb', 'plain');
        my ($n0, $n1, $n2, $n3, $u4, $n5, $n6) = ('', '', '', '', '', '', '');
        for my $i (0 .. 0) {
            $n0 = ($a[0] =~ s/foo/baz/);
            $n1 = ($a[1] =~ s/foo/baz/g);
            $n2 = ($a[2] =~ s/aa/b/g);
            $n3 = ($a[3] =~ s/aa/b/g);
            $u4 = ($a[4] =~ s/~1/\//gr);
            $u4 = ($u4 =~ s/~0/~/gr);
            $n5 = ($a[5] =~ s/X/LONG_REPL/g);
            $n6 = ($a[6] =~ s/missing/nope/g);
        }
        @lit_out = ($a[0], $a[1], $a[2], $a[3], $u4, $a[4], $a[5], $a[6],
                    $n0, $n1, $n2, $n3, $n5, $n6) if $iter == 60;
    }
    ok(compiled_count() > $c0, 'literal OP_SUBST loop compiled');
    is_deeply([@lit_out[0 .. 7]],
              ['baz bar foo', 'baz bar baz', 'bb', 'ba', 'a/b~c', 'a~1b~0c', 'aLONG_REPLb', 'plain'],
              'literal s/// /g /gr strings match Perl 5.44');
    is_deeply([@lit_out[8 .. 13]],
              [1, 2, 2, 1, 1, ''],
              'literal s/// returns exact counts and "" on 0 matches');
    is(length($lit_out[13]), 0, 's/// 0-match scalar return is empty string ""');

    # Char-class s/// with +, ^, $, \A, \z, OPpTRUEBOOL, and foreach $_
    $c0 = compiled_count();
    my (@cc_out, $trimmed_hits);
    for my $iter (1 .. 60) {
        my @a = ("  hello\t\tworld  ", "\tfoo   bar\n", "no_ws", "a123b45c");
        $trimmed_hits = 0;
        for (@a) {
            if (s/^\s+//) { $trimmed_hits++; }
            if (s/\s+$//) { $trimmed_hits++; }
            s/[ \t]+/ /g;
        }
        my @b = ('abc--123!!xyz', '  keep  ');
        for my $s (@b) {
            $s =~ s/[^a-z0-9]+/-/g;
        }
        @cc_out = (@a, @b) if $iter == 60;
    }
    ok(compiled_count() > $c0, 'char-class OP_SUBST loop compiled');
    is_deeply(\@cc_out,
              ['hello world', 'foo bar', 'no_ws', 'a123b45c', 'abc-123-xyz', '-keep-'],
              'char-class s/// (+, ^, $, foreach $_) matches Perl 5.44');
    is($trimmed_hits, 4, 'OPpTRUEBOOL on s/^\s+// and s/\s+$// counts exact matches');

    # Stacked $h{$k} =~ s///g
    $c0 = compiled_count();
    my %sh;
    for my $iter (1 .. 60) {
        %sh = (p => 'a~1b~1c', q => 'plain');
        for my $k ('p', 'q') {
            $sh{$k} =~ s/~1/\//g;
        }
    }
    ok(compiled_count() > $c0, 'stacked $h{$k} =~ s///g compiled');
    is_deeply(\%sh, { p => 'a/b/c', q => 'plain' }, 'stacked $h{$k} =~ s///g updates hash values');

    # 0-match preserves dualvar numeric value
    my $dv_num = 0;
    for my $iter (1 .. 60) {
        my @dv = (dualvar(42, '123'));
        for my $s (@dv) {
            $s =~ s/foo/bar/g;
        }
        $dv_num = $dv[0] + 0 if $iter == 60;
    }
    is($dv_num, 42, 's/// with 0 matches preserves dualvar IV');

    # PL_curpm / $& semantics: loop scopes PL_curpm, mid-deopt sees updated $&,
    # 0-match preserves prior $&, nested block restores outer PL_curpm
    my ($m_after_fail, $m_inside_hit, $m_after_loop, $m_after_block);
    for my $iter (1 .. 60) {
        my $seed = 'alpha';
        $seed =~ /ph/;
        my @nomatch = ('xyz');
        for my $s (@nomatch) {
            $s =~ s/qqq/zzz/g;
        }
        $m_after_fail = $&;

        my @match = ('xxyyxxx', ($iter == 60 ? "force_deopt_\x{00e9}" : 'a'));
        for my $s (@match) {
            if ($s =~ s/x+/Z/g) {
                if ($s =~ /force_deopt/) { }
            }
            $m_inside_hit = $& if $iter == 60 && $s eq 'ZyyZ';
        }
        $m_after_loop = $&;

        my @nested = ('hello');
        for my $s (@nested) {
            {
                my $tmp = $s;
                $tmp =~ s/ll/LL/;
            }
        }
        $m_after_block = $&;
    }
    is($m_after_fail, 'ph', '0-match s/// leaves prior $& untouched');
    is($m_inside_hit, 'xxx', 's///g updates $& to last match in original string');
    is($m_after_loop, 'ph', 'loop exit restores enclosing PL_curpm like stock Perl');
    is($m_after_block, 'ph', 'nested block inside loop restores outer PL_curpm');

    # Edge-case deopts: $ before \n when \n not in class, UTF-8, high byte with \w, readonly
    my ($nl_doll, $nl_z);
    for my $iter (1 .. 60) {
        my @a = ($iter < 55) ? ('abc   ') : ("abc   \n");
        for my $s (@a) {
            $s =~ s/[ \t]+$//;
        }
        $nl_doll = $a[0];

        my @b = ($iter < 55) ? ('abc   ') : ("abc   \n");
        for my $s (@b) {
            $s =~ s/[ \t]+\z//;
        }
        $nl_z = $b[0];
    }
    is($nl_doll, "abc\n", 's/[ \t]+$// deopts cleanly before trailing newline');
    is($nl_z, "abc   \n", 's/[ \t]+\z// does not match before trailing newline');

    my $utf8_s;
    for my $iter (1 .. 60) {
        my @u = ($iter < 55) ? ('  abc  ') : ("  caf\x{00e9}  ");
        for my $s (@u) {
            $s =~ s/^\s+//;
            $s =~ s/\s+$//;
        }
        $utf8_s = $u[0];
    }
    is($utf8_s, "caf\x{00e9}", 's/// cleanly deopts on UTF-8 SV');

    my $ro_s_err = '';
    eval {
        for my $iter (1 .. 60) {
            my @u = ('no_match_here');
            Internals::SvREADONLY($u[0], 1) if $iter == 58;
            for my $s (@u) {
                $s =~ s/zzz/yyy/;
            }
        }
    };
    $ro_s_err = $@;
    like($ro_s_err, qr/Modification of a read-only value/,
         'in-place s/// croaks on readonly SV even when pattern would not match');

    # Tied scalar deopt safety
    {
        package M10::TiedScalar;
        sub TIESCALAR { my ($c, $v) = @_; bless { v => $v, f => 0, s => 0 }, $c }
        sub FETCH     { $_[0]->{f}++; $_[0]->{v} }
        sub STORE     { $_[0]->{s}++; $_[0]->{v} = $_[1] }
    }
    my $ts;
    my $obj = tie $ts, 'M10::TiedScalar', '  Foo_Bar  ';
    for my $iter (1 .. 60) {
        my @arr = ($iter < 55) ? ('  plain  ') : ();
        if ($iter >= 55) {
            for my $s ($ts) {
                $s =~ s/^\s+//;
                $s =~ tr/A-Z_/a-z-/;
            }
        }
    }
    is($ts, 'foo-bar  ', 'tied scalar works cleanly with s/// and tr///');
    ok($obj->{f} > 0 && $obj->{s} > 0, 'tied scalar FETCH and STORE were invoked');
}

# ---------------------------------------------------------------------------
# 4. OP_SUBST in sub-JIT (Mojo::JSON::Pointer, trim, collapse, boolean)
# ---------------------------------------------------------------------------
{
    sub m10_unesc_ptr   { my $s = shift; $s =~ s/~1/\//g; $s =~ s/~0/~/g; return $s; }
    sub m10_unesc_ptr_r { return ($_[0] =~ s/~1/\//gr) =~ s/~0/~/gr; }
    sub m10_trim        { my $s = shift; $s =~ s/^\s+//; $s =~ s/\s+$//; return $s; }
    sub m10_collapse    { my $s = shift; $s =~ s/[ \t]+/ /g; return $s; }
    sub m10_has_lead_ws { my $s = shift; return 1 if $s =~ s/^\s+//; return 0; }

    my $c0 = compiled_count();
    my $orig = 'a~1b~0c';
    my ($u1, $u2, $t1, $c1, $b1, $b0);
    for (1 .. 60) {
        $u1 = m10_unesc_ptr($orig);
        $u2 = m10_unesc_ptr_r($orig);
        $t1 = m10_trim("  hello world \t\n");
        $c1 = m10_collapse("x   y\t\tz");
        $b1 = m10_has_lead_ws("   lead");
        $b0 = m10_has_lead_ws("nolead");
    }
    cmp_ok(compiled_count() - $c0, '>=', 5, 'all 5 OP_SUBST subs compiled');
    is($u1, 'a/b~c', 'sub-JIT chained lexical s///g unescapes JSON Pointer');
    is($orig, 'a~1b~0c', 'sub-JIT lexical s///g does not mutate caller arg');
    is($u2, 'a/b~c', 'sub-JIT chained s///gr works');
    is($t1, 'hello world', 'sub-JIT trim s/^\s+//; s/\s+$// works');
    is($c1, 'x y z', 'sub-JIT s/[ \t]+/ /g works');
    is($b1, 1, 'sub-JIT boolean s/^\s+// returns 1 on match');
    is($b0, 0, 'sub-JIT boolean s/^\s+// returns 0 on non-match');
    is(m10_unesc_ptr('literal~1readonly~0'), 'literal/readonly~',
       'sub-JIT lexical s///g works on readonly constant arg');
    is(m10_trim("  caf\x{00e9}  "), "caf\x{00e9}",
       'sub-JIT trim bails cleanly on UTF-8 arg');
}

done_testing;
