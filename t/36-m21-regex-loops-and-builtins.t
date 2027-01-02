use v5.44;
use strict;
use warnings;
use Test::More;
use Perl::JIT;

# =========================================================================
# M21: Tokenizer & Regex-Loop Compilation
#   - JIR_SV_MATCH_GENERAL: static & qr// regexes, m/\G.../gc, void match
#   - JIR_SV_POS_GET / JIR_SV_POS_SET: pos($s), pos($s) = $v, undef, UTF-8
#   - JIR_RX_CAPTURE: $1..$99, $&, $`, $', $+, $1 // $2, PL_curpm scoping
#   - JIR_SV_JOIN / JIR_SV_SPRINTF: scalar + @array expansion, format guards
# =========================================================================

package M21::TiedScalar {
    sub TIESCALAR ($class, $v) { bless \$v, $class }
    sub FETCH     ($self)      { $$self }
    sub STORE     ($self, $v)  { $$self = $v }
}

package M21::OverStr {
    use overload '""' => sub ($self, @) { $self->{s} }, fallback => 1;
    sub new ($class, $s) { bless { s => $s }, $class }
}

# 1. Multi-branch m/\G.../gc tokenizer with $1, $2, pos($s), sprintf, join
{
    my $tokenize = sub ($src) {
        my @out;
        pos($src) = 0;
        my $len = length($src);
        while (pos($src) < $len) {
            if ($src =~ /\G[ \t\n]+/gc) {
                next;
            }
            my $start = pos($src);
            if ($src =~ /\G([A-Za-z_][A-Za-z0-9_]*)/gc) {
                push @out, sprintf("ID:%s@%d", $1, $start);
            }
            elsif ($src =~ /\G([0-9]+)/gc) {
                push @out, sprintf("NUM:%d@%d", $1, $start);
            }
            elsif ($src =~ /\G"([^"]*)"/gc) {
                push @out, sprintf("STR:%s@%d", $1, $start);
            }
            elsif ($src =~ /\G([+\-*\/=();,])/gc) {
                push @out, sprintf("OP:%s@%d", $1, $start);
            }
            else {
                last;
            }
        }
        return join("|", @out);
    };

    my $input = 'foo = 42 + bar("hi", 7);';
    my $want  = 'ID:foo@0|OP:=@4|NUM:42@6|OP:+@9|ID:bar@11|OP:(@14|STR:hi@15|OP:,@19|NUM:7@21|OP:)@22|OP:;@23';

    my $st0 = Perl::JIT::stats();
    my $got;
    for (1 .. 120) {
        $got = $tokenize->($input);
    }
    my $st1 = Perl::JIT::stats();

    is($got, $want, 'm/\\G.../gc tokenizer produces exact token stream');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'tokenizer loop compiled natively');
    is($st1->{mid_deopts}, $st0->{mid_deopts},
       'tokenizer loop ran with zero mid-deopts');
    is($st1->{regions_disabled}, $st0->{regions_disabled},
       'tokenizer loop stayed enabled');
}

# 2. Dynamic qr// regexes in m//gc loop + reassignment to new qr// & plain string
{
    my $scan_qr = sub ($src, $pat) {
        my @items;
        pos($src) = 0;
        while ($src =~ /$pat/gc) {
            push @items, $1;
        }
        return join(",", @items);
    };

    my $rx_word = qr/\G([A-Za-z]+)\s*/;
    my $rx_num  = qr/\G([0-9]+)\s*/;

    my $st0 = Perl::JIT::stats();
    my $r1;
    for (1 .. 120) {
        $r1 = $scan_qr->("alpha beta gamma", $rx_word);
    }
    my $st1 = Perl::JIT::stats();
    is($r1, "alpha,beta,gamma", 'dynamic qr// m//gc loop matches words');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'dynamic qr// loop compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts},
       'dynamic qr// loop had zero mid-deopts');

    is($scan_qr->("10 20 305", $rx_num), "10,20,305",
       'dynamic qr// handles different qr// object cleanly');
    is($scan_qr->("ab cd ef", '\G(\w+)\s*'), "ab,cd,ef",
       'plain string pattern deopts cleanly and matches');
}

# 3. pos($s) rvalue & lvalue: undef, positive, negative clamping, UTF-8, reset
{
    my $pos_ops = sub ($s, $set_to) {
        my @log;
        for (my $i = 0; $i < 3; $i++) {
            if ($i == 0) {
                pos($s) = undef;
                my $p0 = pos($s);
                my $m0 = "UNDEF";
                if (defined($p0)) { $m0 = "DEF:$p0"; }
                push @log, $m0;
                pos($s) = $set_to;
                my $p1 = pos($s);
                my $m1 = "UNDEF";
                if (defined($p1)) { $m1 = "P1:$p1"; }
                push @log, $m1;
            }
            elsif ($i == 1) {
                if ($s =~ /\G(.)/gcs) {
                    push @log, "CH:$1@" . pos($s);
                }
            }
            else {
                pos($s) = -2;
                my $p2 = pos($s);
                push @log, "NEG:$p2";
            }
        }
        return join(";", @log);
    };

    my $st0 = Perl::JIT::stats();
    my $r_ascii;
    for (1 .. 120) {
        $r_ascii = $pos_ops->("abcdef", 2);
    }
    my $st1 = Perl::JIT::stats();
    is($r_ascii, "UNDEF;P1:2;CH:c\@3;NEG:4", 'ASCII pos() get/set/undef/negative exact');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'pos() loop compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'pos() loop zero mid-deopts');

    # Clamp beyond length and below 0
    is($pos_ops->("abc", 99), "UNDEF;P1:3;NEG:1", 'pos() clamps past end of string');
    is($pos_ops->("a", -99),  "UNDEF;P1:0;CH:a\@1;NEG:0", 'pos() clamps negative to 0');

    # UTF-8 multibyte character offsets (pure ASCII source via chr())
    my $u = "a" . chr(0x00E9) . chr(0x2603) . chr(0x1F600) . "z";
    my $r_utf8 = $pos_ops->($u, 2);
    is($r_utf8, "UNDEF;P1:2;CH:" . chr(0x2603) . "\@3;NEG:3",
       'UTF-8 pos() char offsets and m/\\G(.)/gc exact');
}

# 4. Capture variables $1, $2, $&, $`, $', $+, $1 // $2, PL_curpm scoping
{
    my $cap_loop = sub ($arr) {
        my @res;
        for my $s (@$arr) {
            if ($s =~ /(?:([a-z]+)|([0-9]+))/) {
                my $tok = $1 // $2;
                my $m   = $&;
                my $pre = $`;
                my $pst = $';
                my $lst = $+;
                push @res, join(":", $tok, $m, $pre, $pst, $lst);
            }
        }
        return join("/", @res);
    };

    "OUTER_KEEP" =~ /(OUTER_KEEP)/;
    my $st0 = Perl::JIT::stats();
    my $got;
    for (1 .. 120) {
        $got = $cap_loop->(["--abc--", "==99=="]);
    }
    my $st1 = Perl::JIT::stats();
    is($got, "abc:abc:--:--:abc/99:99:==:==:99",
       'captures $1 // $2, $&, $`, $\', $+ exact');
    is($1, "OUTER_KEEP", 'outer $1 preserved after JIT regex loop exit');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'capture loop compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'capture loop zero mid-deopts');

    # Early return $1 inside regex loop must return inner $1 AND restore outer $1!
    my $first_id = sub ($s) {
        pos($s) = 0;
        while ($s =~ /\G\s*([a-z]+)/gc) {
            return $1;
        }
        return "";
    };
    "OUTER_EARLY" =~ /(OUTER_EARLY)/;
    my $fr;
    for (1 .. 40) {
        $fr = $first_id->("   hello world");
    }
    is($fr, "hello", 'early return $1 from JIT regex loop returns captured value');
    is($1, "OUTER_EARLY", 'outer $1 preserved after early return $1 from JIT regex loop');

    # Simple cclass regex /[a-z]/ MUST NOT skip PL_curpm when $& is read in same loop!
    my $cclass_amp = sub ($arr) {
        my @out;
        for my $s (@$arr) {
            if ($s =~ /[a-z]/) {
                push @out, $&;
            }
        }
        return join("", @out);
    };
    my $amp_res;
    for (1 .. 40) {
        $amp_res = $cclass_amp->(["1a2", "3b4", "999", "Z!c"]);
    }
    is($amp_res, "abc", 'cclass regex sets $& properly when capture read present');
}

# 5. Void-context match ($s =~ /\G\s+/gc;) and default $_ match in for (@arr)
{
    my $void_and_def = sub ($arr) {
        my $hits = 0;
        for (@$arr) {
            /\A[a-z]+\z/ and $hits++;
            my $copy = $_;
            pos($copy) = 0;
            $copy =~ /\G[a-z]+/gc;
            my $p = pos($copy);
            if (defined($p) && $p > 0) {
                $hits += $p;
            }
        }
        return $hits;
    };

    my $st0 = Perl::JIT::stats();
    my $h;
    for (1 .. 120) {
        $h = $void_and_def->(["ab", "cde", "123"]);
    }
    my $st1 = Perl::JIT::stats();
    is($h, 2 + 2 + 3, 'void-context match updates pos() and default $_ match works');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'void-context + default $_ match loop compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'void-context match zero mid-deopts');
}

# 6. Regex code block (?{ ... }) with die must never execute unsafely
{
    my $side = 0;
    my $re_code = sub ($s, $boom) {
        my $n = 0;
        pos($s) = 0;
        while ($s =~ /\G([a-z])(?{ $side++; die "rx_boom\n" if $boom })/gc) {
            $n++;
        }
        return $n;
    };

    is($re_code->("abc", 0), 3, 'regex (?{...}) runs normally without boom');
    is($side, 3, 'regex (?{...}) side effects ran exactly 3 times');

    my $err = '';
    eval { $re_code->("abc", 1); 1 } or $err = $@;
    is($err, "rx_boom\n", 'die inside (?{...}) propagates cleanly');

    # Dynamic qr// containing (?{...}) also deopts cleanly
    use re 'eval';
    my $dyn_eval_rx = qr/\G([a-z])(?{ $side += 10; die "dyn_boom\n" if $side > 50 })/;
    my $dyn_eval_loop = sub ($s, $rx) {
        my $c = 0;
        pos($s) = 0;
        while ($s =~ /$rx/gc) {
            $c++;
        }
        return $c;
    };
    my $ok_rx = qr/\G([a-z])/;
    for (1 .. 40) {
        $dyn_eval_loop->("ab", $ok_rx);
    }
    $side = 0;
    is($dyn_eval_loop->("abc", $dyn_eval_rx), 3, 'dynamic qr// (?{...}) deopts cleanly');
    is($side, 30, 'dynamic qr// (?{...}) ran side effects');
    $side = 45;
    $err = '';
    eval { $dyn_eval_loop->("abc", $dyn_eval_rx); 1 } or $err = $@;
    is($err, "dyn_boom\n", 'die inside dynamic qr// (?{...}) propagates cleanly');
}

# 7. join() comprehensive tests: scalars, @arr, 1-arg, UTF-8, uninit, magic
{
    my $join_loop = sub ($n, $arr) {
        my $last = "";
        for (my $i = 0; $i < $n; $i++) {
            my $a = join(",", $i, $i + 0.5, ($i == 1), "x");
            my $b = join(":", "H", @$arr, "T");
            my $c = join("-");
            $last = join("|", $a, $b, $c);
        }
        return $last;
    };

    my $st0 = Perl::JIT::stats();
    my $jr;
    for (1 .. 120) {
        $jr = $join_loop->(5, ["p", "q"]);
    }
    my $st1 = Perl::JIT::stats();
    is($jr, "4,4.5,,x|H:p:q:T|", 'join() mixed I64/F64/BOOL/SV/@arr/1-arg exact');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'join() loop compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'join() loop zero mid-deopts');

    # Direct lexical @arr in join(",", @arr)
    my $join_padav = sub ($n) {
        my @parts = ("one", "two", chr(0x2603));
        my $out = "";
        for (my $i = 0; $i < $n; $i++) {
            $out = join(chr(0x00B7), @parts);
        }
        return $out;
    };
    my $st2 = Perl::JIT::stats();
    my $jp;
    for (1 .. 120) {
        $jp = $join_padav->(5);
    }
    my $st3 = Perl::JIT::stats();
    is($jp, "one" . chr(0x00B7) . "two" . chr(0x00B7) . chr(0x2603),
       'join() with lexical @arr and UTF-8 exact');
    cmp_ok($st3->{regions_compiled}, '>', $st2->{regions_compiled},
           'join(@padav) loop compiled');
    is($st3->{mid_deopts}, $st2->{mid_deopts}, 'join(@padav) zero mid-deopts');

    # Uninit warning + tied/overloaded deopt for join()
    my $join_sv = sub ($items) {
        my $r = "";
        for my $x (@$items) {
            $r = join(",", "k", $x);
        }
        return $r;
    };
    for (1 .. 40) { $join_sv->(["a", "b"]); }
    my @warns;
    {
        local $SIG{__WARN__} = sub { push @warns, $_[0] };
        is($join_sv->([undef]), "k,", 'join() with undef produces exact string');
    }
    ok(scalar(@warns) >= 1 && $warns[0] =~ /uninitialized/,
       'join() with undef preserves uninitialized warning via deopt');

    tie my $ts, 'M21::TiedScalar', 'tied_val';
    is($join_sv->([$ts]), "k,tied_val", 'join() with tied scalar deopts cleanly');
    is($join_sv->([M21::OverStr->new("ov_val")]), "k,ov_val",
       'join() with overloaded object deopts cleanly');
}

# 8. sprintf() comprehensive tests: formats, dynamic fmt, warning/magic deopts
{
    my $fmt_loop = sub ($n, $fmt) {
        my $last = "";
        for (my $i = 0; $i < $n; $i++) {
            my $a = sprintf("%-5s:%04d:%.2f:0x%02x:%%", "k$i", $i * 3, $i + 0.25, $i + 10);
            my $b = sprintf($fmt, $i, "ok");
            $last = "$a|$b";
        }
        return $last;
    };

    my $st0 = Perl::JIT::stats();
    my $sr;
    for (1 .. 120) {
        $sr = $fmt_loop->(5, "[%d=%s]");
    }
    my $st1 = Perl::JIT::stats();
    is($sr, "k4   :0012:4.25:0x0e:%|[4=ok]", 'sprintf() standard formats + dynamic fmt exact');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'sprintf() loop compiled');
    is($st1->{mid_deopts}, $st0->{mid_deopts}, 'sprintf() loop zero mid-deopts');

    # Edge cases: redundant/missing args, %*d, non-numeric warning, magic/overload
    my $fmt_one = sub ($fmt, $vals) {
        my $r = "";
        for my $v (@$vals) {
            $r = sprintf($fmt, $v);
        }
        return $r;
    };
    for (1 .. 40) { $fmt_one->("%03d", [1, 2, 3]); }

    my @warns;
    {
        local $SIG{__WARN__} = sub { push @warns, $_[0] };
        is($fmt_one->("%d", ["notnum"]), "0", 'sprintf(%d, "notnum") matches Perl');
    }
    ok(scalar(@warns) >= 1 && $warns[0] =~ /isn't numeric/,
       'sprintf(%d, "notnum") preserves numeric warning via deopt');

    @warns = ();
    {
        local $SIG{__WARN__} = sub { push @warns, $_[0] };
        is($fmt_one->("no_conv", [42]), "no_conv", 'sprintf redundant arg matches Perl');
    }
    ok(scalar(@warns) >= 1 && $warns[0] =~ /Redundant argument/,
       'sprintf redundant arg preserves warning via deopt');

    tie my $ts2, 'M21::TiedScalar', 77;
    is($fmt_one->("%04d", [$ts2]), "0077", 'sprintf with tied scalar deopts cleanly');
    is($fmt_one->("[%s]", [M21::OverStr->new("ov")]), "[ov]",
       'sprintf with overloaded object deopts cleanly');
}

# 9. Read-only target for pos($s) = 1 deopts cleanly without crash
{
    my $set_pos = sub {
        for my $s (@_) {
            pos($s) = 1;
        }
    };
    my @mut = ("abc", "def");
    for (1 .. 120) { $set_pos->(@mut); }
    my $ro = "immutable";
    Internals::SvREADONLY($ro, 1);
    my $jit_ok = eval { $set_pos->($ro); 1 } ? 1 : 0;
    my $jit_pos = pos($ro);
    my $ro2 = "immutable";
    Internals::SvREADONLY($ro2, 1);
    my $ref_ok = eval { pos($ro2) = 1; 1 } ? 1 : 0;
    my $ref_pos = pos($ro2);
    is($jit_ok,  $ref_ok,  'read-only pos($s) = 1 matches Perl success/failure');
    is($jit_pos, $ref_pos, 'read-only pos($s) = 1 matches Perl pos value');
}

# 10. Regression test (YAML::PP::Render): deopt inside inner if/elsif block
#     (block_depth >= 1) MUST NOT wipe out depth-0 loop-body `my` locals on OP_LEAVE!
{
    my $render_like = sub ($lines, $sep_ref) {
        my $out  = "";
        my $prev = "START";
        for my $i (0 .. $#$lines) {
            my $line = $lines->[$i];
            my $type = $line eq ""
                ? "EMPTY"
                : $line =~ /\A[ \t]/
                    ? "MORE"
                    : "CONTENT";
            if ($prev eq "CONTENT") {
                if ($type eq "CONTENT") {
                    # Force a mid-deopt on UTF-8 / magic inside block_depth >= 1
                    $out .= $$sep_ref;
                }
                else {
                    $out .= "\n";
                }
            }
            $out .= $line;
            $prev = $type;
        }
        return $out;
    };

    my $sp = " ";
    for (1 .. 120) {
        $render_like->(["aa", "bb", " cc"], \$sp);
    }
    my $utf_sep = chr(0x00B7);
    my @warns;
    my $res;
    {
        local $SIG{__WARN__} = sub { push @warns, $_[0] };
        $res = $render_like->(["aa", "bb", "cc", " dd"], \$utf_sep);
    }
    is($res, "aa" . $utf_sep . "bb" . $utf_sep . "cc\n dd",
       'deopt inside inner block preserves depth-0 loop-local $line and $type');
    is(scalar(@warns), 0,
       'zero uninitialized warnings after inner-block deopt');
}

done_testing();
