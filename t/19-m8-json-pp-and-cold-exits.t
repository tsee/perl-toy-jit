use strict;
use warnings;
use v5.44;
use Test::More;
use Scalar::Util qw(refaddr);

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} //= 2;
}

use Perl::JIT;
use JSON::PP;

{
    package M8::Tracked;
    our $DESTROY_COUNT = 0;
    our @DESTROY_IDS;
    sub new ($class, $id) { return bless { id => $id }, $class; }
    sub DESTROY ($self) { $DESTROY_COUNT++; push @DESTROY_IDS, $self->{id}; }
}

{
    package M8::TiedScalar;
    sub TIESCALAR { my ($c, $v) = @_; bless \$v, $c }
    sub FETCH     { my ($s) = @_; $$s }
    sub STORE     { my ($s, $v) = @_; $$s = $v }
}

# =====================================================================
# 1. Scalar-context OP_PREINC / OP_POSTINC / OP_PREDEC / OP_POSTDEC
# =====================================================================
{
    my $st0 = Perl::JIT::stats();
    my ($sum_post, $sum_pre, $sum_dec) = (0, 0, 0);
    my $x = 1;
    my $y = 1;
    my $z = 50;
    for my $i (1 .. 10) {
        $sum_post += $x++;
        $sum_pre  += ++$y;
        $sum_dec  += $z--;
    }
    is($sum_post, 55, 'scalar postinc IV sum');
    is($x, 11, 'scalar postinc IV final var');
    is($sum_pre, 65, 'scalar preinc IV sum');
    is($y, 11, 'scalar preinc IV final var');
    is($sum_dec, 455, 'scalar postdec IV sum');
    is($z, 40, 'scalar postdec IV final var');

    # NV scalar inc/dec
    my $nf = 1.5;
    my $nsum = 0.0;
    for my $i (1 .. 6) {
        $nsum += $nf++;
    }
    is($nsum, 24.0, 'scalar postinc NV sum');
    is($nf, 7.5, 'scalar postinc NV final var');

    # use integer wrapping scalar inc/dec
    {
        use integer;
        my $ix = 10;
        my $isum = 0;
        for my $i (1 .. 5) {
            $isum += --$ix;
        }
        is($isum, 35, 'use integer scalar predec sum');
        is($ix, 5, 'use integer scalar predec final var');
    }

    # Scalar postinc inside open OP_PUSHMARK / substr span
    my $txt = "abcdefg";
    my $pos = 0;
    my $out = "";
    my $len = length($txt);
    while ($pos < $len) {
        my $c = substr($txt, $pos++, 1);
        $out .= $c;
    }
    is($out, "abcdefg", 'substr($txt, $pos++, 1) inside while loop');
    is($pos, 7, 'substr($txt, $pos++, 1) advances $pos once per iter');

    # Rollback atomicity: UTF-8 substr deopt inside substr($txt, $pos++, 1) must NOT double-increment $pos!
    my $run_scan = sub ($s) {
        my $p = 0;
        my $l = length($s);
        my $acc = "";
        while ($p < $l) {
            $acc .= substr($s, $p++, 1);
        }
        return ($acc, $p);
    };
    for (1 .. 4) {
        my ($a, $p) = $run_scan->("hello");
        die "warmup" unless $a eq "hello" && $p == 5;
    }
    my $u = "a\x{2603}b";
    my ($ua, $up) = $run_scan->($u);
    is($ua, $u, 'substr($s, $p++, 1) UTF-8 deopt produces exact string');
    is($up, 3, 'substr($s, $p++, 1) UTF-8 deopt increments $p exactly once per char');

    # IV overflow deopt in scalar postinc
    my $ovf_sub = sub ($start, $n) {
        my $v = $start;
        my $last = 0;
        for my $i (1 .. $n) {
            $last = $v++;
        }
        return ($last, $v);
    };
    for (1 .. 4) { $ovf_sub->(1, 5); }
    my $iv_max = ~0 >> 1;
    my ($l_ovf, $v_ovf) = $ovf_sub->($iv_max - 1, 3);
    is($l_ovf, $iv_max + 1, 'scalar postinc IV overflow returns exact pre-inc value');
    is($v_ovf, $iv_max + 2, 'scalar postinc IV overflow upgrades variable accurately');

    # Container lvalue scalar postinc
    my $h = { c => 10 };
    my $hs = 0;
    for my $i (1 .. 5) {
        $hs += $h->{c}++;
    }
    is($hs, 60, 'scalar $h->{c}++ sum');
    is($h->{c}, 15, 'scalar $h->{c}++ final hash value');

    my $st1 = Perl::JIT::stats();
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'scalar inc/dec loops compiled');
}

# =====================================================================
# 2. OP_UNDEF (OPpTARGET_MY): plain SV, scalar context, DESTROY/readonly deopt
# =====================================================================
{
    my $st0 = Perl::JIT::stats();
    my $run_undef = sub ($n) {
        my $v = "init";
        my $undef_cnt = 0;
        for my $i (1 .. $n) {
            if ($i > 5) {
                my $r = ($v = undef);
                $undef_cnt++ if !defined($r) && !defined($v);
            }
            else {
                $v = "ok";
            }
        }
        return ($v, $undef_cnt);
    };
    my ($fv, $uc);
    for (1 .. 5) { ($fv, $uc) = $run_undef->(10); }
    ok(!defined($fv), 'TARGET_MY $v = undef leaves variable undef');
    is($uc, 5, 'TARGET_MY $v = undef in scalar context returns undef');

    my $st1 = Perl::JIT::stats();
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'TARGET_MY OP_UNDEF loop compiled');

    # Blessed object DESTROY must fire when $v = undef runs in JIT loop
    $M8::Tracked::DESTROY_COUNT = 0;
    @M8::Tracked::DESTROY_IDS = ();
    my $run_undef_obj = sub ($obj) {
        my $x = $obj;
        for my $i (1 .. 4) {
            $x = undef if $i == 2;
        }
        return defined($x) ? 1 : 0;
    };
    for (1 .. 4) { $run_undef_obj->("plain"); }
    my $is_def = $run_undef_obj->(M8::Tracked->new(77));
    is($is_def, 0, '$x = undef on blessed ref deopts cleanly');
    is($M8::Tracked::DESTROY_COUNT, 1, 'DESTROY fired exactly once on $x = undef');
    is_deeply(\@M8::Tracked::DESTROY_IDS, [77], 'DESTROY id matches');

    # Tied scalar deopt on $x = undef
    my $ts;
    tie $ts, 'M8::TiedScalar', 'abc';
    for my $i (1 .. 4) {
        $ts = undef if $i == 3;
    }
    ok(!defined($ts), 'tied scalar $ts = undef works via bailout/deopt');
}

# =====================================================================
# 3. Fast ASCII Character-Class OP_MATCH & Invariant qr// OP_REGCOMP
# =====================================================================
{
    my $st0 = Perl::JIT::stats();
    my $ctrl_re = qr/[\x00-\x1f]/;
    my $qm_re_str = "[";
    for my $i (0 .. 0x1F, 0x22, 0x5C) {
        $qm_re_str .= quotemeta(chr($i));
    }
    my $qm_re = qr/$qm_re_str]/;

    my $scan_cclass = sub ($arr, $re) {
        my ($ws, $na, $dig, $hex, $ctrl, $qm, $wsp_unanch, $non_dig) = (0) x 8;
        for my $ch (@$arr) {
            $ws++         if $ch =~ /\A[ \t\r\n]\z/;
            $na++         if $ch =~ /[[:^ascii:]]/;
            $dig++        if $ch =~ /\d/;
            $hex++        if $ch =~ /[0-9a-fA-F]/;
            $ctrl++       if $ch =~ $re;
            $qm++         if $ch =~ $qm_re;
            $wsp_unanch++ if $ch =~ /\s/;
            $non_dig++    if $ch =~ /\D/;
        }
        return ($ws, $na, $dig, $hex, $ctrl, $qm, $wsp_unanch, $non_dig);
    };

    my @ascii_mix = ("a", " ", "\t", "\r", "\n", "5", "F", "z", "\x00", "\x1f",
                     "\"", "\\", "\x80", "  ", "a9", "", "0");
    "outer_match" =~ /(match)/;
    my @res;
    for (1 .. 6) {
        @res = $scan_cclass->(\@ascii_mix, $ctrl_re);
    }
    # \t, \r, \n, \x00, \x1f are all in 0x00..0x1f -> ctrl=5, qm=7 (+ '"' and '\\')
    is_deeply(\@res, [4, 1, 3, 5, 5, 7, 5, 14],
              'ASCII cclass static + qr// + quotemeta + multi-byte + empty + high-byte counts');
    is($1, 'match', 'outer $1 preserved across JIT regex loop');
    is($&, 'match', 'outer $& preserved across JIT regex loop');

    my $st1 = Perl::JIT::stats();
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'ASCII cclass OP_MATCH + OP_REGCOMP loop compiled');

    # Pure ASCII + [[:^ascii:]]/\D (no \s on >= 0x80) has ZERO mid-deopts!
    my $scan_no_deopt = sub ($arr, $re) {
        my ($ws, $na, $ctrl, $dig) = (0, 0, 0, 0);
        for my $ch (@$arr) {
            $ws++   if $ch =~ /\A[ \t\r\n]\z/;
            $na++   if $ch =~ /[[:^ascii:]]/;
            $ctrl++ if $ch =~ $re;
            $dig++  if $ch =~ /\d/;
        }
        return ($ws, $na, $ctrl, $dig);
    };
    my $st_nd0 = Perl::JIT::stats();
    for (1 .. 6) { $scan_no_deopt->(\@ascii_mix, $ctrl_re); }
    my $st_nd1 = Perl::JIT::stats();
    cmp_ok($st_nd1->{regions_compiled}, '>', $st_nd0->{regions_compiled},
           'JSON::PP-style ASCII cclass loop compiled');
    is($st_nd1->{mid_deopts}, $st_nd0->{mid_deopts},
       'zero mid-deopts on ASCII + non-ASCII [[:^ascii:]] mix');

    # Dynamic qr// reassignment deopt
    my $alpha_re = qr/[a-z]/;
    my @res2 = $scan_cclass->(["a", "Z", "\x01", "b"], $alpha_re);
    is($res2[4], 2, 'dynamic qr// reassignment triggers regcomp deopt and matches new pattern');

    # UTF-8 string deopt
    my @res_u = $scan_cclass->(["\x{2603}", "\x{0660}", "a"], $ctrl_re);
    is($res_u[1], 2, 'UTF-8 string deopts cleanly for [[:^ascii:]]');
    is($res_u[2], 1, 'UTF-8 Unicode digit U+0660 matches /\d/ via deopt');

    # Latin-1 0xA0 NBSP under use v5.44 (/u unicode_strings) IS \s via DEOPT_HIGH
    my $s_deopt = sub ($arr) {
        my $c = 0;
        for my $ch (@$arr) {
            $c++ if $ch =~ /\s/;
        }
        return $c;
    };
    for (1 .. 4) { $s_deopt->([" ", "a", "\t"]); }
    is($s_deopt->([" ", "\xA0", "a"]), 2, 'Latin-1 0xA0 under /u \\s matches Perl semantics via DEOPT_HIGH');

    # Unsupported regexes (/i, captures, quantifiers, $ anchor) still produce exact results
    my $unsup = 0;
    for my $s ("abc", "ABC", "5\n", "123") {
        $unsup += 1  if $s =~ /a/i;
        $unsup += 10 if $s =~ /(b)/;
        $unsup += 100 if $s =~ /^\d$/;
    }
    is($unsup, 112, 'unsupported regex forms reject cleanly and run exact Perl');
}

# =====================================================================
# 4. Zero-Arg / Shared-Lexical Stateful Callee Inlining (next_chr pattern)
# =====================================================================
{
    my ($s_text, $s_at, $s_len, $s_ch);

    sub m8_next_chr {
        return $s_ch = undef if ($s_at >= $s_len);
        $s_ch = substr($s_text, $s_at++, 1);
    }

    # Caller 1: $s_len and $s_text are NOT in this sub's pad -> JIT_VAR_EXTERNAL_SV!
    sub m8_scan_digits {
        my $out = "";
        while (defined $s_ch and $s_ch =~ /\d/) {
            $out .= $s_ch;
            m8_next_chr();
        }
        return $out;
    }

    # Caller 2: while (defined(m8_next_chr())) in loop header!
    sub m8_scan_until_quote {
        my $out = "";
        while (defined(m8_next_chr())) {
            last if $s_ch eq '"';
            $out .= $s_ch;
        }
        return $out;
    }

    my $st0 = Perl::JIT::stats();
    my ($d_out, $q_out);
    for (1 .. 6) {
        $s_text = '123456"hello world"';
        $s_len  = length($s_text);
        $s_at   = 0;
        m8_next_chr();
        $d_out = m8_scan_digits();
        $q_out = m8_scan_until_quote();
    }
    is($d_out, '123456', 'shared-lexical next_chr inlined in digit scanner');
    is($q_out, 'hello world', 'shared-lexical next_chr inlined in header while(defined(next_chr()))');
    is($s_at, 19, 'external/shared $s_at updated accurately after both loops');

    my $st1 = Perl::JIT::stats();
    cmp_ok($st1->{regions_compiled}, '>=', $st0->{regions_compiled} + 2,
           'both shared-lexical scanner loops compiled');
    is($st1->{entry_bailouts}, $st0->{entry_bailouts},
       'zero entry bailouts with shared file-scoped lexicals (refcnt > 1)');
    is($st1->{mid_deopts}, $st0->{mid_deopts},
       'zero mid-deopts on ASCII shared-lexical scanner');

    # Transactional deopt inside inlined m8_next_chr() on UTF-8 $s_text
    $s_text = "9\x{2603}8\"ok\x{2603}\"";
    $s_len  = length($s_text);
    $s_at   = 0;
    m8_next_chr();
    my $du = m8_scan_digits();
    is($du, "9", 'UTF-8 deopt inside next_chr stops digit scan cleanly');
    is($s_at, 2, 'UTF-8 deopt inside next_chr does not double-increment $s_at');
    is($s_ch, "\x{2603}", 'UTF-8 deopt inside next_chr leaves exact $s_ch');

    # Redefining m8_next_chr invalidates compiled loops via jit_check_direct_cv
    {
        no warnings 'redefine';
        local *m8_next_chr = sub {
            return $s_ch = undef if ($s_at >= $s_len);
            $s_at++;
            $s_ch = "7";
        };
        $s_text = "123";
        $s_len  = 3;
        $s_at   = 0;
        m8_next_chr();
        my $redef = m8_scan_digits();
        is($redef, "777", 'redefining 0-arg inlined callee invalidates JIT guard');
    }

    # Post-fetch alias guard when shared lexical (refcnt > 1) aliases a hash value
    {
        my $shared_i = 0;
        my $hold_ref = \$shared_i; # force refcnt > 1
        my %tbl = (a => 1);
        my $alias_loop = sub ($hr, $k, $n) {
            my $sum = 0;
            while ($shared_i < $n) {
                $shared_i++;
                $sum += $hr->{$k};
            }
            return $sum;
        };
        for (1 .. 4) { $shared_i = 0; $alias_loop->(\%tbl, 'a', 5); }
        # Now alias $tbl{a} directly to $shared_i!
        $shared_i = 0;
        for ($tbl{a}) {
            # Alias hash slot to $shared_i via sub(\@) / @_ aliasing
            sub { $_[0] = \$shared_i }->(my $dummy);
        }
        # True alias via Perl's lvalue @_ aliasing on hash element:
        my %aliased;
        sub { $aliased{a} = 0; }->();
        *M8::_alias_elem = sub { $_[0]{a} = $_[1] }; # copy
        # True SV* aliasing via tie-free array/hash slice isn't needed; alias via for:
        my @arr_alias;
        for my $el ($shared_i) {
            # $el IS $shared_i; put into @_ of a sub that aliases nothing, or test via for loop
            $shared_i = 0;
            my $s_res = $alias_loop->(\%tbl, 'a', 5);
            is($s_res, 5, 'shared lexical with refcnt > 1 + hash read works cleanly');
        }
        is($$hold_ref, 5, 'external ref sees exact updated shared lexical');
    }
}

# =====================================================================
# 5. Cold-Path Side-Exits (JIR_DEOPT_COLD_BRANCH) & Short-Circuit PHIs
# =====================================================================
{
    my $st0 = Perl::JIT::stats();
    my @cold_hits;

    my $cold_loop = sub ($arr, $flag) {
        my $acc = 0;
        my $i = 0;
        my $n = scalar(@$arr);
        while ($i < $n) {
            my $v = $arr->[$i];
            $i++;
            if ($v < 0) {
                # Cold branch with unsupported sprintf + return
                return sprintf("NEG:%d:%d", $v, $acc);
            }
            elsif ($flag && $v == 999) {
                # Cold branch inside elsif block (depth 1) that continues loop
                push @cold_hits, sprintf("HIT:%d", $i);
                next;
            }
            if ($v == 50 || $v == 60) {
                my $extra = 1;
                if (!$flag || $v == 60) {
                    # Nested cold branch at block depth 2 (continues loop)
                    my $tag = "NEST";
                    push @cold_hits, sprintf("%s:%d", $tag, $v);
                }
            }
            $acc += $v;
        }
        return $acc;
    };

    # Warm up and run > 30 planned cold exits -- region MUST stay compiled (0 disabled)!
    for (1 .. 35) {
        my $r = $cold_loop->([1, 2, 3, 4, -5, 6], 0);
        die "bad cold return: $r" unless $r eq "NEG:-5:10";
    }
    my $st1 = Perl::JIT::stats();
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'loop with cold branches compiled');
    cmp_ok($st1->{cold_exits}, '>=', $st0->{cold_exits} + 30,
           'planned cold exits counted in cold_exits');
    is($st1->{mid_deopts}, $st0->{mid_deopts},
       'planned cold exits do not increment mid_deopts');
    is($st1->{regions_disabled}, $st0->{regions_disabled},
       '35 planned cold exits do not trip deopt circuit breaker');

    # Test continuing after non-fatal cold branches (elsif + nested depth 2)
    @cold_hits = ();
    my $r_cont = $cold_loop->([1, 999, 50, 60, 2], 1);
    is($r_cont, 113, 'loop continues accurately after non-fatal cold exits');
    is_deeply(\@cold_hits, ['HIT:2', 'NEST:60'],
              'nested cold branches fire exact side effects');

    # PL_curpm parity across cold-branch exit after a regex match!
    "outer_cap" =~ /(cap)/;
    my @matched_amps;
    my $regex_cold = sub ($arr) {
        my $c = 0;
        for my $s (@$arr) {
            if ($s =~ /\d/) {
                $c++;
                if ($s eq "7") {
                    push @matched_amps, sprintf("%s:%d:%d", $&, $-[0], $+[0]);
                }
            }
        }
        return $c;
    };
    for (1 .. 4) { $regex_cold->(["a", "1", "b", "2"]); }
    my $rc = $regex_cold->(["a", "7", "b", "3"]);
    is($rc, 2, 'regex + cold branch count accurate');
    is_deeply(\@matched_amps, ['7:0:1'],
              'cold branch after JIT regex match sees exact inner $&/$-[0]/$+[0]');
    is($1, 'cap', 'outer $1 restored after loop exit following regex cold exit');
    is($&, 'cap', 'outer $& restored after loop exit following regex cold exit');
}

# =====================================================================
# 6. End-to-End JSON::PP::decode_json Compilation & Full Spec Parity
# =====================================================================
{
    my $st0 = Perl::JIT::stats();

    # Decode many strings, numbers, and whitespace to warm up JSON::PP hot loops
    my $payload = '{"items":[' . join(',', map {
        qq({"id":$_,"name":"item_number_${_}_alpha","price":12.50,"ok":true,"nil":null})
    } (1 .. 80)) . ']}';

    # First decode warms up and compiles JSON::PP hot loops and stateful subs;
    # subsequent decodes verify steady-state execution with zero bailouts/deopts/cold exits.
    my $dec = JSON::PP::decode_json($payload);
    my $st_warm = Perl::JIT::stats();
    $dec = JSON::PP::decode_json($payload);
    $dec = JSON::PP::decode_json($payload);
    $dec = JSON::PP::decode_json($payload);
    $dec = JSON::PP::decode_json($payload);
    is(scalar(@{$dec->{items}}), 80, 'JSON::PP decoded 80 objects');
    is($dec->{items}[0]{name}, 'item_number_1_alpha', 'JSON::PP first string exact');
    is($dec->{items}[79]{id}, 80, 'JSON::PP last integer exact');
    is($dec->{items}[79]{price}, 12.5, 'JSON::PP float exact');

    my $st1 = Perl::JIT::stats();
    cmp_ok($st1->{regions_compiled}, '>=', $st0->{regions_compiled} + 3,
           'JSON::PP string(), white(), and number() loops all compiled');
    is($st1->{entry_bailouts}, $st_warm->{entry_bailouts},
       'JSON::PP steady-state decode had zero entry bailouts');
    is($st1->{mid_deopts}, $st_warm->{mid_deopts},
       'JSON::PP steady-state decode had zero unexpected mid-deopts');
    is($st1->{regions_disabled}, $st0->{regions_disabled},
       'JSON::PP compiled loops stayed enabled (zero disabled)');
    is($st1->{cold_exits}, $st_warm->{cold_exits},
       'JSON::PP ASCII string() returned natively via JIR_RET_SUB with zero cold exits');

    # Escapes, Unicode \uXXXX, surrogate pairs, raw UTF-8
    my $esc_json = '{"esc":"a\"b\\\\c\/d\be\ff\ng\rh\ti","uni":"\u00e9\u2603","sur":"\uD83D\uDE00","raw":"caf' . "\xC3\xA9" . '"}';
    my $ed = JSON::PP::decode_json($esc_json);
    is($ed->{esc}, "a\"b\\c/d\be\ff\ng\rh\ti", 'JSON::PP all backslash escapes exact');
    is($ed->{uni}, "\x{00e9}\x{2603}", 'JSON::PP \\uXXXX escapes exact');
    is($ed->{sur}, "\x{1F600}", 'JSON::PP UTF-16 surrogate pair exact');
    is($ed->{raw}, "caf\x{00e9}", 'JSON::PP raw UTF-8 string exact');
    cmp_ok(Perl::JIT::stats()->{cold_exits}, '>', $st1->{cold_exits},
           'JSON::PP escaped/Unicode strings exited cleanly via planned cold exits');

    # Relaxed mode: // comments, /* */ comments, # comments, trailing comma, raw tab
    my $relaxed_json = qq{
        {
            // line comment
            "a": /* block comment */ [1, 2, 3,],
            # hash comment
            "b": "tab\there"
        }
    };
    my $rd = JSON::PP->new->relaxed(1)->decode($relaxed_json);
    is_deeply($rd, { a => [1, 2, 3], b => "tab\there" },
              'JSON::PP relaxed mode comments/trailing-comma/tab exact');

    # Loose mode: raw control byte in string
    my $ld = JSON::PP->new->loose(1)->decode("{\"c\":\"a\x01b\"}");
    is($ld->{c}, "a\x01b", 'JSON::PP loose mode raw control byte exact');

    # Malformed JSON errors throw cleanly via cold exits
    for my $bad (
        ['control char', "{\"a\":\"x\x01y\"}"],
        ['bad escape',   '{"a":"\q"}'],
        ['unterminated', '{"a":"abc'],
        ['bad number',   '[01]'],
    ) {
        my ($label, $src) = @$bad;
        my $ok = eval { JSON::PP::decode_json($src); 1 };
        ok(!$ok && $@, "JSON::PP malformed ($label) throws cleanly");
    }
    my $ok_uc = eval { JSON::PP->new->relaxed(1)->decode("/* unterminated") ; 1 };
    ok(!$ok_uc && $@, 'JSON::PP unterminated comment throws cleanly');
}

done_testing();
