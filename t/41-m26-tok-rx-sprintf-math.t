use v5.44;
use strict;
use warnings;
use Test::More;
use Perl::JIT;

# =====================================================================
# 1. Fast \G.../gc ASCII token-scanner (JIR_SV_MATCH_TOK) + fast sprintf
# =====================================================================
{
    my $lex = sub ($src) {
        my @toks;
        pos($src) = 0;
        my $len = length($src);
        while (pos($src) < $len) {
            if ($src =~ /\G[ \t\r\n]+/gc) {
                next;
            }
            my $off = pos($src);
            if ($src =~ /\G([A-Za-z_][A-Za-z0-9_]*)/gc) {
                push @toks, sprintf("ID:%s@%d", $1, $off);
            }
            elsif ($src =~ /\G([0-9]+(?:\.[0-9]+)?)/gc) {
                push @toks, sprintf("NUM:%s@%d", $1, $off);
            }
            elsif ($src =~ /\G"([^"]*)"/gc) {
                push @toks, sprintf("STR:%s@%d", $1, $off);
            }
            elsif ($src =~ /\G([+\-*\/=<>!(),;:{}\[\]])/gc) {
                push @toks, sprintf("OP:%s@%d", $1, $off);
            }
            else {
                last;
            }
        }
        return \@toks;
    };

    my $sample = 'let x_1 = 42 + 3.14 * "hello world";';
    my $expected = [
        'ID:let@0', 'ID:x_1@4', 'OP:=@8', 'NUM:42@10', 'OP:+@13',
        'NUM:3.14@15', 'OP:*@20', 'STR:hello world@22', 'OP:;@35',
    ];

    my $st0 = Perl::JIT::stats();
    my $got;
    for (1 .. 60) {
        $got = $lex->($sample);
    }
    my $st_warm = Perl::JIT::stats();
    $got = $lex->($sample);
    my $st1 = Perl::JIT::stats();

    is_deeply($got, $expected, 'JIR_SV_MATCH_TOK full lexer output exact');
    cmp_ok($st1->{regions_compiled}, '>', $st0->{regions_compiled},
           'lexer loop compiled natively');
    is($st1->{entry_bailouts}, $st_warm->{entry_bailouts},
       'lexer steady-state 0 entry bailouts');
    is($st1->{mid_deopts}, $st_warm->{mid_deopts},
       'lexer steady-state 0 mid-deopts');
    is($st1->{cold_exits}, $st_warm->{cold_exits},
       'lexer steady-state 0 cold exits');

    # Unterminated / unmatched char stops cleanly at exact pos
    my $partial = 'abc 12. @bad';
    is_deeply($lex->($partial), ['ID:abc@0', 'NUM:12@4'],
              'optional (?:\\.[0-9]+)? does not consume trailing dot without digits');

    # UTF-8 string falls back cleanly to jit_sv_match_general with 0 mid-deopts
    my $utf8_src = "let \x{e9} = \"caf\x{e9}\" + 9;";
    utf8::upgrade($utf8_src);
    my $st_u0 = Perl::JIT::stats();
    my $u_res = $lex->($utf8_src);
    my $st_u1 = Perl::JIT::stats();
    is_deeply($u_res, ['ID:let@0'], 'UTF-8 target falls back cleanly and stops at non-ASCII');
    is($st_u1->{mid_deopts}, $st_u0->{mid_deopts},
       'UTF-8 fallback inside jit_sv_match_tok_rx incurs 0 mid-deopts');

    # Latin-1 high-byte inside quoted string ("[^"]*" with JIT_CCLASS_NON_ASCII)
    my $lat1 = "\"a\xE9b\" + 7";
    is_deeply($lex->($lat1), ["STR:a\xE9b\@0", 'OP:+@6', 'NUM:7@8'],
              'Latin-1 non-UTF8 high byte matched accurately by [^"]*');
}

# =====================================================================
# 2. /g (non-/c) pos reset, /gc pos preservation, $&/$1/COW safety
# =====================================================================
{
    my $non_c = sub ($s) {
        pos($s) = 0;
        my $cnt = 0;
        for (1 .. 5) {
            if ($s =~ /\G([a-z]+)/g) {
                $cnt++;
            }
            else {
                # Non-/c mismatch must reset pos($s) to undef!
                return [$cnt, pos($s)];
            }
        }
        return [$cnt, pos($s)];
    };

    my $r;
    for (1 .. 60) { $r = $non_c->('abc123'); }
    is($r->[0], 1, 'non-/c \\G.../g matched first token');
    is($r->[1], undef, 'non-/c \\G.../g mismatch reset pos() to undef');

    # Verify $1 and $& survive mutation of target string (COW safety)
    my $cow_check = sub ($s) {
        pos($s) = 0;
        my $cap = '';
        for (1 .. 2) {
            if ($s =~ /\G"([^"]*)"/gc) {
                $cap = $1;
            }
        }
        return $cap;
    };
    my $cap_r;
    for (1 .. 60) {
        my $copy = '"alpha"';
        $cap_r = $cow_check->($copy);
        $copy = 'MUTATED';
    }
    is($cap_r, 'alpha', 'COW saved copy preserves $1 after match');

    # Non-deterministic backtracking regex falls back cleanly to JIR_SV_MATCH_GENERAL
    my $bt_lex = sub ($s) {
        pos($s) = 0;
        my @out;
        while (pos($s) < length($s)) {
            if ($s =~ /\G([a-z]+[a-z])/gc) {
                push @out, $1;
            }
            else {
                last;
            }
        }
        return \@out;
    };
    my $bt_r;
    for (1 .. 60) { $bt_r = $bt_lex->('abcdef'); }
    is_deeply($bt_r, ['abcdef'], 'overlapping [a-z]+[a-z] falls back to general match');
}

# =====================================================================
# 3. Fast sprintf path (%s, %d, %u, %%) and do_sprintf fallback
# =====================================================================
{
    my $fmt_fast = sub ($n) {
        my @out;
        for my $i (0 .. $n) {
            my $neg = -$i;
            push @out, sprintf("k=%s,d=%d,u=%u,p=100%%", "v$i", $neg, $i);
        }
        return \@out;
    };
    my $fmt_slow = sub ($n) {
        my @out;
        for my $i (1 .. $n) {
            push @out, sprintf("%04d:%.2f:%s", $i, $i * 0.5, "caf\x{e9}");
        }
        return \@out;
    };

    my ($rf, $rs);
    for (1 .. 60) {
        $rf = $fmt_fast->(3);
        $rs = $fmt_slow->(2);
    }
    is_deeply($rf, [
        'k=v0,d=0,u=0,p=100%',
        'k=v1,d=-1,u=1,p=100%',
        'k=v2,d=-2,u=2,p=100%',
        'k=v3,d=-3,u=3,p=100%',
    ], 'fast sprintf path formats %s, negative %d, %u, and %% accurately');
    is_deeply($rs, [
        "0001:0.50:caf\x{e9}",
        "0002:1.00:caf\x{e9}",
    ], 'sprintf with width/float/UTF-8 falls back cleanly to do_sprintf');
}

# =====================================================================
# 4. OP_POW (**) and OP_SQRT (sqrt) in map / grep
# =====================================================================
{
    my $map_sq = sub ($arr) {
        my @out = map { $_ ** 2 } @$arr;
        return \@out;
    };
    my $map_cube = sub ($arr) {
        my @out = map { $_ ** 3 } @$arr;
        return \@out;
    };
    my $map_sqrt = sub ($arr) {
        my @out = map { sqrt($_) } @$arr;
        return \@out;
    };
    my $grep_sqrt = sub ($arr) {
        my @out = grep { sqrt($_) > 3.5 } @$arr;
        return \@out;
    };

    my $st0 = Perl::JIT::stats();
    my ($sq, $cb, $sr, $gsr);
    for (1 .. 60) {
        $sq  = $map_sq->([-3, 0, 2, 1.5]);
        $cb  = $map_cube->([2, 3, -2]);
        $sr  = $map_sqrt->([0, 4, 9, 2.25]);
        $gsr = $grep_sqrt->([4, 9, 16, 25]);
    }
    my $st1 = Perl::JIT::stats();

    is_deeply($sq, [9, 0, 4, 2.25], 'map { $_ ** 2 } fast mul path exact');
    is_deeply($cb, [8, 27, -8], 'map { $_ ** 3 } general pow() path exact');
    is_deeply($sr, [0, 2, 3, 1.5], 'map { sqrt($_) } exact');
    is_deeply($gsr, [16, 25], 'grep { sqrt($_) > 3.5 } exact');
    cmp_ok($st1->{regions_compiled}, '>=', $st0->{regions_compiled} + 4,
           'OP_POW and OP_SQRT map/grep sites compiled natively');

    # Negative sqrt must bail out cleanly to Perl croak
    my $ok = eval { $map_sqrt->([4, -1, 9]); 1 };
    is($ok, undef, 'map { sqrt($_) } on negative value croaks cleanly');
    like($@, qr/Can't take sqrt of -1/, 'negative sqrt preserves Perl error message');
}

done_testing();
