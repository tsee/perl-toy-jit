use v5.44;
use warnings;
use Test::More;
use Perl::JIT;

BEGIN {
    plan skip_all => 'JIT disabled' unless Perl::JIT::is_enabled();
}

# --- 1. /x whitespace + comments + interpolated qr// + positive lookahead ---
our $WS  = qr/[\x20\x09]/;
our $KEY = qr/[A-Za-z0-9_-]+/;

sub lex_toml_like {
    my ($src) = @_;
    state $re_ws      = qr/\G $WS+ /x;
    state $re_key_set = qr/\G ($KEY) $WS* (?= = ) /x;
    state $re_table   = qr/\G \[ $WS* ($KEY) $WS* \] /x;
    state $re_val     = qr/\G ([0-9]+ (?:\.[0-9]+)?) /x;
    state $re_nl      = qr/\G \x0A /x;

    my @out;
    my $len = length($src);
    pos($src) = 0;
    while ((pos($src) // 0) < $len) {
        if ($src =~ /$re_ws/gc) {
            next;
        }
        elsif ($src =~ /$re_table/gc) {
            push @out, "T:$1";
        }
        elsif ($src =~ /$re_key_set/gc) {
            push @out, "K:$1";
        }
        elsif ($src =~ /\G = /gcx) {
            push @out, "EQ";
        }
        elsif ($src =~ /$re_val/gc) {
            push @out, "V:$1";
        }
        elsif ($src =~ /$re_nl/gc) {
            push @out, "NL";
        }
        else {
            # Comments and escaped literals under /x: \# and \ 
            if ($src =~ /\G \# [^\n]* # skip comment to eol
                        /gcx) {
                push @out, "CMT";
            }
            else {
                last;
            }
        }
    }
    return \@out;
}

{
    my $sample = "[sec_1]\nalpha = 42\nbeta\t= 3.14 # ok\n[ sec-2 ]\ngamma=7\n";
    my $expected = [qw(
        T:sec_1 NL K:alpha EQ V:42 NL K:beta EQ V:3.14 CMT NL
        T:sec-2 NL K:gamma EQ V:7 NL
    )];
    my @results;
    my $st0 = Perl::JIT::stats();
    my $comp0 = $st0->{regions_compiled};
    my $mid0  = $st0->{mid_deopts};

    for (1 .. 80) {
        push @results, lex_toml_like($sample);
    }
    my $res = $results[-1];
    my $st1 = Perl::JIT::stats();
    is_deeply($res, $expected, 'TOML-like lexer with state qr/\G.../x, interpolated $WS, and (?= =)');
    ok($st1->{regions_compiled} > $comp0, 'lex_toml_like loop compiled');
    is($st1->{mid_deopts}, $mid0, 'zero mid-deopts on ASCII /x qr// token scanner');
}

# --- 2. Escaped space (\ ) and hash (\#) literals under /x ---
sub count_space_hash {
    my ($s) = @_;
    my $re = qr/\G \  \# ([a-z]+) /x;
    my @hits;
    my $len = length($s);
    pos($s) = 0;
    while ((pos($s) // 0) < $len) {
        if ($s =~ /$re/gc) {
            push @hits, $1;
        }
        elsif ($s =~ /\G [a-z]+ /gcx) {
            # skip word
        }
        else {
            last;
        }
    }
    return \@hits;
}

{
    my $out;
    for (1 .. 80) {
        $out = count_space_hash("foo #barbaz #qux");
    }
    is_deeply($out, ['barbaz', 'qux'], 'escaped space and hash under /x match verbatim');
}

# --- 3. Backtracking lookahead MUST fall back and match Perl's NFA ---
sub backtrack_lookahead {
    my ($s) = @_;
    state $re_bt = qr/\G ([a-z]+) (?= a ) /x;
    my @out;
    my $len = length($s);
    pos($s) = 0;
    while ((pos($s) // 0) < $len) {
        if ($s =~ /$re_bt/gc) {
            push @out, $1;
            # Consume the 'a' left unconsumed by lookahead
            $s =~ /\G a /gcx;
        }
        else {
            last;
        }
    }
    return \@out;
}

{
    my $out;
    for (1 .. 80) {
        $out = backtrack_lookahead("baaa");
    }
    is_deeply($out, ['baa'], 'overlapping lookahead qr/\G ([a-z]+) (?= a)/x preserves backtracking');
}

# --- 4. Dynamic mutation of $re triggers guard deopt and matches new pattern ---
sub dyn_re_loop {
    my ($s, $re) = @_;
    my @toks;
    my $len = length($s);
    pos($s) = 0;
    while ((pos($s) // 0) < $len) {
        if ($s =~ /$re/gc) {
            push @toks, $1;
        }
        elsif ($s =~ /\G \s+ /gcx) {
            next;
        }
        else {
            last;
        }
    }
    return \@toks;
}

{
    my $re_alpha = qr/\G ([a-z]+) /x;
    my $re_digit = qr/\G ([0-9]+) /x;
    my $r1;
    for (1 .. 80) {
        $r1 = dyn_re_loop("aa bb cc", $re_alpha);
    }
    is_deeply($r1, [qw(aa bb cc)], 'dynamic qr// fast path with $re_alpha');

    my $r2 = dyn_re_loop("11 22 33", $re_digit);
    is_deeply($r2, [qw(11 22 33)], 'swapping $re to $re_digit deopts and matches new pattern');

    # Back to original $re_alpha after swap must still work cleanly
    my $r3 = dyn_re_loop("dd ee", $re_alpha);
    is_deeply($r3, [qw(dd ee)], 'returning to $re_alpha after swap preserves exact $1');
}

# --- 5. UTF-8 fallback and /g without /c pos reset ---
sub utf8_and_reset {
    my ($s) = @_;
    state $re_w = qr/\G (\w+) /x;
    my @toks;
    my $len = length($s);
    pos($s) = 0;
    while ((pos($s) // 0) < $len) {
        if ($s =~ /$re_w/gc) {
            push @toks, $1;
        }
        elsif ($s =~ /\G \s+ /gcx) {
            next;
        }
        else {
            last;
        }
    }
    return \@toks;
}

{
    my $a_res;
    for (1 .. 80) {
        $a_res = utf8_and_reset("hello world");
    }
    is_deeply($a_res, [qw(hello world)], 'ASCII /x \w+ fast path');

    my $u_str = "caf\x{e9} na\x{ef}ve";
    utf8::upgrade($u_str);
    is_deeply(utf8_and_reset($u_str), ["caf\x{e9}", "na\x{ef}ve"],
              'UTF-8 string falls back cleanly with Unicode \w+');
}

# /g without /c resets pos() to undef on mismatch
sub g_no_c_reset {
    my ($s) = @_;
    state $re = qr/\G ([a-z]+) /x;
    my $last_pos = -1;
    for my $i (1 .. 4) {
        if ($s =~ /$re/g) {
            $last_pos = pos($s);
        }
        else {
            $last_pos = defined(pos($s)) ? pos($s) : -99;
        }
    }
    return $last_pos;
}

{
    my $p;
    for (1 .. 80) {
        $p = g_no_c_reset("abc123");
    }
    # iter 1: matches "abc" (pos=3); iter 2: fails at '1' -> pos=undef (-99);
    # iter 3: matches "abc" from 0 (pos=3); iter 4: fails -> pos=undef (-99)
    is($p, -99, '/g without /c resets pos() to undef on mismatch');
}

# Positive cclass lookahead (?= [0-9])
sub cclass_lookahead {
    my ($s) = @_;
    state $re = qr/\G ([a-z]+) (?= [0-9] ) /x;
    my @out;
    my $len = length($s);
    pos($s) = 0;
    while ((pos($s) // 0) < $len) {
        if ($s =~ /$re/gc) {
            push @out, $1;
        }
        elsif ($s =~ /\G [0-9]+ /gcx) {
            next;
        }
        else {
            last;
        }
    }
    return \@out;
}

{
    my $out;
    for (1 .. 80) {
        $out = cclass_lookahead("foo12bar34baz");
    }
    is_deeply($out, ['foo', 'bar'], 'cclass positive lookahead (?= [0-9]) stops before baz');
}

done_testing();
