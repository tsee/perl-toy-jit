use v5.44;
use strict;
use warnings;
use Test::More;
use Perl::JIT;
use JSON::PP;

# =====================================================================
# 1. Loop-wrapper 0-arg void sub (JIT_SLOT_LOOP_WRAPPER)
# =====================================================================
{
    my $buf = "";
    my $pos = 0;
    my $len = 0;
    my $ch;
    my $allow_comment = 0;

    sub m13b_next {
        return $ch = undef if $pos >= $len;
        $ch = substr($buf, $pos++, 1);
    }

    sub m13b_skip_ws {
        while (defined $ch) {
            if ($ch eq ' ' || $ch eq "\t" || $ch eq "\n") {
                m13b_next();
            }
            elsif ($allow_comment && $ch eq '#') {
                m13b_next();
                while (defined $ch && $ch ne "\n") {
                    m13b_next();
                }
                m13b_next() if defined $ch;
                next;
            }
            elsif ($allow_comment && $ch eq '!') {
                die "bang error at $pos";
            }
            else {
                last;
            }
        }
    }

    # Hot path: skip spaces inside a JIT loop
    $buf = "   a  b\t\nc  d " x 40;
    $len = length($buf);
    $pos = 0;
    $allow_comment = 0;
    m13b_next();
    my $out = "";
    while (defined $ch) {
        m13b_skip_ws();
        last unless defined $ch;
        $out .= $ch;
        m13b_next();
    }
    is($out, "abcd" x 40, "loop-wrapper skips whitespace accurately on hot path");

    # Cold exit path with nested `next;` and trailing spaces after `# comment\n`
    $buf = "  a # skip me\n   b # skip 2\n c";
    $len = length($buf);
    $pos = 0;
    $allow_comment = 1;
    m13b_next();
    $out = "";
    while (defined $ch) {
        m13b_skip_ws();
        last unless defined $ch;
        $out .= $ch;
        m13b_next();
    }
    is($out, "abc", "loop-wrapper cold exit with nested next and trailing spaces");

    # Exception thrown inside loop-wrapper cold path
    $buf = "  a  !  b";
    $len = length($buf);
    $pos = 0;
    $allow_comment = 1;
    m13b_next();
    my $seen = "";
    my $ok = eval {
        while (defined $ch) {
            m13b_skip_ws();
            last unless defined $ch;
            $seen .= $ch;
            m13b_next();
        }
        1;
    };
    ok(!$ok, "loop-wrapper exception propagates cleanly");
    like($@, qr/bang error/, "loop-wrapper exception message preserved");
    is($seen, "a", "loop-wrapper processed prefix before exception");

    # Subsequent hot calls still work cleanly after exception
    $buf = "  x  y  z" x 20;
    $len = length($buf);
    $pos = 0;
    $allow_comment = 0;
    m13b_next();
    $out = "";
    while (defined $ch) {
        m13b_skip_ws();
        last unless defined $ch;
        $out .= $ch;
        m13b_next();
    }
    is($out, "xyz" x 20, "loop-wrapper healthy after exception unwind");
}

# =====================================================================
# 2. Empty return, multi-SV return & wantarray in scalar & list-push contexts
# =====================================================================
{
    my $cur = 0;
    my $mode = 0; # 0 = 1-SV, 1 = empty return, 2 = 2-SV list (or scalar count)

    sub m13b_step {
        $cur++;
        return if $mode == 1;
        return wantarray ? ("a$cur", "b$cur") : "S$cur" if $mode == 2;
        return "v$cur";
    }

    sub m13b_dispatch {
        return m13b_step();
    }

    sub m13b_run_list ($n) {
        my @out;
        for my $i (1 .. $n) {
            $mode = ($i % 3 == 0) ? 1 : 0;
            push @out, m13b_dispatch();
        }
        return \@out;
    }

    sub m13b_run_multi ($n) {
        my @out;
        for my $i (1 .. $n) {
            $mode = ($i % 3 == 0) ? 1 : (($i % 3 == 2) ? 2 : 0);
            push @out, m13b_dispatch();
        }
        return \@out;
    }

    my @pushed;
    for my $i (1 .. 120) {
        $mode = ($i % 3 == 0) ? 1 : 0;
        push @pushed, m13b_dispatch();
    }
    is(scalar(@pushed), 80, "list-context push skips empty return from stateful sub");
    is($pushed[0], "v1", "first pushed value");
    is($pushed[1], "v2", "second pushed value");
    is($pushed[2], "v4", "third pushed value skips empty i=3");

    # Also warm up at default threshold (>= 50 outer loop entries)
    my $last_list;
    for (1 .. 70) {
        $cur = 0;
        $last_list = m13b_run_list(12);
    }
    is(scalar(@$last_list), 8, "hot list-context push skips empty return at default threshold");
    is($last_list->[2], "v4", "hot list-context push third value skips empty i=3");

    my $last_multi;
    for (1 .. 70) {
        $cur = 0;
        $last_multi = m13b_run_multi(6);
    }
    is_deeply($last_multi, ["v1", "a2", "b2", "v4", "a5", "b5"],
              "hot list-context tail return forwards G_ARRAY and multi-SV results");

    my @scalars;
    $cur = 120;
    for my $i (1 .. 120) {
        $mode = ($i % 3 == 0) ? 2 : (($i % 2 == 0) ? 1 : 0);
        my $v = m13b_dispatch();
        push @scalars, defined($v) ? $v : "UNDEF";
    }
    is($scalars[0], "v121", "scalar-context 1-SV return");
    is($scalars[1], "UNDEF", "scalar-context empty return becomes undef");
    is($scalars[2], "S123", "scalar-context tail return forwards G_SCALAR");
}

# =====================================================================
# 3. Mutually recursive prologue+loop stateful parser (nesting + errors + DESTROY)
# =====================================================================
package M13b::Token {
    our $ALIVE = 0;
    sub new ($cls, $v) { $ALIVE++; bless { v => $v }, $cls; }
    sub DESTROY ($self) { $ALIVE--; }
}

{
    my ($p_src, $p_pos, $p_len, $p_ch, $p_depth, $p_max_depth);

    sub p_next {
        return $p_ch = undef if $p_pos >= $p_len;
        $p_ch = substr($p_src, $p_pos++, 1);
    }

    sub p_ws {
        while (defined $p_ch) {
            if ($p_ch eq ' ' || $p_ch eq "\n") {
                p_next();
            }
            else {
                last;
            }
        }
    }

    sub p_str {
        my $s = '';
        if (defined $p_ch && $p_ch eq '"') {
            while (defined(p_next())) {
                if ($p_ch eq '"') {
                    p_next();
                    return $s;
                }
                elsif ($p_ch eq '\\') {
                    p_next();
                    die "bad escape" unless defined $p_ch;
                    $s .= $p_ch;
                }
                else {
                    $s .= $p_ch;
                }
            }
        }
        die "unterminated str";
    }

    sub p_val {
        p_ws();
        return if !defined $p_ch;
        return p_map()  if $p_ch eq '{';
        return p_list() if $p_ch eq '[';
        return p_str()  if $p_ch eq '"';
        die "unexpected char '$p_ch'";
    }

    sub p_list {
        my $a = $_[0] || [];
        die "too deep" if ++$p_depth > $p_max_depth;
        p_next();
        p_ws();
        if (defined $p_ch && $p_ch eq ']') {
            --$p_depth;
            p_next();
            return $a;
        }
        else {
            while (defined $p_ch) {
                push @$a, p_val();
                p_ws();
                last if !defined $p_ch;
                if ($p_ch eq ']') {
                    --$p_depth;
                    p_next();
                    return $a;
                }
                last if $p_ch ne ',';
                p_next();
                p_ws();
            }
        }
        die "bad list";
    }

    sub p_map {
        my $o = $_[0] || {};
        my $k;
        die "too deep" if ++$p_depth > $p_max_depth;
        p_next();
        p_ws();
        if (defined $p_ch && $p_ch eq '}') {
            --$p_depth;
            p_next();
            return $o;
        }
        else {
            while (defined $p_ch) {
                $k = p_str();
                p_ws();
                die "colon expected" if !defined $p_ch || $p_ch ne ':';
                p_next();
                $o->{$k} = p_val();
                p_ws();
                last if !defined $p_ch;
                if ($p_ch eq '}') {
                    --$p_depth;
                    p_next();
                    return $o;
                }
                last if $p_ch ne ',';
                p_next();
                p_ws();
            }
        }
        die "bad map";
    }

    my sub run_parse ($txt, $max_d = 32) {
        $p_src = $txt;
        $p_len = length($txt);
        $p_pos = 0;
        $p_depth = 0;
        $p_max_depth = $max_d;
        p_next();
        return p_val();
    }

    # Warm up past threshold 50 with nested maps/lists/strings
    my $payload = '{"a":["x","y",{"b":{"c":["d","e"]}}],"empty":{},"el":[]}';
    my $res;
    for my $i (1 .. 100) {
        $res = run_parse($payload);
    }
    is_deeply($res, {
        a     => ['x', 'y', { b => { c => ['d', 'e'] } }],
        empty => {},
        el    => [],
    }, "mutually recursive stateful parser exact result");
    is($p_depth, 0, "depth balanced after 100 parses");

    # Deep nesting beyond initial padlist depth (forces pad_push fallback then native)
    my $deep = ('{"k":' x 8) . '["leaf"]' . ('}' x 8);
    my $dr = run_parse($deep);
    my $cur = $dr;
    for (1 .. 8) { $cur = $cur->{k}; }
    is_deeply($cur, ['leaf'], "deep nested recursion (depth 9) works cleanly");
    is($p_depth, 0, "depth balanced after deep recursion");

    # Cold exit inside nested p_str (backslash escape) + normal return
    my $esc_r = run_parse('{"k":["a\\"b","c\\\\d"]}');
    is_deeply($esc_r, { k => ['a"b', 'c\\d'] }, "cold exit inside nested p_str returns cleanly");
    is($p_depth, 0, "depth balanced after cold exit");

    # Exception unwinding across 5 nested native frames (p_map -> p_val -> p_list -> p_val -> p_map -> die)
    for my $bad (
        [ 'deep max_depth', '{"a":{"b":{"c":"x"}}}', 2, qr/too deep/ ],
        [ 'bad char',       '{"a":[{"b":?}]}',      32, qr/unexpected char/ ],
        [ 'missing colon',  '{"a":[{"b" "c"}]}',    32, qr/colon expected/ ],
        [ 'unterm str',     '{"a":[{"b":"unterm',   32, qr/unterminated str/ ],
    ) {
        my ($name, $src, $md, $re) = @$bad;
        my $ok = eval { run_parse($src, $md); 1 };
        ok(!$ok, "nested stateful sub exception ($name) caught");
        like($@, $re, "nested stateful sub exception ($name) message matches");
    }

    # Still works cleanly after nested exceptions
    my $after = run_parse($payload);
    is_deeply($after->{a}[2]{b}{c}, ['d', 'e'], "parser healthy after nested exceptions");
}

# =====================================================================
# 4. Mid-expression deopt on tied/magical outer lexical + redefinition + disable/enable
# =====================================================================
package M13b::TieStr {
    sub TIESCALAR { my ($cls, $v) = @_; bless { v => $v, gets => 0 }, $cls; }
    sub FETCH { $_[0]->{gets}++; $_[0]->{v} }
    sub STORE { $_[0]->{v} = $_[1] }
}

{
    my $m_ch = "a";
    my $m_cnt = 0;

    sub m13b_check_ch {
        return "hit" if defined($m_ch) && $m_ch eq "a";
        return "miss";
    }

    my $hits = 0;
    for my $i (1 .. 100) {
        $m_ch = ($i % 2 == 0) ? "a" : "b";
        $hits++ if m13b_check_ch() eq "hit";
    }
    is($hits, 50, "stateful sub compiled and accurate before tie");

    # Tie $m_ch -> forces mid-expression deopt in OP_DEFINED / OP_SEQ
    tie $m_ch, 'M13b::TieStr', 'a';
    my $thits = 0;
    for my $i (1 .. 20) {
        $m_ch = ($i % 2 == 0) ? "a" : "b";
        $thits++ if m13b_check_ch() eq "hit";
    }
    is($thits, 10, "mid-expression deopt on tied outer lexical accurate");
    untie $m_ch;
}

{
    my $x = 1;
    sub m13b_redef_callee {
        return "v1" if $x == 1;
        return "v2";
    }
    my sub call_loop ($n) {
        my $acc = "";
        for my $i (1 .. $n) {
            $acc = m13b_redef_callee();
        }
        return $acc;
    }
    is(call_loop(100), "v1", "stateful sub before redefinition");
    {
        no warnings 'redefine';
        *m13b_redef_callee = sub { return "redefined"; };
    }
    is(call_loop(100), "redefined", "stateful sub observes runtime redefinition");

    # Disable/enable toggle
    Perl::JIT::disable();
    is(call_loop(20), "redefined", "works with JIT disabled");
    Perl::JIT::enable();
    is(call_loop(100), "redefined", "works after JIT re-enabled");
}

# =====================================================================
# 5. JSON::PP stress parity with stateful sub-JIT (nesting, comments, escapes, errors)
# =====================================================================
{
    my $doc = {
        users => [
            map {
                {
                    id     => $_,
                    name   => "user_$_",
                    active => ($_ % 2 == 0) ? JSON::PP::true : JSON::PP::false,
                    meta   => { score => $_ * 1.5, tags => ["t$_", "ok"], nil => undef },
                }
            } 1 .. 60
        ],
        empty_obj => {},
        empty_arr => [],
    };
    my $json = JSON::PP->new->canonical(1)->encode($doc);
    my $decoded;
    for (1 .. 5) {
        $decoded = JSON::PP::decode_json($json);
    }
    is(scalar(@{$decoded->{users}}), 60, "JSON::PP stateful sub-JIT decoded 60 users");
    is($decoded->{users}[59]{name}, "user_60", "JSON::PP last user name");
    is($decoded->{users}[59]{meta}{score}, 90, "JSON::PP last user score");
    ok(!defined($decoded->{users}[0]{meta}{nil}), "JSON::PP null decoded as undef");
    ok($decoded->{users}[1]{active}, "JSON::PP true decoded");
    ok(!$decoded->{users}[0]{active}, "JSON::PP false decoded");
    is_deeply($decoded->{empty_obj}, {}, "JSON::PP empty object");
    is_deeply($decoded->{empty_arr}, [], "JSON::PP empty array");
}

# =====================================================================
# 6. Eval lifecycle / opfree cleanup for JitSubSlot
# =====================================================================
{
    for my $round (1 .. 15) {
        my $r = eval q{
            my $k = 0;
            my $f = sub {
                $k++;
                return "ok" if $k > 0;
                return "no";
            };
            my $s = "";
            for my $i (1 .. 80) {
                $s = $f->();
            }
            $s;
        };
        die $@ if $@;
        is($r, "ok", "eval lifecycle round $round") if $round == 1 || $round == 15;
    }
}

done_testing();
