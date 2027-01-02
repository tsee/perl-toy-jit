use v5.44;
use strict;
use warnings;

# Tier D: Realistic Perl tokenizer / lexer loop using m/\G.../gc, pos($s),
# $1/$2 captures, sprintf(), and join().
# Exercises M21 regex-loop and string-builtin compilation.

sub tokenize_src ($src) {
    my @tokens;
    pos($src) = 0;
    my $len = length($src);
    while (pos($src) < $len) {
        if ($src =~ /\G[ \t\r\n]+/gc) {
            next;
        }
        my $off = pos($src);
        if ($src =~ /\G([A-Za-z_][A-Za-z0-9_]*)/gc) {
            push @tokens, sprintf("ID:%s@%d", $1, $off);
        }
        elsif ($src =~ /\G([0-9]+(?:\.[0-9]+)?)/gc) {
            push @tokens, sprintf("NUM:%s@%d", $1, $off);
        }
        elsif ($src =~ /\G"([^"]*)"/gc) {
            push @tokens, sprintf("STR:%s@%d", $1, $off);
        }
        elsif ($src =~ /\G([+\-*\/=<>!(),;:{}\[\]])/gc) {
            push @tokens, sprintf("OP:%s@%d", $1, $off);
        }
        else {
            last;
        }
    }
    return scalar(@tokens) . ":" . join(",", $tokens[0] // "", $tokens[-1] // "");
}

{
    name  => 'd_lexer_tokenizer',
    setup => sub {
        my @lines;
        for my $i (1 .. 180) {
            push @lines, sprintf(
                'let item_%d = compute(val_%d + %d.5, "tag_%d");',
                $i, $i, $i * 3, $i % 17
            );
        }
        return join("\n", @lines);
    },
    run   => sub ($src) {
        return tokenize_src($src);
    },
};
