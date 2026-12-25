use strict;
use warnings;
use Test::More;

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 1; }
use Perl::JIT;

my $IV_MAX = (~0) >> 1;
my $IV_MIN = -$IV_MAX - 1;

# T1.6: Perl arithmetic edge cases (parity with stock Perl)
{
    # 1. use integer wrapping (OP_I_ADD)
    my $wrap = do {
        use integer;
        my $x = $IV_MAX;
        for my $i (1 .. 3) {
            $x += 1;
        }
        $x;
    };
    is($wrap, $IV_MIN + 2, 'T1.6: use integer wraps signed IV_MAX -> IV_MIN+2');

    # 2. use integer IV_MIN / -1 (must not SIGFPE)
    my ($q, $r) = do {
        use integer;
        my $a = $IV_MIN;
        my $b = -1;
        (int($a / $b), $a % $b);
    };
    is($r, 0, 'T1.6: use integer IV_MIN % -1 == 0 without SIGFPE');
    ok(defined($q), 'T1.6: use integer IV_MIN / -1 returns defined value without SIGFPE');

    # 3. Default OP_DIVIDE is always floating-point NV
    my $div = 5 / 2;
    is($div, 2.5, 'T1.6: default 5 / 2 == 2.5 (NV division)');

    # 4. Default OP_MODULO is floor/unsigned modulo (-1 % 5 == 4)
    my $neg_one = -1;
    my $five    = 5;
    is($neg_one % $five, 4, 'T1.6: default -1 % 5 == 4 (not C -1)');

    # 5. IEEE-754 NaN unordered comparison semantics
    my $nan = 0 + 'NaN';
    ok(!($nan < 1),  'T1.6: NaN < 1 is false');
    ok(!($nan >= 1), 'T1.6: NaN >= 1 is false');
    ok(!($nan == $nan), 'T1.6: NaN == NaN is false');
    ok($nan != $nan, 'T1.6: NaN != NaN is true');
}

done_testing();
