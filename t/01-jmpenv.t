use strict;
use warnings;
use Test::More;

use Perl::JIT;

# T0.1 & T0.2: Kernel 0A updates SV via uniform SvANY + throws via JMPENV
{
    my $sum = 10;
    my $ok = eval {
        Perl::JIT::_test_kernel_0a_croak($sum, 4242, 'kernel_0a_boom');
        1;
    };
    ok(!$ok, 'T0.1: eval caught Kernel 0A croak');
    like($@, qr/\Akernel_0a_boom/, 'T0.1: $@ preserved across JIT native frame');
    is($sum, 4242, 'T0.2: pre-throw SV update flushed cleanly before croak');
}

# T0.1b: feature 'try' / catch if available (Perl 5.34+)
SKIP: {
    skip 'feature try unavailable', 3 unless $] >= 5.034;

    my ($caught, $val) = eval q{
        use feature 'try';
        my $v = 7;
        my $c;
        try {
            Perl::JIT::_test_kernel_0a_croak($v, 9001, 'try_catch_boom');
        }
        catch ($e) {
            $c = $e;
        }
        ($c, $v);
    };
    is($@, '', 'try/catch block itself did not die');
    like($caught, qr/\Atry_catch_boom/, 'try/catch captured Kernel 0A exception');
    is($val, 9001, 'try/catch saw flushed SV value 9001');
}

done_testing();
