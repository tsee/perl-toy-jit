use strict;
use warnings;
use Test::More;

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 1; }
use Perl::JIT;

# T1.2: Constant bounds, CoW PVIV dualvar, truncated float 1.5, blessed scalar bound, CoW/OOK acc
{
    my $s1 = 0;
    for my $i (0 .. 10) {
        $s1 += $i;
    }
    is($s1, 55, 'T1.2: const 0..10 (READONLY|PROTECT) hits fast path');

    my $dual = "100" + 0;
    my $s2 = 0;
    for my $i (0 .. $dual) {
        $s2 += $i;
    }
    is($s2, 5050, 'T1.2: CoW PVIV dualvar bound "100"+0 produces 5050');

    my $trunc = 1.5;
    my $ignored = int($trunc); # sets SVp_IOK without SVf_IOK
    my $s3 = 0;
    for my $i (0 .. $trunc) {
        $s3 += 1;
    }
    is($s3, 2, 'T1.2: truncated float 1.5 (SVp_IOK-only) bails cleanly and runs 2 iters');

    # Blessed scalar bound: under PERL_RC_STACK, pop must NOT trigger DESTROY mid-entry
    my @destroyed;
    {
        package BlessedBound;
        sub DESTROY { push @destroyed, ${$_[0]} }
    }
    my $s4 = 0;
    {
        my $raw = 5;
        my $ref = bless \$raw, 'BlessedBound';
        for my $i (1 .. $$ref) {
            $s4 += $i;
        }
        is($s4, 15, 'T1.2: blessed scalar bound $$ref sums 1..5 == 15');
        is(scalar(@destroyed), 0, 'T1.2: blessed scalar not destroyed prematurely');
    }
    is(scalar(@destroyed), 1, 'T1.2: blessed scalar destroyed cleanly at scope exit');

    # CoW / OOK string accumulator bails cleanly and promotes to numeric sum
    my $cow_acc = "00000";
    substr($cow_acc, 0, 2, ""); # sets SVf_OOK
    for my $i (1 .. 5) {
        $cow_acc += $i;
    }
    is($cow_acc, 15, 'T1.2: SVf_OOK accumulator bails cleanly and sums to 15');
}

# T1.3a: Inter-pad aliasing (for my $alias ($a))
{
    my $a = 1;
    for my $alias ($a) {
        for my $i (0 .. 10) {
            $a += $alias;
        }
    }
    is($a, 2048, 'T1.3: inter-pad alias $a += $alias produces 2048 (not 12)');
}

# T1.3b: External reference alias (\$sum)
{
    my $sum = 0;
    my $ref = \$sum;
    for my $i (1 .. 5) {
        $sum += $i;
    }
    is($sum, 15, 'T1.3: external ref alias \$sum produces 15');
    is($$ref, 15, 'T1.3: $$ref reflects updated sum 15');
}

# T1.3c: Tied scalar accumulator
{
    package TiedAcc;
    sub TIESCALAR { bless { v => $_[1] }, $_[0] }
    sub FETCH     { $_[0]->{v} }
    sub STORE     { $_[0]->{v} = $_[1] }
}
{
    tie my $tsum, 'TiedAcc', 100;
    for my $i (1 .. 5) {
        $tsum += $i;
    }
    is($tsum, 115, 'T1.3: tied scalar accumulator bails cleanly and returns 115');
}

# T1.3d: Overloaded object accumulator
{
    package OvNum;
    use overload
        '+'  => sub { OvNum->new($_[0]->{n} + (ref($_[1]) ? $_[1]->{n} : $_[1])) },
        '""' => sub { $_[0]->{n} },
        fallback => 1;
    sub new { bless { n => $_[1] }, $_[0] }
}
{
    my $ov = OvNum->new(10);
    for my $i (1 .. 4) {
        $ov += $i;
    }
    is("$ov", "20", 'T1.3: overloaded object accumulator bails cleanly and returns 20');
}

# T1.3e: Loop body modifying $i, loop-local uninitialized my $tmp, and outer closure capture
{
    my $s_mod = 0;
    for my $i (1 .. 5) {
        $i = 99;
        $s_mod += $i;
    }
    is($s_mod, 495, 'T1.3: loop body mutating $i rejected cleanly and returns 495');

    my @seen_undef;
    for my $i (1 .. 3) {
        my $tmp;
        push @seen_undef, defined($tmp) ? 1 : 0;
        $tmp = $i;
    }
    is_deeply(\@seen_undef, [0, 0, 0],
        'T1.3: uninitialized loop-local my $tmp resets to undef every iteration');

    my $csum = 0;
    my $getter = sub { $csum };
    for my $i (1 .. 10) {
        $csum += $i;
    }
    is($getter->(), 55, 'T1.3: outer closure-captured accumulator returns 55');
}

done_testing();
