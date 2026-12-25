use strict;
use warnings;
use File::Spec;
use Test::More;

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 1; }
use Perl::JIT;

my $IV_MAX = (~0) >> 1;

# T1.4a: Dying SIGALRM interrupts tight compiled Pattern A loop
SKIP: {
    skip 'SIGALRM unreliable on MSWin32', 2 if $^O eq 'MSWin32';
    my $before_deopts = Perl::JIT::stats()->{mid_deopts};
    my $ok = eval {
        local $SIG{ALRM} = sub { die "t04_sigalrm\n" };
        alarm(1);
        my $s = 0;
        for my $i (1 .. 5_000_000_000) {
            $s += $i;
        }
        alarm(0);
        1;
    };
    alarm(0);
    ok(!$ok && $@ eq "t04_sigalrm\n", 'T1.4: dying SIGALRM interrupted tight compiled loop');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopts,
        'T1.4: dying SIGALRM dispatched via jit_deopt_materialize');
}

# T1.4b: Non-dying SIGALRM resumes in runops and returns exact sum (zero skipped/double-counted i)
SKIP: {
    skip 'Time::HiRes::ualarm unavailable', 3
        if $^O eq 'MSWin32' || !eval { require Time::HiRes; 1 };

    my $n         = $ENV{PERL_VALGRIND} ? 4_000_000 : 250_000_000;
    my $ualarm_us = $ENV{PERL_VALGRIND} ? 5_000     : 15_000;
    my $expected = $n * ($n + 1) / 2;
    my $fired = 0;
    my $before_deopts = Perl::JIT::stats()->{mid_deopts};

    local $SIG{ALRM} = sub { $fired++ };
    Time::HiRes::ualarm($ualarm_us); # fires mid-loop (~5ms Valgrind, ~15ms native)
    my $s = 0;
    for my $i (1 .. $n) {
        $s += $i;
    }
    Time::HiRes::ualarm(0);

    ok($fired >= 1, "T1.4: non-dying ualarm fired mid-loop (count=$fired)");
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopts,
        'T1.4: non-dying ualarm triggered jit_deopt_materialize');
    is($s, $expected, 'T1.4: resumed loop produced exact sum with zero skipped/double-counted iters');
}

# T1.5a: perl -d debugger mode falls back cleanly without deopt_count writes
{
    my $blib_l = File::Spec->rel2abs(File::Spec->catdir('blib', 'lib'));
    my $blib_a = File::Spec->rel2abs(File::Spec->catdir('blib', 'arch'));
    local $ENV{PERLDB_OPTS} = 'NonStop=1 AutoTrace=0';
    my $code = <<'PERL';
use Perl::JIT;
my $s = 0;
for my $i (1 .. 20) {
    $s += $i;
}
my $st = Perl::JIT::stats();
print join(":", $s, $st->{entry_bailouts}), "\n";
PERL
    open my $fh, '-|', $^X, '-d', "-I$blib_l", "-I$blib_a", '-e', $code
        or die "Failed to spawn perl -d subprocess: $!";
    local $/;
    my $out = <$fh>;
    close $fh;
    is($?, 0, 'T1.5: perl -d subprocess exited 0');
    is($out, "210:0\n", 'T1.5: perl -d produced exact sum 210 with zero entry_bailouts');
}

# T1.5b: Complex bounds 0 .. $n - 1, outer mortal preservation, self-bound, and post-deopt warn line
{
    my @events;
    {
        package T04Mortal;
        sub new { bless { id => $_[1] }, $_[0] }
        sub DESTROY { push @events, "destroy:$_[0]->{id}" }
    }
    my $consume = sub {
        my ($obj, $val) = @_;
        push @events, "consume:$val";
        return $val;
    };

    my $n = 11;
    my $res = $consume->(
        T04Mortal->new('outer'),
        do {
            my $s = 0;
            for my $i (0 .. $n - 1) {
                $s += $i;
            }
            $s;
        }
    );
    is($res, 55, 'T1.5: complex bound 0 .. $n - 1 returned 55');
    is_deeply(\@events, ['consume:55', 'destroy:outer'],
        'T1.5: outer mortal survived JITed loop until after consume()');

    my $self_sum = 10;
    for my $i (0 .. $self_sum) {
        $self_sum += $i;
    }
    is($self_sum, 65, 'T1.5: for my $i (0 .. $self_sum) returned 65');

    # Check cx->blk_oldcop accuracy after mid-loop overflow deopt
    my $warn_msg = '';
    {
        local $SIG{__WARN__} = sub { $warn_msg .= $_[0] };
        my $s = $IV_MAX - 2;
        for my $i (1 .. 5) {
            $s += $i;
        }
        my $expected_line = __LINE__ + 1;
        warn "post_deopt_cop_check";
        like($warn_msg, qr/post_deopt_cop_check at .* line $expected_line\./,
            'T1.5: PL_curcop / cx->blk_oldcop accurate after mid-loop deopt');
    }
}

done_testing();
