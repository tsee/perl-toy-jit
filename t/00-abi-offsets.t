use strict;
use warnings;
use Config ();
use File::Spec;
use Test::More;

# 1. Check zero load-time warnings (e.g. duplicate CLONE or XS redefinitions)
{
    my $blib_l = File::Spec->rel2abs(File::Spec->catdir('blib', 'lib'));
    my $blib_a = File::Spec->rel2abs(File::Spec->catdir('blib', 'arch'));
    open my $fh, '-|', $^X, '-w', "-I$blib_l", "-I$blib_a", '-e',
        'open STDERR, ">&STDOUT"; require Perl::JIT; print "LOAD_OK\n"'
        or die "Failed to spawn perl -w check: $!";
    local $/;
    my $out = <$fh>;
    close $fh;
    is($?, 0, 'perl -w require Perl::JIT exited 0');
    is($out, "LOAD_OK\n", 'perl -w require Perl::JIT produced zero warnings');
}

use_ok('Perl::JIT');

ok(Perl::JIT::abi_ok(), 'BOOT: jit_verify_perl_abi succeeded');
ok(Perl::JIT::verify_abi(), 'verify_abi() passes on demand');
ok(Perl::JIT::is_enabled(), 'Perl::JIT is enabled by default');

my $stats0 = Perl::JIT::stats();
is(ref($stats0), 'HASH', 'stats() returns hashref');
is($stats0->{abi_ok}, 1, 'stats abi_ok == 1');
is($stats0->{enabled}, 1, 'stats enabled == 1');
is($stats0->{disabled_threads}, 0, 'stats disabled_threads == 0');
is($stats0->{rc_stack}, (eval { Internals::stack_refcounted() } ? 1 : 0),
    'stats rc_stack matches Internals::stack_refcounted');
is($stats0->{multiplicity}, ($Config::Config{usemultiplicity} ? 1 : 0),
    'stats multiplicity matches Config');
ok($stats0->{stack_off_size} == 4 || $stats0->{stack_off_size} == 8,
    'stats stack_off_size is 4 or 8');

# 2. Verify PL_rpeepp and PL_opfreehook fire on eval STRING
{
    my $before = Perl::JIT::stats();
    my $val = eval 'my $x = 1 + 2; $x';
    is($val, 3, 'eval STRING ran cleanly');
    my $after = Perl::JIT::stats();
    ok($after->{rpeep_calls} > $before->{rpeep_calls},
        'PL_rpeepp hook incremented rpeep_calls');
    ok($after->{opfree_calls} > $before->{opfree_calls},
        'PL_opfreehook incremented opfree_calls after eval teardown');
}

# 2b. Verify candidate registration, trampoline fallback, and opfree eviction
{
    my $before = Perl::JIT::stats();
    my $sum = eval 'my $s = 0; for my $i (0 .. 10) { $s += $i } $s';
    is($sum, 55, 'eval loop produces exact sum 55');
    my $after = Perl::JIT::stats();
    ok($after->{candidates_registered} > $before->{candidates_registered},
        'OP_ENTERITER candidate registered during PL_rpeepp');

    my $churn_ok = 1;
    for my $n (1 .. 500) {
        my $v = eval "my \$s = 0; for my \$i (0 .. 5) { \$s += \$i } \$s";
        if (!defined($v) || $v != 15) {
            $churn_ok = 0;
            last;
        }
    }
    ok($churn_ok, '500x eval loop churn executed cleanly with opfree eviction');
}

# 3. Verify disable() / enable()
Perl::JIT::disable();
ok(!Perl::JIT::is_enabled(), 'disable() turns JIT off');
ok(Perl::JIT::enable(), 'enable() re-enables JIT');
ok(Perl::JIT::is_enabled(), 'is_enabled() true after enable()');

# 4. Verify PERL_JIT_DISABLE=1 in subprocess
{
    local $ENV{PERL_JIT_DISABLE} = '1';
    my $blib_l = File::Spec->rel2abs(File::Spec->catdir('blib', 'lib'));
    my $blib_a = File::Spec->rel2abs(File::Spec->catdir('blib', 'arch'));
    open my $fh, '-|', $^X, "-I$blib_l", "-I$blib_a", '-MPerl::JIT', '-e',
        'print Perl::JIT::abi_ok() ? 1 : 0, ":", Perl::JIT::is_enabled() ? 1 : 0, "\n"'
        or die "Failed to spawn PERL_JIT_DISABLE=1 check: $!";
    local $/;
    my $out = <$fh>;
    close $fh;
    is($?, 0, 'PERL_JIT_DISABLE=1 subprocess exited 0');
    is($out, "1:0\n", 'PERL_JIT_DISABLE=1 keeps abi_ok=1 and enabled=0');
}

# 5. Verify ithreads CLONE fail-safe (and safe child-thread atexit)
SKIP: {
    skip 'ithreads not enabled or threads.pm unavailable', 4
        unless $Config::Config{useithreads} && eval { require threads; 1 };

    my $thr = threads->create({ 'context' => 'list' }, sub {
        my $s = Perl::JIT::stats();
        return ($s->{disabled_threads}, Perl::JIT::is_enabled() ? 1 : 0);
    });
    my ($t_dis, $t_en) = $thr->join();
    is($t_dis, 1, 'child thread sees disabled_threads == 1 after CLONE');
    is($t_en,  0, 'child thread sees is_enabled() == 0 after CLONE');

    my $p_stats = Perl::JIT::stats();
    is($p_stats->{disabled_threads}, 1, 'parent sees disabled_threads == 1 after CLONE');
    ok(!Perl::JIT::is_enabled(), 'parent is_enabled() == 0 after CLONE');
}

done_testing();
