use strict;
use warnings;
use File::Spec;
use Test::More;

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 1; }
use Perl::JIT;

# T0.4a: 2,000x eval STRING churn exercising PL_opfreehook eviction
{
    my $before = Perl::JIT::stats();
    my $ok = 1;
    for my $k (1 .. 2000) {
        my $v = eval "my \$s = 0; for my \$i (0 .. 10) { \$s += \$i } \$s";
        if (!defined($v) || $v != 55) {
            $ok = 0;
            last;
        }
    }
    ok($ok, 'T0.4: 2,000x eval STRING churn produced exact sum 55 every time');
    my $after = Perl::JIT::stats();
    ok($after->{opfree_calls} > $before->{opfree_calls},
        'T0.4: PL_opfreehook fired during eval teardown');
}

# T0.4b: Global-destruction DESTROY executing a JITed Pattern A loop (L-4 teardown order)
{
    my $blib_l = File::Spec->rel2abs(File::Spec->catdir('blib', 'lib'));
    my $blib_a = File::Spec->rel2abs(File::Spec->catdir('blib', 'arch'));
    my $code = <<'PERL';
use Perl::JIT;
package GDRunner;
sub new { bless {}, shift }
sub DESTROY {
    my $s = 0;
    for my $i (1 .. 100) {
        $s += $i;
    }
    print "GD:$s\n";
}
package main;
our $OBJ = GDRunner->new();
PERL
    open my $fh, '-|', $^X, "-I$blib_l", "-I$blib_a", '-e', $code
        or die "Failed to spawn global-destruction subprocess: $!";
    local $/;
    my $out = <$fh>;
    close $fh;
    is($?, 0, 'T0.4: global-destruction DESTROY subprocess exited 0');
    is($out, "GD:5050\n", 'T0.4: global-destruction DESTROY ran JITed loop cleanly');
}

# T0.5: Running under perl -T (taint mode) fails closed cleanly
{
    my $blib_l = File::Spec->rel2abs(File::Spec->catdir('blib', 'lib'));
    my $blib_a = File::Spec->rel2abs(File::Spec->catdir('blib', 'arch'));
    my $code = <<'PERL';
use Perl::JIT;
my $s = 0;
for my $i (1 .. 20) {
    $s += $i;
}
my $st = Perl::JIT::stats();
print join(":", ${^TAINT}, $s, $st->{entry_bailouts}), "\n";
PERL
    open my $fh, '-|', $^X, '-T', "-I$blib_l", "-I$blib_a", '-e', $code
        or die "Failed to spawn taint subprocess: $!";
    local $/;
    my $out = <$fh>;
    close $fh;
    is($?, 0, 'T0.5: perl -T subprocess exited 0');
    is($out, "1:210:0\n", 'T0.5: taint preserved, exact sum, zero deopt_count bailouts');
}

# T0.6: Polymorphic loop failing entry guards 25x trips deopt_count breaker
{
    my $before_dis = Perl::JIT::stats()->{regions_disabled};
    my $poly = sub {
        my ($acc) = @_;
        for my $i (1 .. 4) {
            $acc += $i;
        }
        return $acc;
    };
    is($poly->(0), 10, 'T0.6: initial int call compiles and returns 10');
    for my $iter (1 .. 25) {
        my $x = ($iter % 2) ? "0" : undef;
        no warnings 'uninitialized';
        is($poly->($x), 10, "T0.6: polymorphic call $iter returns 10");
    }
    ok(Perl::JIT::stats()->{regions_disabled} > $before_dis,
        'T0.6: polymorphic hot spot permanently restored orig_ppaddr');
}

# L-3: 1 MB arena cap behaves gracefully under heavy eval compilation
{
    local $ENV{PERL_JIT_MAX_CODE_MB} = '1';
    my $blib_l = File::Spec->rel2abs(File::Spec->catdir('blib', 'lib'));
    my $blib_a = File::Spec->rel2abs(File::Spec->catdir('blib', 'arch'));
    my $code = <<'PERL';
use Perl::JIT;
my $ok = 1;
for my $k (1 .. 1500) {
    my $v = eval "my \$s = 0; for my \$i (1 .. 5) { \$s += \$i } \$s";
    if (!defined($v) || $v != 15) { $ok = 0; last; }
}
my $st = Perl::JIT::stats();
print join(":", $ok, ($st->{arena_bytes_mapped} <= $st->{max_code_bytes} ? 1 : 0)), "\n";
PERL
    open my $fh, '-|', $^X, "-I$blib_l", "-I$blib_a", '-e', $code
        or die "Failed to spawn L-3 arena cap subprocess: $!";
    local $/;
    my $out = <$fh>;
    close $fh;
    is($?, 0, 'L-3: 1 MB arena cap subprocess exited 0');
    is($out, "1:1\n", 'L-3: arena_bytes_mapped respected max_code_bytes cap');
}

# Cyclic op_next chains (while(1), for(;;)), branched Pattern A, and JSON::PP
{
    my $w = eval 'my $n = 0; while (1) { $n++; last if $n == 3; } $n';
    is($w, 3, 'rpeep handles while (1) op_next cycle without hanging');

    my $f = eval 'my $n = 0; for (;;) { $n++; last if $n == 4; } $n';
    is($f, 4, 'rpeep handles for (;;) op_next cycle without hanging');

    my $before = Perl::JIT::stats()->{regions_compiled};
    my $b = eval q{
        my $flag = 2;
        my $s = 0;
        if ($flag == 1) {
            $s = -1;
        } elsif ($flag == 2) {
            for my $i (1 .. 10) {
                $s += $i;
            }
        } else {
            $s = -2;
        }
        $s;
    };
    is($b, 55, 'branched Pattern A loop inside elsif returns exact sum 55');
    ok(Perl::JIT::stats()->{regions_compiled} > $before,
        'branched Pattern A loop inside elsif was compiled');

    require JSON::PP;
    my $dec = JSON::PP::decode_json('{"k":[1,2,3]}');
    is_deeply($dec, { k => [1, 2, 3] }, 'JSON::PP::decode_json works cleanly under Perl::JIT');
}

done_testing();
