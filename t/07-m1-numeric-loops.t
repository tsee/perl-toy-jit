use strict;
use warnings;
use File::Spec;
use Test::More;

BEGIN { $ENV{PERL_JIT_THRESHOLD} //= 1; }
use Perl::JIT;

my $IV_MAX = (~0) >> 1;
my $IV_MIN = -$IV_MAX - 1;

# 1. Pattern A multi-statement arithmetic (+, -, *, unary -, $s = $i + $s, multiple accumulators)
{
    my $before = Perl::JIT::stats()->{regions_compiled};
    my ($a, $b, $c, $n) = (10, 5, 1, 200);
    for my $i (1 .. $n) {
        $a = $i + $a;
        $b -= ($i * 2 - 1);
        $c += -$i;
    }
    is($a, 10 + 200 * 201 / 2, 'Pattern A multi-stmt: $a = $i + $a');
    is($b, 5 - 200 * 200,      'Pattern A multi-stmt: $b -= ($i * 2 - 1)');
    is($c, 1 - 200 * 201 / 2,  'Pattern A multi-stmt: $c += -$i');
    ok(Perl::JIT::stats()->{regions_compiled} > $before,
        'Pattern A multi-stmt compiled');
}

# 2. Pattern A loop-local my $tmp = expr (compiled + materialized on deopt) vs uninit my $u
{
    my $before = Perl::JIT::stats()->{regions_compiled};
    my ($s, $n) = (0, 100);
    for my $i (1 .. $n) {
        my $tmp = $i * 3 - 1;
        $s += $tmp;
    }
    is($s, 3 * 5050 - 100, 'Pattern A loop-local my $tmp = expr exact sum');
    ok(Perl::JIT::stats()->{regions_compiled} > $before,
        'Pattern A loop-local my $tmp = expr compiled');

    # Mid-loop overflow after assigning $tmp: $tmp must be materialized for post-deopt use
    my $before_deopt = Perl::JIT::stats()->{mid_deopts};
    my $ov_sum = $IV_MAX - 10;
    for my $i (1 .. 10) {
        my $tmp = $i * 3;
        $ov_sum += $tmp;
    }
    is($ov_sum, ($IV_MAX - 10) + 165, 'Pattern A loop-local overflow matches Perl NV promotion');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopt,
        'Pattern A loop-local overflow triggered mid_deopts');

    # Uninitialized my $u read before write must be rejected cleanly
    my $before_rej = Perl::JIT::stats()->{regions_rejected};
    my $u_sum = 0;
    for my $i (1 .. 5) {
        my $u;
        $u_sum += ($u // $i);
    }
    is($u_sum, 15, 'Pattern A uninitialized my $u rejected cleanly with exact result');
    ok(Perl::JIT::stats()->{regions_rejected} > $before_rej,
        'Pattern A uninitialized my $u incremented regions_rejected');
}

# 3. Pattern A if/elsif/else (OP_ENTER..OP_LEAVE branches), mid-branch overflow, next/last
{
    my $before = Perl::JIT::stats()->{regions_compiled};
    my ($a, $b, $c, $n) = (0, 0, 0, 60);
    for my $i (1 .. $n) {
        next if $i == 5;
        my $t = $i * 2;
        if ($i < 20) {
            $a += $t;
        } elsif ($i < 40) {
            $b = $b + $t;
        } else {
            $c += $t;
        }
        last if $c > 300;
    }
    # Verify against stock while loop
    my ($ra, $rb, $rc, $ri) = (0, 0, 0, 1);
    while ($ri <= $n) {
        if ($ri == 5) { $ri++; next; }
        my $t = $ri * 2;
        if ($ri < 20) { $ra += $t; }
        elsif ($ri < 40) { $rb = $rb + $t; }
        else { $rc += $t; }
        last if $rc > 300;
        $ri++;
    }
    is_deeply([$a, $b, $c], [$ra, $rb, $rc],
        'Pattern A if/elsif/else + next/last matches stock Perl');
    ok(Perl::JIT::stats()->{regions_compiled} > $before,
        'Pattern A if/elsif/else + next/last compiled');

    # Mid-branch overflow inside elsif block (exercises JIT_REBUILD_LAZYIV_BLOCK)
    my $before_deopt = Perl::JIT::stats()->{mid_deopts};
    my $bsum = $IV_MAX - 5;
    for my $i (1 .. 10) {
        if ($i < 0) {
            $bsum += 0;
        } else {
            $bsum = $bsum + $i;
        }
    }
    is($bsum, ($IV_MAX - 5) + 55, 'Pattern A else-block overflow matches Perl NV');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopt,
        'Pattern A else-block overflow dispatched via jit_deopt_materialize');
}

# 4. Pattern C single-statement C-for (ex-nextstate), SIGALRM, and IV_MAX $i++ overflow
{
    my $before = Perl::JIT::stats()->{regions_compiled};
    my ($s, $n) = (0, 1000);
    for (my $i = 0; $i < $n; $i++) {
        $s += $i;
    }
    is($s, 499500, 'Pattern C single-stmt C-for 0..999 == 499500');
    ok(Perl::JIT::stats()->{regions_compiled} > $before,
        'Pattern C single-stmt C-for compiled');

    # IV_MAX overflow on $i++
    my $before_deopt = Perl::JIT::stats()->{mid_deopts};
    my $cnt = 0;
    for (my $i = $IV_MAX - 3; $i <= $IV_MAX; $i++) {
        $cnt += 1;
    }
    is($cnt, 4, 'Pattern C $i++ across IV_MAX executes 4 iterations cleanly');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopt,
        'Pattern C $i++ IV_MAX overflow triggered mid_deopts');

    SKIP: {
        skip 'Time::HiRes::ualarm unavailable', 3
            if $^O eq 'MSWin32' || !eval { require Time::HiRes; 1 };
        my $limit = $ENV{PERL_VALGRIND} ? 4_000_000 : 200_000_000;
        my $us    = $ENV{PERL_VALGRIND} ? 5_000     : 15_000;
        my $fired = 0;
        my $bd    = Perl::JIT::stats()->{mid_deopts};
        local $SIG{ALRM} = sub { $fired++ };
        Time::HiRes::ualarm($us);
        my $cs = 0;
        for (my $i = 0; $i < $limit; $i++) {
            $cs += $i;
        }
        Time::HiRes::ualarm(0);
        ok($fired >= 1, "Pattern C single-stmt ualarm fired mid-loop (count=$fired)");
        ok(Perl::JIT::stats()->{mid_deopts} > $bd,
            'Pattern C single-stmt ualarm triggered mid_deopts (ex-nextstate safe)');
        is($cs, $limit * ($limit - 1) / 2,
            'Pattern C single-stmt resumed loop exact sum');
    }
}

# 5. Pattern C multi-statement C-for (4 accumulators, OP_ENTER..OP_LEAVE) + overflow + warn line
{
    my $before = Perl::JIT::stats()->{regions_compiled};
    my ($a, $b, $c, $d, $n) = (0, 0, 0, 0, 100);
    for (my $i = 0; $i < $n; $i++) {
        $a += $i;
        $b = $b + $i * 2;
        $c -= $i;
        $d = $d + 1;
    }
    is_deeply([$a, $b, $c, $d], [4950, 9900, -4950, 100],
        'Pattern C multi-stmt 4-accumulator C-for exact values');
    ok(Perl::JIT::stats()->{regions_compiled} > $before,
        'Pattern C multi-stmt C-for compiled');

    my $before_deopt = Perl::JIT::stats()->{mid_deopts};
    my $warn_msg = '';
    local $SIG{__WARN__} = sub { $warn_msg .= $_[0] };
    my ($ov, $ok_cnt) = ($IV_MAX - 5, 0);
    for (my $i = 1; $i <= 10; $i++) {
        $ok_cnt += 1;
        $ov += $i;
    }
    my $exp_line = __LINE__ + 1;
    warn "m1_post_deopt_warn";
    is_deeply([$ov, $ok_cnt], [($IV_MAX - 5) + 55, 10],
        'Pattern C multi-stmt overflow preserves CXt_LOOP_PLAIN + CXt_BLOCK');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopt,
        'Pattern C multi-stmt overflow triggered mid_deopts');
    like($warn_msg, qr/line $exp_line\./,
        'Pattern C multi-stmt post-deopt warn reports exact outer COP line');
}

# 6. Pattern C while ($i < $n) NV Horner & Mandelbrot, IV->NV upgrade, OP_DIVIDE by 0.0
{
    my $before = Perl::JIT::stats()->{regions_compiled};
    my ($zr, $zi, $cr, $ci, $iter, $max) = (0.0, 0.0, -0.75, 0.1, 0, 1000);
    while ($iter < $max && ($zr * $zr + $zi * $zi) <= 4.0) {
        my $nz = $zr * $zr - $zi * $zi + $cr;
        $zi = 2.0 * $zr * $zi + $ci;
        $zr = $nz;
        $iter++;
    }
    # Reference
    my ($rzr, $rzi, $riter) = (0.0, 0.0, 0);
    {
        last if $riter >= $max || ($rzr * $rzr + $rzi * $rzi) > 4.0;
        my $nz = $rzr * $rzr - $rzi * $rzi + $cr;
        $rzi = 2.0 * $rzr * $rzi + $ci;
        $rzr = $nz;
        $riter++;
        redo;
    }
    is($iter, $riter, 'Pattern C while Mandelbrot iteration count matches stock Perl');
    is($zr,   $rzr,   'Pattern C while Mandelbrot zr matches stock Perl');
    ok(Perl::JIT::stats()->{regions_compiled} > $before,
        'Pattern C while Mandelbrot compiled');

    # Mixed IV counter + IV->NV promoted accumulator
    my ($cnt, $hsum) = (0, 0);
    for my $i (1 .. 100) {
        $cnt += 1;
        $hsum += 1.0 / $i;
    }
    my $r_hsum = 0;
    { my $k = 1; while ($k <= 100) { $r_hsum += 1.0 / $k; $k++; } }
    is($cnt, 100, 'Mixed IV counter stays exact');
    ok(abs($hsum - $r_hsum) < 1e-12, 'IV->NV promoted harmonic sum matches stock Perl');

    # OP_DIVIDE by 0.0 croaks via deopt identically to stock Perl
    my $before_deopt = Perl::JIT::stats()->{mid_deopts};
    my $div_ok = eval {
        my ($acc, $den) = (1.0, 0.0);
        for my $i (1 .. 3) {
            $acc += 1.0 / $den;
        }
        1;
    };
    ok(!$div_ok, 'OP_DIVIDE by 0.0 croaked cleanly');
    like($@, qr/Illegal division by zero/, 'OP_DIVIDE by 0.0 error matches stock Perl');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopt,
        'OP_DIVIDE by 0.0 dispatched via jit_deopt_materialize');
}

# 7. use integer wraparound, OP_I_DIVIDE/OP_I_MODULO, b==0 croak, IV_MIN / -1
{
    use integer;
    my $before = Perl::JIT::stats()->{regions_compiled};
    my $before_deopt = Perl::JIT::stats()->{mid_deopts};
    my ($h, $n) = (1, 100);
    for my $i (0 .. $n) {
        $h = ($h * 33 + $i) - ($i / 3) + ($i % 5);
    }
    my $rh = 1;
    { my $k = 0; while ($k <= $n) { $rh = ($rh * 33 + $k) - ($k / 3) + ($k % 5); $k++; } }
    is($h, $rh, 'use integer compiled mixing loop matches stock Perl');
    ok(Perl::JIT::stats()->{regions_compiled} > $before,
        'use integer mixing loop compiled');

    # Wraparound without deopt
    my $w = $IV_MAX;
    for my $i (1 .. 5) {
        $w += $i;
    }
    is($w, $IV_MIN + 14, 'use integer wraparound wraps without deopt');
    is(Perl::JIT::stats()->{mid_deopts}, $before_deopt,
        'use integer wraparound had zero mid_deopts');

    # IV_MIN / -1 safe deopt (zero SIGFPE)
    my ($num, $den) = ($IV_MIN, -1);
    my $q = 0;
    for my $i (1 .. 2) {
        $q = $num / $den;
    }
    is($q, -$IV_MIN, 'use integer IV_MIN / -1 deopted safely without SIGFPE');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopt,
        'use integer IV_MIN / -1 triggered mid_deopts');
}

# 8. IEEE-754 NaN comparisons (<, <=, >, >=, ==, !=)
{
    my $nan = 0.0 + 'NaN';
    my ($lt, $le, $gt, $ge, $eq, $ne) = (0, 0, 0, 0, 0, 0);
    for my $i (1 .. 3) {
        $lt += 1 if $nan < 1.0;
        $le += 1 if $nan <= 1.0;
        $gt += 1 if $nan > 1.0;
        $ge += 1 if $nan >= 1.0;
        $eq += 1 if $nan == $nan;
        $ne += 1 if $nan != $nan;
    }
    is_deeply([$lt, $le, $gt, $ge, $eq, $ne], [0, 0, 0, 0, 0, 3],
        'IEEE-754 NaN ordered/unordered comparisons match Perl');
}

# 9. Nested mid-expression overflow ($a = $a + ($b * $i))
{
    my $before_deopt = Perl::JIT::stats()->{mid_deopts};
    my ($a, $b) = (10, 1 << 60);
    for my $i (1 .. 10) {
        $a = $a + ($b * $i);
    }
    my ($ra, $ri) = (10, 1);
    while ($ri <= 10) { $ra = $ra + ($b * $ri); $ri++; }
    is($a, $ra, 'Nested mid-expression overflow ($a + ($b * $i)) matches stock Perl');
    ok(Perl::JIT::stats()->{mid_deopts} > $before_deopt,
        'Nested mid-expression overflow triggered mid_deopts');
}

# 10. Default lazy tiering (PERL_JIT_THRESHOLD=50 when env var is unset)
{
    my $blib_l = File::Spec->rel2abs(File::Spec->catdir('blib', 'lib'));
    my $blib_a = File::Spec->rel2abs(File::Spec->catdir('blib', 'arch'));
    local $ENV{PERL_JIT_THRESHOLD};
    delete $ENV{PERL_JIT_THRESHOLD};
    my $code = <<'PERL';
use Perl::JIT;
sub hot {
    my $s = 0;
    for my $i (1 .. 10) { $s += $i }
    return $s;
}
hot() for 1 .. 49;
my $c49 = Perl::JIT::stats()->{regions_compiled};
my $v50 = hot();
my $c50 = Perl::JIT::stats()->{regions_compiled};
print join(":", Perl::JIT::stats()->{threshold}, $c49, $v50, $c50), "\n";
PERL
    open my $fh, '-|', $^X, "-I$blib_l", "-I$blib_a", '-e', $code
        or die "Failed to spawn threshold=50 subprocess: $!";
    local $/;
    my $out = <$fh>;
    close $fh;
    is($?, 0, 'Default lazy threshold=50 subprocess exited 0');
    is($out, "50:0:55:1\n", 'Default lazy tiering compiles on 50th entry');
}

# 11. Recycled SVt_PVIV / SVt_PVNV pad lexicals after stringification
{
    my $bail0 = Perl::JIT::stats()->{entry_bailouts};
    my $dis0  = Perl::JIT::stats()->{regions_disabled};
    my $iv_sub = sub {
        my ($n) = @_;
        my ($a, $b, $c, $d) = (0, 0, 0, 0);
        for (my $i = 0; $i < $n; $i++) {
            $a += $i;
            $b = $b + $i * 2;
            $c -= $i;
            $d = $d + 1;
        }
        return "$a:$b:$c:$d";
    };
    my $nv_sub = sub {
        my ($n) = @_;
        my $s = 0.0;
        for (my $i = 0; $i < $n; $i++) {
            $s += $i * 0.5;
        }
        return "$s";
    };
    my $got_iv = '';
    my $got_nv = '';
    for (1 .. 25) {
        $got_iv = $iv_sub->(50);
        $got_nv = $nv_sub->(50);
    }
    is($got_iv, '1225:2450:-1225:50', 'Recycled SVt_PVIV pad lexicals match stock Perl');
    is($got_nv, '612.5', 'Recycled SVt_PVNV pad lexical matches stock Perl');
    is(Perl::JIT::stats()->{entry_bailouts}, $bail0,
        'Zero entry_bailouts on recycled SVt_PVIV/SVt_PVNV pad lexicals');
    is(Perl::JIT::stats()->{regions_disabled}, $dis0,
        'Zero regions_disabled on recycled SVt_PVIV/SVt_PVNV pad lexicals');
}

# Rejection-reason profiler telemetry
{
    my $helper = sub { return $_[0] + 1; };
    my $with_call = sub {
        my ($n) = @_;
        my $s = 0;
        for (my $i = 0; $i < $n; $i++) {
            $s += $helper->($i);
        }
        return $s;
    };
    is($with_call->(5), 15, 'Loop with sub call matches Perl');
    my $rejs = Perl::JIT::rejections();
    ok(ref($rejs) eq 'ARRAY' && @$rejs >= 1, 'Perl::JIT::rejections() returned entries');
    my ($found) = grep {
        (($_->{op} // '') eq 'pushmark' || ($_->{op} // '') eq 'entersub')
            && ($_->{reason} // '') eq 'unsupported_op'
    } @$rejs;
    ok($found && $found->{count} >= 1 && $found->{line} > 0,
       'Rejection profiler recorded pushmark/entersub unsupported_op with line number');
}

done_testing();
