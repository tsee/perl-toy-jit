use v5.44;
use strict;
use warnings;
use Test::More;
use File::Spec;
use Cwd qw(abs_path);
use Config;
use Perl::JIT;

# ---------------------------------------------------------------------------
# 1. M19a: Zero-dependency lean XS loader in lib/Perl/JIT.pm
# ---------------------------------------------------------------------------
{
    my $blib_lib  = abs_path('blib/lib');
    my $blib_arch = abs_path('blib/arch');

    # Subprocess with -w and ONLY blib/lib + blib/arch: verify zero warnings,
    # abi_ok/is_enabled/VERSION, and that strict/warnings/Config/DynaLoader/XSLoader
    # were NOT eagerly loaded during startup.
    my @cmd = (
        $^X, '-w', "-I$blib_lib", "-I$blib_arch", '-e',
        'require Perl::JIT; '
        . 'print join("|", Perl::JIT::abi_ok() ? 1 : 0, '
        . 'Perl::JIT::is_enabled() ? 1 : 0, $Perl::JIT::VERSION, '
        . 'join(",", sort keys %INC)), "\n";'
    );
    open my $fh, '-|', @cmd or die "spawn failed: $!";
    my $out = do { local $/; <$fh> };
    close $fh;
    is($?, 0, 'lean Perl::JIT load exits cleanly with -w');
    chomp $out;
    my ($abi, $en, $ver, $inc_list) = split /\|/, $out, 4;
    is($abi, '1', 'lean loader passes abi_ok()');
    is($en,  '1', 'lean loader passes is_enabled()');
    ok(defined($ver) && $ver =~ /^\d+\.\d+/, 'lean loader sets $Perl::JIT::VERSION');
    is($inc_list, 'Perl/JIT.pm',
       'lean loader loads zero extra .pm files (no strict/warnings/Config/DynaLoader/XSLoader)');

    # Subsequent loading of DynaLoader / XSLoader / core XS modules must work cleanly
    my @cmd2 = (
        $^X, '-w', "-I$blib_lib", "-I$blib_arch", '-MPerl::JIT',
        '-MDynaLoader', '-MXSLoader', '-MScalar::Util', '-MJSON::PP',
        '-e', 'print Perl::JIT::abi_ok(), "\n";'
    );
    open my $fh2, '-|', @cmd2 or die "spawn failed: $!";
    my $out2 = do { local $/; <$fh2> };
    close $fh2;
    is($?, 0, 'Perl::JIT followed by DynaLoader/XSLoader/core XS loads cleanly');
    chomp $out2;
    is($out2, '1', 'abi_ok() remains true after loading DynaLoader/XSLoader');
}

# ---------------------------------------------------------------------------
# 2. M19b: Shared jit_sub_common (multideref, padname, const, DAG/RPO) across
#    both stateless sub-JIT and stateful sub-JIT
# ---------------------------------------------------------------------------
{
    my %outer_map = (k1 => 11, k2 => 22);
    my @outer_arr = (100, 200, 300);

    # Stateless sub with multi-step multideref + outer hash/array + diamond CFG
    sub m19_stateless_md ($obj, $flag) {
        my $base = $flag ? $obj->{nested}{a} : $outer_arr[1];
        my $ex   = exists($outer_map{k1}) ? $outer_map{k1} : 0;
        return $base + $ex;
    }

    # Stateful sub with multi-step multideref read/exists/write + diamond CFG
    my $ss_cnt = 0;
    sub m19_stateful_md {
        my ($obj, $flag) = @_;
        $ss_cnt++;
        my $v = $flag ? $obj->{nested}{a} : $outer_arr[2];
        if (exists($obj->{nested}{b})) {
            $obj->{nested}{b} = $v + $outer_map{k2};
        }
        return $obj->{nested}{b};
    }

    sub m19_driver {
        my ($o) = @_;
        my $tot = 0;
        for my $i (1 .. 10) {
            my $f = ($i & 1);
            $tot += m19_stateless_md($o, $f);
            $tot += m19_stateful_md($o, $f);
        }
        return $tot;
    }

    my $obj = { nested => { a => 7, b => 0 } };
    my $st0 = Perl::JIT::stats();
    my $res;
    for (1 .. 100) {
        $res = m19_driver($obj);
    }
    my $st1 = Perl::JIT::stats();
    # Odd i (5x): stateless=7+11=18, stateful=7+22=29 => 47*5 = 235
    # Even i (5x): stateless=200+11=211, stateful=300+22=322 => 533*5 = 2665
    # Total = 2900
    is($res, 2900, 'shared jit_sub_common multideref + diamond CFG produces exact result');
    ok($st1->{regions_compiled} > $st0->{regions_compiled},
       'stateless + stateful subs using jit_sub_common compiled');
    is($st1->{mid_deopts} - $st0->{mid_deopts}, 0,
       'zero mid-deopts on shared jit_sub_common driver');
}

# 3. 0-arg CvCLONED closure with inner loop (jit_stateful_run_loop_nolocals live cv fix)
{
    sub m19_make_zero_arg_looper {
        my ($limit, $step) = @_;
        my $acc = 0;
        return sub {
            my $i = 0;
            while ($i < $limit) {
                $acc += $step;
                $i++;
            }
            return $acc;
        };
    }

    *m19_loop_cl_a = m19_make_zero_arg_looper(5, 2);
    *m19_loop_cl_b = m19_make_zero_arg_looper(3, 10);

    sub m19_call_zero_arg_loopers {
        my $s = 0;
        for my $k (1 .. 4) {
            $s = m19_loop_cl_a() + m19_loop_cl_b();
        }
        return $s;
    }

    my $r;
    for (1 .. 80) {
        $r = m19_call_zero_arg_loopers();
    }
    # After 80 * 4 = 320 calls: a = 320 * 10 = 3200, b = 320 * 30 = 9600 => 12800
    is($r, 12800, '0-arg CvCLONED closure with inner loop dispatches with live callee_cv');
}

done_testing();
