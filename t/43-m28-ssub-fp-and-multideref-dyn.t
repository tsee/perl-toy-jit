use v5.44;
use warnings;
use Test::More;
use Perl::JIT;

BEGIN {
    plan skip_all => 'JIT disabled' unless Perl::JIT::is_enabled();
}

# --- 1. FP math in stateful subs (Statistics::Descriptive::Sparse pattern) ---
{
    package M28::Stats;
    sub new {
        my $cls = shift;
        bless { count => 0, sum => 0.0, sumsq => 0.0, mean => 0.0, variance => undef }, $cls;
    }
    sub count     { $_[0]->{count} }
    sub sumsq     { $_[0]->{sumsq} }
    sub mean      { $_[0]->{mean} }
    sub _variance {
        my $self = shift;
        if (@_) { $self->{variance} = $_[0]; }
        return $self->{variance};
    }
    sub variance {
        my $self = shift;
        my $count = $self->count();
        return undef if !$count;
        return 0 if $count == 1;
        if (!defined($self->_variance())) {
            my $variance = ($self->sumsq() - $count * $self->mean()**2);
            $variance = $variance < 0 ? 0 : $variance / ($count - 1);
            $self->_variance($variance);
            return $variance;
        }
        return $self->_variance();
    }
    sub stddev {
        my $self = shift;
        return undef if !$self->count();
        return sqrt($self->variance());
    }
}

{
    my $st0 = Perl::JIT::stats();
    my $compiled_before = $st0->{regions_compiled};
    my $deopts_before   = $st0->{mid_deopts};

    my ($last_var, $last_sd);
    for my $i (1 .. 80) {
        my $s = M28::Stats->new();
        $s->{count} = 5;
        $s->{mean}  = 3.5;
        $s->{sumsq} = 1.5**2 + 2.5**2 + 3.5**2 + 4.5**2 + 5.5**2; # 71.25
        $last_sd  = $s->stddev();
        $last_var = $s->variance();
    }
    my $st1 = Perl::JIT::stats();
    ok(abs($last_var - 2.5) < 1e-12, "variance = 2.5 (got $last_var)");
    ok(abs($last_sd - sqrt(2.5)) < 1e-12, "stddev = sqrt(2.5) (got $last_sd)");
    ok($st1->{regions_compiled} > $compiled_before, 'variance/stddev compiled');
    is($st1->{mid_deopts}, $deopts_before, 'zero mid-deopts on variance/stddev (incl. IOK|NOK $count)');

    # Negative rounding-error clamp branch ($variance < 0 ? 0 : ...)
    my $neg = M28::Stats->new();
    $neg->{count} = 5;
    $neg->{mean}  = 4.0;
    $neg->{sumsq} = 79.9999; # 79.9999 - 5*16 = -0.0001 < 0
    is($neg->variance(), 0, 'negative rounding variance clamped to 0');
    is($neg->stddev(), 0, 'stddev of 0 variance is 0');

    # Edge counts 0 and 1
    my $empty = M28::Stats->new();
    is($empty->variance(), undef, 'variance(count=0) is undef');
    is($empty->stddev(), undef, 'stddev(count=0) is undef');
    $empty->{count} = 1;
    is($empty->variance(), 0, 'variance(count=1) is 0');
}

# --- 2. General OP_POW, OP_DIVIDE, OP_SQRT, OP_NEGATE, F64 stores & truthiness ---
sub fp_ops {
    my ($a, $b, $h, $arr) = @_;
    my $p  = $a ** $b;
    my $q  = $p / ($b + 0.5);
    my $n  = -$q;
    my $s  = sqrt(-$n);
    $h->{val} = $s;
    $arr->[0] = $q;
    return $s + 1.25;
}

{
    my (%h, @a);
    my $res;
    for my $i (1 .. 70) {
        $res = fp_ops(2.0, 3.0, \%h, \@a);
    }
    my $exp_q = 8.0 / 3.5;
    my $exp_s = sqrt($exp_q);
    ok(abs($res - ($exp_s + 1.25)) < 1e-12, 'general pow/divide/negate/sqrt/add');
    ok(abs($h{val} - $exp_s) < 1e-12, 'F64 multideref HV store');
    ok(abs($a[0] - $exp_q) < 1e-12, 'F64 multideref AV store');
}

sub fp_div_zero {
    my ($x, $y) = @_;
    return $x / $y;
}
sub fp_sqrt_arg {
    my ($x) = @_;
    return sqrt($x);
}

{
    for (1 .. 70) {
        fp_div_zero(10.0, 2.0);
        fp_sqrt_arg(9.0);
    }
    my $r = eval { fp_div_zero(10.0, 0.0) };
    like($@, qr/Illegal division by zero/, 'OP_DIVIDE by 0.0 deopts and throws');
    is($r, undef, 'div by zero returns undef on eval');

    my $r2 = eval { fp_sqrt_arg(-4.0) };
    like($@, qr/Can't take sqrt of -4/, 'OP_SQRT negative deopts and throws');
    is($r2, undef, 'sqrt(-4) returns undef on eval');
}

# NaN comparisons and F64 truthiness
sub fp_cmp_all {
    my ($x, $y) = @_;
    my $bits = 0;
    $bits |= 1  if $x <  $y;
    $bits |= 2  if $x <= $y;
    $bits |= 4  if $x >  $y;
    $bits |= 8  if $x >= $y;
    $bits |= 16 if $x == $y;
    $bits |= 32 if $x != $y;
    return $bits;
}

sub fp_truth {
    my ($x) = @_;
    my $f = $x / 2.0;
    return $f ? 1 : 0;
}

{
    for (1 .. 70) {
        fp_cmp_all(1.5, 2.5);
        fp_truth(2.0);
    }
    is(fp_cmp_all(1.5, 2.5), 1 | 2 | 32, 'F64 cmp: 1.5 vs 2.5');
    is(fp_cmp_all(2.5, 2.5), 2 | 8 | 16, 'F64 cmp: 2.5 vs 2.5');
    is(fp_cmp_all(3.5, 2.5), 4 | 8 | 32, 'F64 cmp: 3.5 vs 2.5');
    my $nan = 'NaN' + 0;
    is(fp_cmp_all($nan, $nan), 32, 'F64 cmp: NaN vs NaN only sets !=');
    is(fp_cmp_all($nan, 0.0),  32, 'F64 cmp: NaN vs 0.0 only sets !=');
    is(fp_truth(0.0),  0, 'F64 truthiness: 0.0 is false');
    is(fp_truth(-0.0), 0, 'F64 truthiness: -0.0 is false');
    is(fp_truth(3.0),  1, 'F64 truthiness: 1.5 is true');
    is(fp_truth($nan), 1, 'F64 truthiness: NaN is true');
}

# --- 3. OP_MULTIDEREF MDEREF_INDEX_none + OP_EXISTS + overload deref guard ---
{
    package M28::GraphStrOvl;
    use overload '""' => sub { 'GraphStrOvl' }, fallback => 1;
    sub new {
        my ($cls, $map) = @_;
        # mimic Graph.pm: $g->[2]->[1] flags, $g->[2]->[4] hash
        my $V = [ 0, 0, 0, 0, $map ];
        bless [ 0, 0, $V ], $cls;
    }
    sub has_vertex {
        my $g = $_[0];
        my $V = $g->[2];
        return defined($V->[0]) if ($V->[1] & 8);
        exists $V->[4]->{ $_[1] };
    }
    sub get_vertex {
        my $g = $_[0];
        my $V = $g->[2];
        return $V->[4]->{ $_[1] };
    }
}

{
    my $g = M28::GraphStrOvl->new({ alpha => 10, beta => undef, 42 => 'num' });
    my $st0 = Perl::JIT::stats();
    my $comp0 = $st0->{regions_compiled};
    my $mid0  = $st0->{mid_deopts};

    my ($ok_a, $ok_b, $ok_miss, $ok_num, $val_a, $val_b);
    for (1 .. 80) {
        $ok_a    = $g->has_vertex('alpha');
        $ok_b    = $g->has_vertex('beta');
        $ok_miss = $g->has_vertex('gamma');
        $ok_num  = $g->has_vertex(42);
        $val_a   = $g->get_vertex('alpha');
        $val_b   = $g->get_vertex('beta');
    }
    my $st1 = Perl::JIT::stats();
    ok($ok_a, 'exists alpha is true');
    ok($ok_b, 'exists beta (undef value) is true');
    ok(!$ok_miss, 'exists gamma is false');
    ok($ok_num, 'exists integer key 42 is true');
    is($val_a, 10, 'get_vertex alpha via MDEREF_INDEX_none + OP_HELEM');
    is($val_b, undef, 'get_vertex beta returns undef');
    ok($st1->{regions_compiled} > $comp0, 'GraphStrOvl has_vertex/get_vertex compiled');
    is($st1->{mid_deopts}, $mid0, 'zero mid-deopts on string-overloaded class deref');
}

# Class that ACTUALLY overloads @{} or %{} must deopt and call overload handler
{
    package M28::ArrayOvl;
    use overload '@{}' => sub { [ 111, 222, 333 ] }, fallback => 1;
    sub new { bless [ 1, 2, 3 ], $_[0] }
    sub second {
        my $self = $_[0];
        return $self->[1];
    }
}
{
    package M28::HashOvl;
    use overload '%{}' => sub { { k => 'overloaded' } }, fallback => 1;
    sub new { bless { k => 'raw' }, $_[0] }
    sub get_k {
        my $self = $_[0];
        return $self->{k};
    }
}

{
    my $ao = M28::ArrayOvl->new();
    my $ho = M28::HashOvl->new();
    my ($av, $hv);
    for (1 .. 70) {
        $av = $ao->second();
        $hv = $ho->get_k();
    }
    is($av, 222, 'class overloading @{} invokes overload handler');
    is($hv, 'overloaded', 'class overloading %{} invokes overload handler');
}

# Dynamic addition of @{} overload at runtime must be respected
{
    package M28::DynOvl;
    use overload '""' => sub { 'dyn' }, fallback => 1;
    sub new { bless [ 10, 20 ], $_[0] }
    sub first {
        my $self = $_[0];
        return $self->[0];
    }
}

{
    my $d = M28::DynOvl->new();
    my $v1;
    for (1 .. 70) { $v1 = $d->first(); }
    is($v1, 10, 'before dynamic @{} overload: direct deref = 10');
    eval q{
        package M28::DynOvl;
        use overload '@{}' => sub { [ 999, 888 ] };
    };
    is($@, '', 'dynamic @{} overload installed');
    is($d->first(), 999, 'after dynamic @{} overload: invokes new handler');
}

# --- 4. Perl 5.44 core booleans (!!1 / !!0) must NOT be unboxed to NV/IV ---
{
    package M28::CoreBools;
    sub set_bools {
        my $self = shift;
        $self->{t} = !!1;
        $self->{f} = !!0;
        return $self;
    }
}

{
    no warnings 'experimental::builtin';
    my $obj = bless {}, 'M28::CoreBools';
    for (1 .. 70) {
        $obj->set_bools();
    }
    ok(builtin::is_bool($obj->{t}), 'stateful sub preserves SvIsBOOL on !!1');
    ok(builtin::is_bool($obj->{f}), 'stateful sub preserves SvIsBOOL on !!0');
    is("$obj->{t}", '1', '!!1 stringifies to "1"');
    is("$obj->{f}", '',  '!!0 stringifies to "" (not "0")');
}

done_testing();
