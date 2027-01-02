use v5.44;
use warnings;
use Test::More;
use Perl::JIT;

BEGIN {
    plan skip_all => 'JIT disabled' unless Perl::JIT::is_enabled();
}

# --- 1. Escaping \%args constructor: my ($class, %args) = @_; bless \%args, $class ---
{
    package M29::Box;
    sub new {
        my ($class, %args) = @_;
        return bless \%args, $class;
    }
    sub x { $_[0]->{x} }
}

{
    my $st0 = Perl::JIT::stats();
    my $comp0 = $st0->{regions_compiled};
    my $mid0  = $st0->{mid_deopts};

    my @objs;
    for my $i (1 .. 80) {
        push @objs, M29::Box->new(
            x => $i, y => $i * 2, z => "s$i",
            a => 1, b => 2, c => 3,
        );
    }
    my $st1 = Perl::JIT::stats();
    ok($st1->{regions_compiled} > $comp0, 'M29::Box::new compiled');
    is($st1->{mid_deopts}, $mid0, 'zero mid-deopts on 13-arg hash-slurp constructor');

    # Escaped HV isolation: every object must have its own distinct HV
    is($objs[0]->{x}, 1, 'first object x == 1');
    is($objs[79]->{x}, 80, 'last object x == 80');
    is($objs[0]->{z}, 's1', 'first object z preserved');
    is($objs[79]->{c}, 3, '13-arg 6th pair c == 3');
    isnt("$objs[0]", "$objs[1]", 'distinct blessed HV addresses');

    # 0-pair and duplicate-key and UTF-8 key/value cases
    my $empty = M29::Box->new();
    is(ref($empty), 'M29::Box', '0-pair bless works');
    is(scalar(keys %$empty), 0, '0-pair hash is empty');

    my $dup = M29::Box->new(x => 10, x => 20, y => 30);
    is($dup->{x}, 20, 'duplicate key keeps last value');
    is($dup->{y}, 30, 'other key intact');

    my $caller_v = 'orig';
    my $iso = M29::Box->new(k => $caller_v);
    $iso->{k} = 'mutated';
    is($caller_v, 'orig', 'slurped value is copied (no caller aliasing)');

    my $u = M29::Box->new("caf\x{e9}" => "\x{2603}");
    is($u->{"caf\x{e9}"}, "\x{2603}", 'UTF-8 key and value preserved');
}

# --- 2. Non-escaping %param + OP_ANONHASH + OP_LENGTH + OP_BLESS (TOML::Tiny style) ---
{
    package M29::Tok;
    sub new {
        my ($class, %param) = @_;
        my $self = bless {
            source        => $param{source},
            last_position => length $param{source},
            position      => 0,
            line          => 1,
            last_token    => undef,
        }, $class;
        return $self;
    }
}

{
    my @toks;
    my $st0 = Perl::JIT::stats();
    my $comp0 = $st0->{regions_compiled};
    my $mid0  = $st0->{mid_deopts};

    for my $i (1 .. 80) {
        push @toks, M29::Tok->new(source => "key_$i = $i\n");
    }
    my $last = $toks[-1];
    my $st1 = Perl::JIT::stats();
    ok($st1->{regions_compiled} > $comp0, 'M29::Tok::new compiled');
    is($st1->{mid_deopts}, $mid0, 'zero mid-deopts on anonhash+length+bless constructor');
    is(ref($last), 'M29::Tok', 'blessed into M29::Tok');
    is($last->{last_position}, length("key_80 = 80\n"), 'OP_LENGTH in anonhash computed');
    is($last->{position}, 0, 'position == 0');
    is($last->{line}, 1, 'line == 1');
    is($last->{last_token}, undef, 'last_token == undef');
}

# --- 3. Mixed shift + %args, 0-scalar %args, 2-scalar + %args, and OP_ANONLIST ---
{
    package M29::Mixed;
    sub from_shift {
        my $class = shift;
        my %args  = @_;
        return bless [ $args{a}, $args{b}, 99 ], $class;
    }
    sub two_prefix {
        my ($class, $tag, %args) = @_;
        return bless { tag => $tag, v => $args{v} }, $class;
    }
    sub pure_kv {
        my %kv = @_;
        return $kv{a} + $kv{b};
    }
}

{
    my ($r1, $r2, $r3);
    for my $i (1 .. 80) {
        $r1 = M29::Mixed->from_shift(a => $i, b => $i + 1);
        $r2 = M29::Mixed->two_prefix('T', v => $i * 3, extra => 1, extra2 => 2);
        $r3 = M29::Mixed::pure_kv(a => $i, b => 10);
    }
    is_deeply([ @$r1 ], [ 80, 81, 99 ], 'shift + %args + OP_ANONLIST + OP_BLESS');
    is(ref($r1), 'M29::Mixed', 'from_shift blessed');
    is($r2->{tag}, 'T', 'two_prefix scalar arg 2');
    is($r2->{v}, 240, 'two_prefix slurped arg');
    is($r3, 90, '0-scalar my %kv = @_ works');
}

# --- 4. Direct call from a compiled JIT loop (ret->args[] path, argc <= 4) ---
{
    my $sum = 0;
    for my $i (1 .. 100) {
        my $b = M29::Box->new(x => $i);
        $sum += $b->x();
    }
    is($sum, 5050, 'JIT loop calling hash-slurp constructor directly');
}

# --- 5. Odd-argument and undef-key warnings via bailout ---
{
    my @warns;
    local $SIG{__WARN__} = sub { push @warns, $_[0] };
    my $odd = M29::Box->new('orphan');
    like($warns[0] // '', qr/Odd number of elements in hash assignment/,
         'top-level odd hash args bail out with Perl warning');
    ok(exists $odd->{orphan} && !defined $odd->{orphan}, 'odd key stored with undef value');

    @warns = ();
    for my $i (1 .. 60) {
        my $x = M29::Box->new(x => $i);
        if ($i == 55) {
            my $o2 = M29::Box->new('lone');
            ok(exists $o2->{lone}, 'loop-called odd hash arg works');
        }
    }
    like($warns[0] // '', qr/Odd number of elements in hash assignment/,
         'JIT-loop odd hash args bail out with Perl warning');

    @warns = ();
    my $uobj = M29::Box->new(undef, 42);
    like($warns[0] // '', qr/Use of uninitialized value/,
         'undef hash key bails out with Perl warning');
    is($uobj->{''}, 42, 'undef key stringified to empty string');
}

# --- 6. Refcount / DESTROY hygiene (no leaks on escaped or cleared %args) ---
{
    my $destroyed = 0;
    {
        package M29::Guard;
        sub new     { bless {}, $_[0] }
        sub DESTROY { $destroyed++ }
    }
    {
        for (1 .. 60) {
            my $g1 = M29::Guard->new();
            my $g2 = M29::Guard->new();
            my $b1 = M29::Box->new(g => $g1);
            my $b2 = M29::Tok->new(source => 'abc', extra => $g2);
        }
    }
    is($destroyed, 120, 'all 120 Guard objects destroyed cleanly (zero refcount leaks)');
}

done_testing();
