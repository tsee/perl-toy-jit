use strict;
use warnings;
use Test::More;
use Hash::Util qw(lock_keys unlock_keys);

BEGIN {
    $ENV{PERL_JIT_THRESHOLD} //= 2;
}

use Perl::JIT;

{
    package M6::Tracked;
    our $DESTROY_COUNT = 0;
    our @DESTROY_IDS;
    sub new {
        my ($class, $id) = @_;
        return bless { id => $id }, $class;
    }
    sub DESTROY {
        my ($self) = @_;
        $DESTROY_COUNT++;
        push @DESTROY_IDS, $self->{id};
    }
}

{
    package M6::TiedScalar;
    sub TIESCALAR { my ($c, $v) = @_; bless \$v, $c }
    sub FETCH     { my ($s) = @_; $$s }
    sub STORE     { my ($s, $v) = @_; $$s = $v }
}

# =====================================================================
# 1. SV container stores: array & hash (const, invariant, runtime keys)
# =====================================================================
sub test_av_sv_stores {
    my ($src, $dst) = @_;
    my @lex = ('init0', 'init1');
    my $n = scalar(@$src);
    for (my $i = 0; $i < $n; $i++) {
        my $v = $src->[$i];
        $dst->[$i] = $v;
        $lex[0] = $v;
        $lex[$i] = $v;
    }
    return ($lex[0], scalar(@lex), $lex[$n - 1]);
}

{
    my $s0 = Perl::JIT::stats();
    my @src = ('alpha', 'beta', 'gamma', 'delta');
    my @dst;
    my @res;
    for (1 .. 5) {
        @dst = ();
        @res = test_av_sv_stores(\@src, \@dst);
    }
    my $s1 = Perl::JIT::stats();
    is_deeply(\@dst, \@src, 'JIR_AV_STORE_SV copies string SVs into growing arrayref');
    is_deeply(\@res, ['delta', 4, 'delta'], 'OP_AELEMFASTLEX_STORE and lexical @lex SV stores');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'av SV store loop compiled');
    is($s1->{mid_deopts}, $s0->{mid_deopts}, 'zero mid-deopts on plain av SV stores');
}

sub test_hv_sv_stores {
    my ($keys, $vals, $href, $inv_key) = @_;
    my %lex;
    my $last = '';
    for my $k (@$keys) {
        my $v = $vals->{$k};
        $href->{$k} = $v;
        $lex{$k}    = $v;
        $lex{$inv_key} = $v;
        $last = ($href->{latest} = $v);
    }
    return ($last, $lex{$inv_key}, $href->{latest});
}

{
    my $s0 = Perl::JIT::stats();
    my @keys = qw(k1 k2 k3 k4);
    my %vals = (k1 => 'one', k2 => 'two', k3 => 'three', k4 => 'four');
    my %out;
    my @res;
    for (1 .. 5) {
        %out = ();
        @res = test_hv_sv_stores(\@keys, \%vals, \%out, 'inv');
    }
    my $s1 = Perl::JIT::stats();
    is_deeply(\%out, { %vals, latest => 'four' }, 'JIR_HV_STORE_{CONST,DYN}_SV with runtime keys');
    is_deeply(\@res, ['four', 'four', 'four'], 'scalar-context hash SV store and invariant key');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'hv SV store loop compiled');
    is($s1->{mid_deopts}, $s0->{mid_deopts}, 'zero mid-deopts on plain hv SV stores');
}

# GVN invalidation after SV store into hash
sub test_gvn_after_hv_sv_store {
    my ($h, $vals) = @_;
    my $out = '';
    for my $v (@$vals) {
        $h->{cur} = $v;
        $out .= $h->{cur};
    }
    return $out;
}

{
    my $s0 = Perl::JIT::stats();
    my %h = (cur => 'init');
    my $res;
    for (1 .. 5) {
        $res = test_gvn_after_hv_sv_store(\%h, ['a', 'b', 'c']);
    }
    my $s1 = Perl::JIT::stats();
    is($res, 'abc', 'GVN does not hoist stale hash fetch across JIR_HV_STORE_CONST_SV');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'GVN invalidation loop compiled');
}

# Overwriting blessed ref in container triggers DESTROY cleanly via deopt
sub overwrite_av_elem {
    my ($arr, $val, $n) = @_;
    for (my $i = 0; $i < $n; $i++) {
        $arr->[$i] = $val;
    }
}

{
    my @warm = ('a', 'b', 'c');
    overwrite_av_elem(\@warm, 'x', 3) for 1 .. 4;
    $M6::Tracked::DESTROY_COUNT = 0;
    @M6::Tracked::DESTROY_IDS   = ();
    my @objs = (M6::Tracked->new(10), M6::Tracked->new(20), M6::Tracked->new(30));
    my $s0 = Perl::JIT::stats();
    overwrite_av_elem(\@objs, 'replaced', 3);
    my $s1 = Perl::JIT::stats();
    is_deeply(\@objs, ['replaced', 'replaced', 'replaced'], 'blessed slots overwritten cleanly');
    is($M6::Tracked::DESTROY_COUNT, 3, 'all 3 DESTROY hooks ran on array SV overwrite');
    is_deeply(\@M6::Tracked::DESTROY_IDS, [10, 20, 30], 'DESTROY order preserved');
    cmp_ok($s1->{mid_deopts}, '>', $s0->{mid_deopts}, 'blessed overwrite deopted safely');
}

# Restricted hash store deopts cleanly and throws Perl error
sub store_into_hash {
    my ($h, $keys, $val) = @_;
    for my $k (@$keys) {
        $h->{$k} = $val;
    }
}

{
    my %warm;
    store_into_hash(\%warm, [qw(a b)], 'ok') for 1 .. 4;
    my %restricted = (a => 1);
    lock_keys(%restricted);
    my $ok = eval { store_into_hash(\%restricted, [qw(a bad_key)], 'val'); 1 };
    my $err = $@;
    ok(!$ok, 'storing disallowed key into restricted hash throws');
    like($err, qr/Attempt to access disallowed key/, 'exact Perl restricted-hash error');
    is($restricted{a}, 'val', 'allowed key updated before restricted-key throw');
}

# Undef/ref runtime key in hash store deopts safely
sub store_runtime_keys {
    no warnings 'uninitialized';
    my ($h, $keys) = @_;
    my $i = 0;
    for my $k (@$keys) {
        $i++;
        $h->{$k} = $i;
    }
}

{
    my %h1;
    store_runtime_keys(\%h1, [qw(x y z)]) for 1 .. 4;
    my $ref = [];
    my %h2;
    {
        no warnings 'uninitialized';
        store_runtime_keys(\%h2, ['a', undef, "$ref", $ref]);
    }
    is($h2{a}, 1, 'normal key stored');
    is($h2{''}, 2, 'undef key stringified via deopt');
    is($h2{"$ref"}, 4, 'ref key stringified via deopt');
}

# =====================================================================
# 2. Hash delete (const, dynamic, runtime keys, void & scalar context)
# =====================================================================
sub test_hv_delete_ops {
    my ($h, $keys, $inv_k) = @_;
    my @removed;
    for my $k (@$keys) {
        my $v = delete $h->{$k};
        push @removed, $v;
    }
    for my $i (0 .. 1) {
        delete $h->{const_k};
        delete $h->{$inv_k};
    }
    return \@removed;
}

{
    my $s0 = Perl::JIT::stats();
    my $rem;
    my %h;
    for (1 .. 5) {
        %h = (a => 'va', b => 'vb', keep => 'vk', const_k => 'vc', inv => 'vi');
        $rem = test_hv_delete_ops(\%h, ['a', 'missing', 'b'], 'inv');
    }
    my $s1 = Perl::JIT::stats();
    is_deeply($rem, ['va', undef, 'vb'], 'scalar-context delete returns deleted values and undef');
    is_deeply(\%h, { keep => 'vk' }, 'void and scalar delete removed exact keys');
    cmp_ok($s1->{regions_compiled}, '>=', $s0->{regions_compiled} + 2, 'both delete loops compiled');
    is($s1->{mid_deopts}, $s0->{mid_deopts}, 'zero mid-deopts on plain hash deletes');
}

# Nested delete must NOT autovivify missing intermediate hash
sub test_nested_delete {
    my ($h, $keys) = @_;
    my $cnt = 0;
    for my $k (@$keys) {
        my $v = delete $h->{$k}->{sub};
        $cnt++ if defined $v;
    }
    return $cnt;
}

{
    my %warm = (a => { sub => 1 }, b => { sub => 2 });
    for (1 .. 4) {
        my %w = (a => { sub => 1 }, b => { sub => 2 });
        test_nested_delete(\%w, ['a', 'b']);
    }
    my %h = (a => { sub => 42 });
    my $c = test_nested_delete(\%h, ['a', 'nope']);
    is($c, 1, 'nested delete counted defined deleted value');
    ok(!exists $h{a}{sub}, 'existing nested key deleted');
    ok(exists $h{nope} && ref($h{nope}) eq 'HASH',
       'nested delete matches Perl autovivification of intermediate hash');
}

# Deleting blessed object triggers DESTROY in exact order via deopt
sub delete_keys_void {
    my ($h, $keys) = @_;
    for my $k (@$keys) {
        delete $h->{$k};
    }
}

{
    for (1 .. 4) {
        my %w = (a => 1, b => 2);
        delete_keys_void(\%w, ['a', 'b']);
    }
    $M6::Tracked::DESTROY_COUNT = 0;
    @M6::Tracked::DESTROY_IDS   = ();
    my %h = (a => M6::Tracked->new(101), b => M6::Tracked->new(202));
    my $s0 = Perl::JIT::stats();
    delete_keys_void(\%h, ['a', 'b']);
    my $s1 = Perl::JIT::stats();
    is($M6::Tracked::DESTROY_COUNT, 2, 'void delete of blessed values ran DESTROY');
    is_deeply(\@M6::Tracked::DESTROY_IDS, [101, 202], 'void delete DESTROY order exact');
    cmp_ok($s1->{mid_deopts}, '>', $s0->{mid_deopts}, 'blessed delete deopted cleanly');
}

# =====================================================================
# 3. General OP_MULTICONCAT (up to 6 args, I64 args, PADTMP, LVINTRO)
# =====================================================================
sub test_multiconcat_general {
    my ($a, $b, $c, $d, $n) = @_;
    my @out;
    my %map;
    my $acc = '';
    for (my $i = 0; $i < $n; $i++) {
        my $row = "$a:$b:$c:$d:$i";           # 5 args (4 SV + 1 I64), LVINTRO TARGMY
        $row .= '!';
        push @out, "[$a-$b-$c-$d-$i-$a]";     # 6 args, PADTMP expression result
        my $k = "k_$i";
        $map{$k} = $row;
        $acc .= "$i:$a,";                     # 2 args (I64 + SV), append
    }
    return (\@out, \%map, $acc);
}

{
    my $s0 = Perl::JIT::stats();
    my ($out, $map, $acc);
    for (1 .. 5) {
        ($out, $map, $acc) = test_multiconcat_general('A', 'B', 'C', 'D', 4);
    }
    my $s1 = Perl::JIT::stats();
    is_deeply($out, [
        '[A-B-C-D-0-A]', '[A-B-C-D-1-A]', '[A-B-C-D-2-A]', '[A-B-C-D-3-A]'
    ], '6-arg PADTMP multiconcat with mixed SV+I64 args into push');
    is($map->{k_2}, 'A:B:C:D:2!', '5-arg LVINTRO multiconcat + append stored into hash');
    is($acc, '0:A,1:A,2:A,3:A,', 'I64+SV append multiconcat exact');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'general multiconcat loop compiled');
}

# Multiconcat expression result inside hash store and string eq
sub test_multiconcat_padtmp_hash {
    my ($items, $prefix, $suffix, $h) = @_;
    my $matches = 0;
    for my $x (@$items) {
        $h->{$x} = "$prefix:$x:$suffix";
        $matches++ if "$prefix:$x:$suffix" eq 'P:hit:S';
    }
    return ($h, $matches);
}

{
    my $s0 = Perl::JIT::stats();
    my ($h, $m);
    for (1 .. 5) {
        my %pre = (a => 'x', hit => 'x', b => 'x');
        ($h, $m) = test_multiconcat_padtmp_hash(['a', 'hit', 'b'], 'P', 'S', \%pre);
    }
    my $s1 = Perl::JIT::stats();
    is_deeply($h, { a => 'P:a:S', hit => 'P:hit:S', b => 'P:b:S' }, 'stacked multiconcat stored in hash');
    is($m, 1, 'PADTMP multiconcat compared with eq');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'stacked+PADTMP hash+eq loop compiled');
    is($s1->{mid_deopts}, $s0->{mid_deopts}, 'zero mid-deopts on ASCII stacked+PADTMP multiconcat');
}

# Multiconcat UTF-8 / undef deopt safety + PADTMP reuse after UTF-8
sub test_multiconcat_utf8_deopt {
    my ($items, $tag) = @_;
    my @out;
    for my $x (@$items) {
        push @out, "$tag:$x:end";
    }
    return \@out;
}

{
    # First call with UTF-8 populates PADTMP with UTF-8 before compilation!
    my $u = "\x{2603}";
    my $r_pre = test_multiconcat_utf8_deopt([$u], 'u');
    is($r_pre->[0], "u:$u:end", 'pre-compile UTF-8 multiconcat exact');

    my $r_ascii;
    for (1 .. 5) {
        $r_ascii = test_multiconcat_utf8_deopt(['a', 'b'], 't');
    }
    is_deeply($r_ascii, ['t:a:end', 't:b:end'], 'ASCII JIT run after UTF-8 PADTMP works cleanly');
    ok(!utf8::is_utf8($r_ascii->[0]), 'ASCII PADTMP result does not leak stale UTF-8 flag');

    my $s0 = Perl::JIT::stats();
    my $r_utf8 = test_multiconcat_utf8_deopt(['a', $u, 'b'], 't');
    my $s1 = Perl::JIT::stats();
    is_deeply($r_utf8, ['t:a:end', "t:$u:end", 't:b:end'], 'mid-loop UTF-8 multiconcat deopts cleanly');
    cmp_ok($s1->{mid_deopts}, '>', $s0->{mid_deopts}, 'UTF-8 multiconcat triggered clean deopt');
}

# =====================================================================
# 4. String-valued ref($x) (JIR_SV_REF_STR)
# =====================================================================
sub test_ref_str {
    my ($items) = @_;
    my @types;
    my $h_cnt = 0;
    my $a_cnt = 0;
    my $o_cnt = 0;
    my $plain_cnt = 0;
    for my $x (@$items) {
        my $r = ref($x);
        push @types, $r;
        if (ref($x) eq 'HASH') {
            $h_cnt++;
        }
        elsif (ref($x) eq 'ARRAY') {
            $a_cnt++;
        }
        elsif ($r eq 'M6::Tracked') {
            $o_cnt++;
        }
        elsif ($r eq '') {
            $plain_cnt++;
        }
    }
    return (\@types, $h_cnt, $a_cnt, $o_cnt, $plain_cnt);
}

{
    my $s0 = Perl::JIT::stats();
    my $code = sub { 1 };
    my $sc   = 42;
    my $obj  = M6::Tracked->new(1);
    my $items = [ {}, [], \$sc, $code, $obj, 123, 'str', undef ];
    my ($types, $hc, $ac, $oc, $pc);
    for (1 .. 5) {
        ($types, $hc, $ac, $oc, $pc) = test_ref_str($items);
    }
    my $s1 = Perl::JIT::stats();
    is_deeply($types, ['HASH', 'ARRAY', 'SCALAR', 'CODE', 'M6::Tracked', '', '', ''],
              'JIR_SV_REF_STR returns exact reftypes, blessed class, and empty string');
    is_deeply([$hc, $ac, $oc, $pc], [1, 1, 1, 3], 'ref($x) eq ... dispatch counts exact');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'string-valued ref() loop compiled');
    is($s1->{mid_deopts}, $s0->{mid_deopts}, 'zero mid-deopts on string ref()');
}

# Magical SV passed to ref($x) deopts cleanly
{
    my $tied;
    tie $tied, 'M6::TiedScalar', { a => 1 };
    my ($types) = test_ref_str([$tied, {}]);
    is_deeply($types, ['HASH', 'HASH'], 'tied scalar in ref($x) deopts and returns HASH');
}

# =====================================================================
# 5. OP_DOR (// defined-or)
# =====================================================================
sub test_dor_json_pattern {
    my ($orders) = @_;
    my $total = 0;
    for my $o (@$orders) {
        $total += $o->{cents} // 0;
    }
    return $total;
}

{
    my $s0 = Perl::JIT::stats();
    my $orders = [
        { cents => 100 },
        { cents => 0 },
        { cents => undef },
        {},
        { cents => 250 },
    ];
    my $tot;
    for (1 .. 5) {
        $tot = test_dor_json_pattern($orders);
    }
    my $s1 = Perl::JIT::stats();
    is($tot, 350, 'OP_DOR $o->{cents} // 0 matches d_json_pp pattern');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'OP_DOR json loop compiled');
    is($s1->{mid_deopts}, $s0->{mid_deopts}, 'zero mid-deopts on OP_DOR json loop');
}

sub test_dor_variants {
    my ($rows, $def_iv, $def_nv, $def_str) = @_;
    my $iv_sum = 0;
    my $nv_sum = 0.0;
    my @strs;
    for my $r (@$rows) {
        $iv_sum += $r->{iv} // $def_iv;
        $nv_sum += $r->{nv} // $def_nv;
        push @strs, $r->{s} // $def_str;
    }
    return ($iv_sum, $nv_sum, \@strs);
}

{
    my $s0 = Perl::JIT::stats();
    my $rows = [
        { iv => 0,     nv => 0.0,   s => '' },
        { iv => undef, nv => undef, s => undef },
        { iv => 5,     nv => 2.5,   s => '0' },
        {},
    ];
    my ($isum, $nsum, $strs);
    for (1 .. 5) {
        ($isum, $nsum, $strs) = test_dor_variants($rows, 10, 1.5, 'NONE');
    }
    my $s1 = Perl::JIT::stats();
    is($isum, 25, 'OP_DOR preserves defined 0 and substitutes IV pad default for undef/missing');
    ok(abs($nsum - 5.5) < 1e-9, 'OP_DOR preserves defined 0.0 and substitutes NV pad default');
    is_deeply($strs, ['', 'NONE', '0', 'NONE'], 'OP_DOR preserves defined "" and "0", substitutes string default');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'OP_DOR variants loop compiled');
    is($s1->{mid_deopts}, $s0->{mid_deopts}, 'zero mid-deopts on OP_DOR variants');
}

# Magical LHS in OP_DOR deopts cleanly
{
    my $tied;
    tie $tied, 'M6::TiedScalar', 77;
    my $tot = test_dor_json_pattern([{ cents => $tied }, { cents => undef }]);
    is($tot, 77, 'magical SV in OP_DOR deopts cleanly');
}

# =====================================================================
# 6. OP_INDEX OPpTRUEBOOL / OPpINDEX_BOOLNEG & OP_LENGTH OPpTRUEBOOL
#    (Text::CSV_PP regression test)
# =====================================================================
sub test_index_bool_flags {
    my ($hdr, $seps) = @_;
    my %found;
    my $missing = 0;
    my $nonempty = 0;
    for my $sep (@$seps) {
        index($hdr, $sep) >= 0 and $found{$sep}++;
        $missing++ if index($hdr, $sep) < 0;
        $missing += 10 if index($hdr, $sep) == -1;
        $nonempty++ if length($sep);
    }
    return (\%found, $missing, $nonempty);
}

{
    my $s0 = Perl::JIT::stats();
    my ($f, $m, $ne);
    for (1 .. 5) {
        ($f, $m, $ne) = test_index_bool_flags('col1;col2;col3', [',', ';', '|', '']);
    }
    my $s1 = Perl::JIT::stats();
    is_deeply($f, { ';' => 1, '' => 1 }, 'OP_INDEX OPpTRUEBOOL (>= 0) matches Perl');
    is($m, 22, 'OP_INDEX OPpINDEX_BOOLNEG (< 0 and == -1) matches Perl');
    is($ne, 3, 'OP_LENGTH OPpTRUEBOOL matches Perl');
    cmp_ok($s1->{regions_compiled}, '>', $s0->{regions_compiled}, 'index/length BOOL loop compiled');
}

done_testing;
