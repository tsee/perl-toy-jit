#!/usr/bin/env perl
use v5.36;
use strict;
use warnings;

use Getopt::Long qw(GetOptions);
use JSON::PP ();

my $only_spec = '';
my $top_n     = 12;

GetOptions(
    'only=s' => \$only_spec,
    'top=i'  => \$top_n,
) or die "Usage: $0 BASE.json CAND.json [--only DIST[,DIST]] [--top N]\n";

die "Usage: $0 BASE.json CAND.json [--only DIST[,DIST]] [--top N]\n" unless @ARGV == 2;
my ($base_path, $cand_path) = @ARGV;

sub load_json ($path) {
    open my $fh, '<', $path or die "Cannot read $path: $!";
    local $/;
    my $data = JSON::PP::decode_json(<$fh>);
    close $fh;
    die "Expected JSON array in $path\n" unless ref($data) eq 'ARRAY';
    return $data;
}

my $base_list = load_json($base_path);
my $cand_list = load_json($cand_path);

my %base_by = map { $_->{target} => $_ } @$base_list;
my %cand_by = map { $_->{target} => $_ } @$cand_list;

my %want = $only_spec ne ''
    ? map { $_ => 1 } grep { $_ ne '' } split /,/, $only_spec
    : ();

my @names = sort keys %{ { %base_by, %cand_by } };
@names = grep { $want{$_} } @names if %want;

die "No distributions matched.\n" unless @names;

print "| Distribution | Tests | Reg (B->C) | Comp (B->C) | Rej (B->C) | Bail/Mid/Cold (C) | JIT Time (B->C) |\n";
print "| :--- | ---: | :---: | :---: | :---: | :---: | ---: |\n";

my %tot = (
    tests => 0, b_reg => 0, c_reg => 0,
    b_comp => 0, c_comp => 0, b_rej => 0, c_rej => 0,
    c_bail => 0, c_mid => 0, c_cold => 0,
    b_s => 0.0, c_s => 0.0,
);
my (%base_rejs, %cand_rejs, %rej_meta);

for my $name (@names) {
    my $b = $base_by{$name};
    my $c = $cand_by{$name};
    my $tests = ($c ? $c->{tests} : $b->{tests}) // 0;
    my $b_reg = $b ? ($b->{regressions} // 0) : 0;
    my $c_reg = $c ? ($c->{regressions} // 0) : 0;

    my $bs = ($b && $b->{profile} && $b->{profile}{stats}) ? $b->{profile}{stats} : {};
    my $cs = ($c && $c->{profile} && $c->{profile}{stats}) ? $c->{profile}{stats} : {};

    my $b_comp = $bs->{regions_compiled} // 0;
    my $c_comp = $cs->{regions_compiled} // 0;
    my $b_rej  = $bs->{regions_rejected} // 0;
    my $c_rej  = $cs->{regions_rejected} // 0;
    my $c_bail = $cs->{entry_bailouts}   // 0;
    my $c_mid  = $cs->{mid_deopts}       // 0;
    my $c_cold = $cs->{cold_exits}       // 0;

    my $b_s = $b ? ($b->{jit_s} // 0.0) : 0.0;
    my $c_s = $c ? ($c->{jit_s} // 0.0) : 0.0;

    my $comp_delta = $c_comp - $b_comp;
    my $comp_str   = sprintf('%d->%d (%+d)', $b_comp, $c_comp, $comp_delta);
    my $rej_delta  = $c_rej - $b_rej;
    my $rej_str    = sprintf('%d->%d (%+d)', $b_rej, $c_rej, $rej_delta);
    my $time_str   = ($b_s > 0 && $c_s > 0)
        ? sprintf('%.2fs->%.2fs (%.2fx)', $b_s, $c_s, $b_s / $c_s)
        : sprintf('%.2fs->%.2fs', $b_s, $c_s);

    printf "| `%s` | %d | %d->%d | %s | %s | %d/%d/%d | %s |\n",
        $name, $tests, $b_reg, $c_reg, $comp_str, $rej_str,
        $c_bail, $c_mid, $c_cold, $time_str;

    $tot{tests}  += $tests;
    $tot{b_reg}  += $b_reg;  $tot{c_reg}  += $c_reg;
    $tot{b_comp} += $b_comp; $tot{c_comp} += $c_comp;
    $tot{b_rej}  += $b_rej;  $tot{c_rej}  += $c_rej;
    $tot{c_bail} += $c_bail; $tot{c_mid}  += $c_mid; $tot{c_cold} += $c_cold;
    $tot{b_s}    += $b_s;    $tot{c_s}    += $c_s;

    if ($b && $b->{profile} && $b->{profile}{module_rejections}) {
        for my $r (@{ $b->{profile}{module_rejections} }) {
            my $k = join("\0", $r->{stage} // '', $r->{reason} // '', $r->{op} // '');
            $base_rejs{$k} += ($r->{count} // 0);
            $rej_meta{$k} //= $r;
        }
    }
    if ($c && $c->{profile} && $c->{profile}{module_rejections}) {
        for my $r (@{ $c->{profile}{module_rejections} }) {
            my $k = join("\0", $r->{stage} // '', $r->{reason} // '', $r->{op} // '');
            $cand_rejs{$k} += ($r->{count} // 0);
            $rej_meta{$k} //= $r;
        }
    }
}

my $tot_time = ($tot{b_s} > 0 && $tot{c_s} > 0)
    ? sprintf('%.2fs->%.2fs (%.2fx)', $tot{b_s}, $tot{c_s}, $tot{b_s} / $tot{c_s})
    : sprintf('%.2fs->%.2fs', $tot{b_s}, $tot{c_s});

printf "| **TOTAL** | **%d** | **%d->%d** | **%d->%d (%+d)** | **%d->%d (%+d)** | **%d/%d/%d** | **%s** |\n",
    $tot{tests}, $tot{b_reg}, $tot{c_reg},
    $tot{b_comp}, $tot{c_comp}, $tot{c_comp} - $tot{b_comp},
    $tot{b_rej},  $tot{c_rej},  $tot{c_rej}  - $tot{b_rej},
    $tot{c_bail}, $tot{c_mid},  $tot{c_cold}, $tot_time;

my (@resolved, @increased);
for my $k (keys %rej_meta) {
    my $bc = $base_rejs{$k} // 0;
    my $cc = $cand_rejs{$k} // 0;
    my $d  = $cc - $bc;
    next if $d == 0;
    my $entry = {
        %{ $rej_meta{$k} },
        base  => $bc,
        cand  => $cc,
        delta => $d,
    };
    if ($d < 0) { push @resolved, $entry; }
    else        { push @increased, $entry; }
}

if (@resolved) {
    @resolved = sort { $a->{delta} <=> $b->{delta} } @resolved;
    my $lim = @resolved > $top_n ? $top_n : @resolved;
    print "\n### Top Resolved Module-Code Rejections\n";
    for my $i (0 .. $lim - 1) {
        my $r = $resolved[$i];
        printf "  %+6d (%d->%d)  %-10s %-22s op=%-14s e.g. %s:%d\n",
            $r->{delta}, $r->{base}, $r->{cand}, $r->{stage}, $r->{reason},
            ($r->{op} || '-'), $r->{file}, $r->{line};
    }
}

if (@increased) {
    @increased = sort { $b->{delta} <=> $a->{delta} } @increased;
    my $lim = @increased > $top_n ? $top_n : @increased;
    print "\n### Top New / Increased Module-Code Rejections\n";
    for my $i (0 .. $lim - 1) {
        my $r = $increased[$i];
        printf "  %+6d (%d->%d)  %-10s %-22s op=%-14s e.g. %s:%d\n",
            $r->{delta}, $r->{base}, $r->{cand}, $r->{stage}, $r->{reason},
            ($r->{op} || '-'), $r->{file}, $r->{line};
    }
}
