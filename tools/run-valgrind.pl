#!/usr/bin/env perl
use strict;
use warnings;
use File::Basename qw(dirname);
use File::Spec;
use Getopt::Long qw(GetOptions);

my $repo_root = File::Spec->rel2abs(File::Spec->catdir(dirname(__FILE__), '..'));
my $default_thr = '/home/steffenm/src/perl5-builds/5.44-thr/bin/perl';
my $default_rc  = '/home/steffenm/src/perl5-builds/5.44-rc-dbg/bin/perl';

my $perl_bin = (-x $default_thr) ? $default_thr : (-x $default_rc ? $default_rc : $^X);
my $supp_file = File::Spec->catfile($repo_root, 'tools', 'perl-valgrind.supp');
my $do_build = 0;
my $leak_check = 1;
my $verbose = 0;

GetOptions(
    'perl=s'         => \$perl_bin,
    'suppressions=s' => \$supp_file,
    'build!'         => \$do_build,
    'leaks!'         => \$leak_check,
    'verbose!'       => \$verbose,
) or die "Usage: $0 [--perl PATH] [--build] [--no-leaks] [--suppressions FILE] [--verbose] [t/*.t ...]\n";

die "Perl binary not executable: $perl_bin\n" unless -x $perl_bin;
die "Suppressions file not found: $supp_file\n" unless -f $supp_file;

my @tests = @ARGV ? @ARGV : sort glob(File::Spec->catfile($repo_root, 't', '*.t'));
die "No test files found\n" unless @tests;

# Query target perl Config via list-form open
open my $cfg_fh, '-|', $perl_bin, '-MConfig', '-e',
    'print join("|", $], $Config::Config{ccflags} // "", $Config::Config{usemymalloc} // "n")'
    or die "Failed to query $perl_bin: $!";
my $cfg_line = <$cfg_fh> // '';
close $cfg_fh;
chomp $cfg_line;
my ($ver, $ccflags, $usemymalloc) = split /\|/, $cfg_line, 3;

die "Refusing to run Valgrind under ASan-instrumented perl ($perl_bin)\n"
    if ($ccflags // '') =~ /-fsanitize=address/;
warn "Warning: $perl_bin uses Perl's own malloc (usemymalloc=$usemymalloc); Valgrind prefers system malloc\n"
    if ($usemymalloc // 'n') eq 'y';

chdir $repo_root or die "chdir $repo_root failed: $!";

if ($do_build) {
    local $ENV{PERL_JIT_IR_DEBUG} = '1';
    system('make realclean >/dev/null 2>&1') if -f 'Makefile';
    my $strict_ccflags = "$ccflags -Wall -Wextra -Werror -Wno-unused-parameter";
    system($perl_bin, 'Makefile.PL', "CCFLAGS=$strict_ccflags", 'OPTIMIZE=-O2 -g') == 0
        or die "Makefile.PL failed for $perl_bin\n";
    system('make', '-j4') == 0
        or die "make failed for $perl_bin\n";
}

my $blib_l = File::Spec->catdir($repo_root, 'blib', 'lib');
my $blib_a = File::Spec->catdir($repo_root, 'blib', 'arch');
die "blib/ not built; pass --build or run make first\n" unless -d $blib_l && -d $blib_a;

my @vg_opts = (
    "--suppressions=$supp_file",
    '--leak-resolution=high',
    '--track-origins=yes',
    '--num-callers=50',
    '--error-exitcode=1',
);
if ($leak_check) {
    push @vg_opts,
        '--leak-check=full',
        '--show-leak-kinds=definite,indirect',
        '--errors-for-leak-kinds=definite,indirect';
} else {
    push @vg_opts, '--leak-check=no';
}

local $ENV{PERL_DESTRUCT_LEVEL} = '2';
local $ENV{PERL_VALGRIND}       = '1';

my $failed = 0;
for my $t (@tests) {
    my @cmd = ('valgrind', @vg_opts, $perl_bin, "-I$blib_l", "-I$blib_a", $t);
    print "=== Valgrind ($ver): $t ===\n" if $verbose;
    my $pid = open(my $pipe, '-|');
    die "fork failed: $!" unless defined $pid;
    if ($pid == 0) {
        open STDERR, '>&', \*STDOUT or die "dup stderr: $!";
        exec { $cmd[0] } @cmd or die "exec valgrind: $!";
    }
    local $/;
    my $out = <$pipe>;
    close $pipe;
    my $rc = $?;
    if ($rc != 0) {
        $failed++;
        print "[FAIL] $t (rc=" . ($rc >> 8) . ", sig=" . ($rc & 127) . ")\n";
        print $out;
    } else {
        print "[PASS] $t\n";
        print $out if $verbose;
    }
}

exit($failed ? 1 : 0);
