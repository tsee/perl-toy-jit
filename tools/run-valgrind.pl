#!/usr/bin/env perl
use strict;
use warnings;
use Cwd qw(abs_path);
use File::Basename qw(dirname);
use File::Spec;
use File::Temp qw(tempdir);
use Getopt::Long qw(GetOptions);
use POSIX ();

my $repo_root = abs_path(File::Spec->catdir(dirname(__FILE__), '..'));
my $default_thr = File::Spec->catfile(dirname($repo_root), 'perl5-builds', '5.44-thr', 'bin', 'perl');
my $default_rc  = File::Spec->catfile(dirname($repo_root), 'perl5-builds', '5.44-rc-dbg', 'bin', 'perl');

my $perl_bin = (-x $default_thr) ? $default_thr : (-x $default_rc ? $default_rc : $^X);
my $supp_file = File::Spec->catfile($repo_root, 'tools', 'perl-valgrind.supp');
my $do_build = 0;
my $leak_check = 1;
my $verbose = 0;
my $jobs = 4;
my $threshold;

GetOptions(
    'perl=s'         => \$perl_bin,
    'suppressions=s' => \$supp_file,
    'build!'         => \$do_build,
    'leaks!'         => \$leak_check,
    'verbose!'       => \$verbose,
    'jobs=i'         => \$jobs,
    'threshold=i'    => \$threshold,
) or die "Usage: $0 [--perl PATH] [--build] [--no-leaks] [--suppressions FILE] [--jobs N] [--threshold N] [--verbose] [t/*.t ...]\n";

$jobs = 1 if $jobs < 1;

die "Perl binary not executable: $perl_bin\n" unless -x $perl_bin;
die "Suppressions file not found: $supp_file\n" unless -f $supp_file;

my @tests = @ARGV
    ? map { File::Spec->file_name_is_absolute($_) ? $_ : File::Spec->rel2abs($_) } @ARGV
    : sort glob(File::Spec->catfile($repo_root, 't', '*.t'));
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
    my $make_j = ($jobs > 4) ? $jobs : 4;
    system('make', "-j$make_j") == 0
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
local $ENV{PERL_JIT_THRESHOLD}  = "$threshold" if defined $threshold;

my $log_dir = tempdir('perljit-vg-XXXXXX', TMPDIR => 1, CLEANUP => 1);
my $failed  = 0;
my %running;

for my $idx (0 .. $#tests) {
    my $t = $tests[$idx];
    while (scalar(keys %running) >= $jobs) {
        my $done_pid = waitpid(-1, 0);
        last if $done_pid <= 0;
        my $rc       = $?;
        my $done_idx = delete $running{$done_pid};
        $failed += report_vg_result($tests[$done_idx], $log_dir, $done_idx, $rc, $verbose);
    }

    my $log_file = File::Spec->catfile($log_dir, "$idx.log");
    my @cmd = ('valgrind', @vg_opts, $perl_bin, "-I$blib_l", "-I$blib_a", $t);
    my $pid = fork();
    die "fork failed: $!" unless defined $pid;
    if ($pid == 0) {
        open STDOUT, '>', $log_file or die "open $log_file: $!";
        open STDERR, '>&', \*STDOUT or die "dup stderr: $!";
        exec { $cmd[0] } @cmd or die "exec valgrind: $!";
    }
    $running{$pid} = $idx;
}

while (%running) {
    my $done_pid = waitpid(-1, 0);
    last if $done_pid <= 0;
    my $rc       = $?;
    my $done_idx = delete $running{$done_pid};
    $failed += report_vg_result($tests[$done_idx], $log_dir, $done_idx, $rc, $verbose);
}

exit($failed ? 1 : 0);

sub report_vg_result {
    my ($t, $dir, $idx, $rc, $is_verbose) = @_;
    my $log_file = File::Spec->catfile($dir, "$idx.log");
    my $out = '';
    if (-f $log_file && open my $fh, '<', $log_file) {
        local $/;
        $out = <$fh>;
        close $fh;
    }
    if ($rc != 0) {
        print "[FAIL] $t (rc=" . ($rc >> 8) . ", sig=" . ($rc & 127) . ")\n";
        print $out;
        return 1;
    }
    print "[PASS] $t\n";
    print $out if $is_verbose;
    return 0;
}
