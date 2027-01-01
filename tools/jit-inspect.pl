#!/usr/bin/env perl
use strict;
use warnings;
use Cwd qw(abs_path);
use File::Basename qw(dirname);
use File::Spec;
use File::Temp qw(tempfile tempdir);
use Getopt::Long qw(GetOptions);
use JSON::PP qw(decode_json);

my $script_dir = dirname(abs_path(__FILE__));
my $repo_root  = abs_path(File::Spec->catdir($script_dir, File::Spec->updir()));
my $default_perl = File::Spec->catfile($repo_root, File::Spec->updir(),
                                       'perl5-builds', '5.44-thr', 'bin', 'perl');
my $perl_bin  = (-x $default_perl) ? $default_perl : $^X;
my $bench_id  = '';
my $script    = '';
my $eval_code = '';
my $iters     = 4;
my $threshold = 50;
my $filter    = '';
my $trace     = '';
my $want_ir     = 0;
my $want_ir_low = 0;
my $want_asm    = 0;
my $want_cg     = 0;
my $concise_sub = '';
my $top_n       = 25;

GetOptions(
    'perl=s'      => \$perl_bin,
    'bench=s'     => \$bench_id,
    'script=s'    => \$script,
    'e=s'         => \$eval_code,
    'iters=i'     => \$iters,
    'threshold=i' => \$threshold,
    'filter=s'    => \$filter,
    'trace=s'     => \$trace,
    'ir!'         => \$want_ir,
    'ir-low!'     => \$want_ir_low,
    'asm!'        => \$want_asm,
    'callgrind!'  => \$want_cg,
    'concise=s'   => \$concise_sub,
    'top=i'       => \$top_n,
) or die usage();

if ($bench_id eq '' && $script eq '' && $eval_code eq '' && $concise_sub eq '') {
    die usage();
}

sub usage {
    return <<"EOF";
Usage: tools/jit-inspect.pl [options]
  --bench ID        Run benchmark ID from bench/suite-manifest.json
  --script FILE     Run a Perl script under Perl::JIT
  -e CODE           Run inline Perl snippet under Perl::JIT
  --iters N         Iterations for --bench (default: 4)
  --threshold N     PERL_JIT_THRESHOLD (default: 50)
  --trace FLAGS     PERL_JIT_TRACE CSV (compile,reject,deopt,bailout,ir,ir_low,asm,perf,all)
  --filter SUBSTR   PERL_JIT_FILTER substring on region label/file
  --ir              Dump Perl-IR for compiled loops
  --ir-low          Dump dstogov/ir (CFG + rules + regalloc)
  --asm             Disassemble emitted JIT machine code via objdump
  --concise SUB     Also print B::Concise -exec for SUB (e.g. JSON::PP::number)
  --callgrind       Run under valgrind --tool=callgrind + callgrind_annotate
  --top N           Max rejection / callgrind rows (default: 25)
  --perl BIN        Perl binary (default: ../perl5-builds/5.44-thr/bin/perl)
EOF
}

my $bench_file = '';
if ($bench_id ne '') {
    my $mpath = File::Spec->catfile($repo_root, 'bench', 'suite-manifest.json');
    open my $mfh, '<', $mpath or die "Cannot open $mpath: $!";
    local $/;
    my $manifest = decode_json(<$mfh>);
    close $mfh;
    my $entries = ref($manifest) eq 'ARRAY' ? $manifest : ($manifest->{benchmarks} || []);
    for my $b (@$entries) {
        if ($b->{id} eq $bench_id) {
            $bench_file = File::Spec->catfile($repo_root, $b->{script});
            last;
        }
    }
    die "Unknown benchmark ID '$bench_id'\n" unless $bench_file ne '';
}

if ($concise_sub ne '' && $bench_id eq '' && $script eq '' && $eval_code eq '') {
    my ($mod) = ($concise_sub =~ /^(.+)::[^:]+$/);
    my @cmd = ($perl_bin, "-I$repo_root/blib/lib", "-I$repo_root/blib/arch");
    push @cmd, "-M$mod" if $mod && $mod ne 'main';
    push @cmd, "-MO=Concise,-exec,$concise_sub", '-e', '1';
    exec @cmd or die "exec failed: $!";
}

my @trace_parts;
push @trace_parts, split(/,/, $trace) if $trace ne '';
push @trace_parts, 'ir'     if $want_ir;
push @trace_parts, 'ir_low' if $want_ir_low;
push @trace_parts, 'asm'    if $want_asm;

my $prof_dir = tempdir(CLEANUP => 1);
local $ENV{PERL_JIT_THRESHOLD}   = $threshold;
local $ENV{PERL_JIT_PROFILE_DIR} = $prof_dir;
local $ENV{PERL_JIT_TRACE}       = join(',', @trace_parts) if @trace_parts;
local $ENV{PERL_JIT_FILTER}      = $filter if $filter ne '';

my @perl_cmd = ($perl_bin, "-I$repo_root/blib/lib", "-I$repo_root/blib/arch", '-MPerl::JIT');
if ($bench_file ne '') {
    my $driver = q{
        my ($file, $iters, $csub) = @ARGV;
        my $spec = do $file;
        die "Failed loading $file: $@ $!" unless ref($spec) eq 'HASH';
        my $ctx = $spec->{setup} ? $spec->{setup}->() : undef;
        my $out;
        for (1 .. $iters) { $out = $spec->{run}->($ctx); }
        if ($csub ne '') {
            require B::Concise;
            print STDERR "\n=== B::Concise -exec $csub ===\n";
            B::Concise::compile('-exec', $csub)->();
        }
    };
    push @perl_cmd, '-e', $driver, $bench_file, $iters, $concise_sub;
}
elsif ($script ne '') {
    push @perl_cmd, $script;
}
else {
    push @perl_cmd, '-e', $eval_code;
}

if ($want_cg) {
    my $cg_out = File::Spec->catfile($prof_dir, 'callgrind.out');
    my @vg = ('valgrind', '--tool=callgrind', "--callgrind-out-file=$cg_out", @perl_cmd);
    system(@vg) == 0 or die "callgrind failed (exit $?)\n";
    open my $afh, '-|', 'callgrind_annotate', '--inclusive=no', $cg_out
        or die "callgrind_annotate failed: $!";
    my $shown = 0;
    my $in_table = 0;
    while (my $line = <$afh>) {
        if ($line =~ /PROGRAM TOTALS/) {
            print $line;
            $in_table = 1;
            next;
        }
        next unless $in_table;
        print $line;
        $shown++;
        last if $shown >= $top_n + 6;
    }
    close $afh;
}
else {
    my $err_file = File::Spec->catfile($prof_dir, 'stderr.log');
    my $pid = fork();
    die "fork failed: $!" unless defined $pid;
    if ($pid == 0) {
        open STDERR, '>', $err_file or die $!;
        exec @perl_cmd or die "exec failed: $!";
    }
    waitpid($pid, 0);
    my $rc = $?;

    open my $efh, '<', $err_file or die $!;
    while (my $line = <$efh>) {
        if ($want_asm && $line =~ /^\[jit:asm\] (\S+) addr=(0x[0-9a-fA-F]+) size=(\d+) bytes=([0-9a-fA-F]+)$/) {
            my ($lbl, $addr, $sz, $hex) = ($1, $2, $3, $4);
            print "=== [jit:asm] $lbl ($addr, $sz bytes) ===\n";
            my ($bfh, $bpath) = tempfile(DIR => $prof_dir, SUFFIX => '.bin');
            binmode $bfh;
            print $bfh pack('H*', $hex);
            close $bfh;
            my $arch = (`uname -m` =~ /aarch64|arm64/i) ? 'aarch64' : 'i386:x86-64';
            open my $ofh, '-|', 'objdump', '-D', '-b', 'binary', '-m', $arch,
                 "--adjust-vma=$addr", $bpath or die "objdump failed: $!";
            while (my $ol = <$ofh>) {
                next if $ol =~ /^(?:\Q$bpath\E:|Disassembly of section|\s*$)/;
                print $ol;
            }
            close $ofh;
        }
        else {
            print STDERR $line;
        }
    }
    close $efh;
    die "Target exited non-zero ($rc)\n" if $rc != 0;
}

# Print aggregated stats + rejection table from PERL_JIT_PROFILE_DIR
my @jfiles = glob(File::Spec->catfile($prof_dir, 'jit-*.json'));
for my $jf (@jfiles) {
    open my $fh, '<', $jf or next;
    local $/;
    my $data = eval { decode_json(<$fh>) };
    close $fh;
    next unless $data && ref($data) eq 'HASH';
    my $st = $data->{stats} || {};
    printf "\n=== JIT Stats (threshold=%d) ===\n", $threshold;
    printf "  candidates=%d compiled=%d rejected=%d disabled=%d bailouts=%d mid_deopts=%d cold_exits=%d code_bytes=%d\n",
        $st->{candidates_registered} // 0,
        $st->{regions_compiled}      // 0,
        $st->{regions_rejected}      // 0,
        $st->{regions_disabled}      // 0,
        $st->{entry_bailouts}        // 0,
        $st->{mid_deopts}            // 0,
        $st->{cold_exits}            // 0,
        $st->{code_bytes_used}       // 0;

    my @rejs = sort { ($b->{count} // 0) <=> ($a->{count} // 0) } @{$data->{rejections} || []};
    if (@rejs) {
        printf "\n=== Top Rejections (%d buckets) ===\n", scalar(@rejs);
        my $n = 0;
        for my $r (@rejs) {
            printf "  %6d  %-9s %-22s op=%-14s %s:%d\n",
                $r->{count} // 0, $r->{stage} // '', $r->{reason} // '',
                $r->{op} // '', $r->{file} // '?', $r->{line} // 0;
            last if ++$n >= $top_n;
        }
    }
}
