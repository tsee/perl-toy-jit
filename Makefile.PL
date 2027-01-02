use strict;
use warnings;
use Config ();
use ExtUtils::MakeMaker;
use POSIX ();

my $arch = $Config::Config{archname} // '';
if ($arch !~ /x86_64|amd64|aarch64|arm64/i) {
    my $uname_m = (POSIX::uname())[4] // '';
    $arch = "$arch $uname_m";
}
my ($ir_target, $dasm_arch, $dasm_flags);
if ($arch =~ /x86_64|amd64/i) {
    $ir_target  = 'IR_TARGET_X64';
    $dasm_arch  = 'x86';
    $dasm_flags = '-M -D X64=1';
    if ($^O eq 'darwin') {
        $dasm_flags .= ' -D X64APPLE=1';
    } elsif ($^O eq 'MSWin32') {
        $dasm_flags .= ' -D X64WIN=1';
    }
} elsif ($arch =~ /aarch64|arm64/i) {
    $ir_target  = 'IR_TARGET_AARCH64';
    $dasm_arch  = 'aarch64';
    $dasm_flags = '-M';
} else {
    die "Unsupported architecture '$arch' for dstogov/ir (need x86_64 or aarch64)\n";
}

my @ir_sources = qw(
    ir
    ir_strtab
    ir_cfg
    ir_sccp
    ir_gcm
    ir_ra
    ir_ra_fast
    ir_emit
    ir_check
    ir_dump
    ir_save
    ir_gdb
    ir_perf
    ir_cpuinfo
);

my @ir_objs = map { "$_\$(OBJ_EXT)" } @ir_sources;
my $ir_emit_h = "vendor/ir/ir_emit_${dasm_arch}.h";
my $ir_dasc   = "vendor/ir/ir_${dasm_arch}.dasc";
my $ir_arch_h = "vendor/ir/ir_${dasm_arch}.h";

my $extra_ccflags = '';
if (($Config::Config{ccname} // '') =~ /gcc|clang/i
    || ($Config::Config{gccversion} // '') ne '') {
    $extra_ccflags = ' -Wall -Wextra -Wno-unused-parameter';
}

WriteMakefile(
    NAME             => 'Perl::JIT',
    VERSION_FROM     => 'lib/Perl/JIT.pm',
    MIN_PERL_VERSION => '5.044000',
    ABSTRACT         => 'Incremental pure-C XS JIT compiler for Perl 5',
    AUTHOR           => 'Steffen Mueller',
    LICENSE          => 'perl_5',
    XS               => { 'src/JIT.xs' => 'JIT.c' },
    OBJECT           => join(' ', 'JIT$(OBJ_EXT)', 'jit_runtime$(OBJ_EXT)', 'jit_rt_ops$(OBJ_EXT)', 'jit_rt_text$(OBJ_EXT)', 'jit_ir$(OBJ_EXT)', 'jit_ir_sv$(OBJ_EXT)', 'jit_fe_cfg$(OBJ_EXT)', 'jit_fe_inline$(OBJ_EXT)', 'jit_frontend$(OBJ_EXT)', 'jit_sub_common$(OBJ_EXT)', 'jit_sub$(OBJ_EXT)', 'jit_stateful_sub$(OBJ_EXT)', 'jit_mapgrep$(OBJ_EXT)', 'jit_cg_arena$(OBJ_EXT)', 'jit_cg_ops$(OBJ_EXT)', 'jit_codegen_ir$(OBJ_EXT)', @ir_objs),
    INC              => '-Isrc -Ivendor/ir',
    DEFINE           => "-D$ir_target",
    CCFLAGS          => ($Config::Config{ccflags} // '') . $extra_ccflags,
    LIBS             => ['-lm'],
    clean            => {
        FILES => join(' ',
            'JIT.c', 'JIT.bs', 'JIT.xsc',
            'jit_runtime$(OBJ_EXT)',
            'jit_rt_ops$(OBJ_EXT)',
            'jit_rt_text$(OBJ_EXT)',
            'jit_ir$(OBJ_EXT)',
            'jit_ir_sv$(OBJ_EXT)',
            'jit_fe_cfg$(OBJ_EXT)',
            'jit_fe_inline$(OBJ_EXT)',
            'jit_frontend$(OBJ_EXT)',
            'jit_sub_common$(OBJ_EXT)',
            'jit_sub$(OBJ_EXT)',
            'jit_stateful_sub$(OBJ_EXT)',
            'jit_mapgrep$(OBJ_EXT)',
            'jit_cg_arena$(OBJ_EXT)',
            'jit_cg_ops$(OBJ_EXT)',
            'jit_codegen_ir$(OBJ_EXT)',
            'minilua', 'gen_ir_fold_hash',
            $ir_emit_h, 'vendor/ir/ir_fold_hash.h',
            @ir_objs
        ),
    },
);

sub MY::postamble {
    my $host_cc = $Config::Config{cc} || 'cc';
    my $cccdl   = $Config::Config{cccdlflags} // '-fPIC';
    my $san     = '';
    if (($Config::Config{ccflags} // '') =~ /(-fsanitize=[^\s]+)/) {
        $san = " $1 -fno-omit-frame-pointer";
    }
    my $ir_dbg = ($ENV{PERL_JIT_IR_DEBUG} || ($Config::Config{ccflags} // '') =~ /-DDEBUGGING/)
               ? ' -DIR_DEBUG=1' : '';
    my $ir_cflags = "-Ivendor/ir -D$ir_target -O2 -g $cccdl -Wall -Wextra -Wno-unused-parameter$san$ir_dbg";

    my $rules = <<"MAKE_FRAG";
JIT.c : src/JIT.xs
	\$(XSUBPPRUN) \$(XSPROTOARG) \$(XSUBPPARGS) \$(XSUBPP_EXTRA_ARGS) src/JIT.xs > JIT.xsc
	\$(MV) JIT.xsc JIT.c

JIT\$(OBJ_EXT) : src/jit_perl_offsets.h src/jit_runtime.h src/jit_codegen_ir.h

jit_runtime\$(OBJ_EXT) : src/jit_runtime.c src/jit_runtime.h src/jit_sub.h src/jit_stateful_sub.h src/jit_perl_offsets.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_runtime.c

jit_rt_ops\$(OBJ_EXT) : src/jit_rt_ops.c src/jit_runtime.h src/jit_perl_offsets.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_rt_ops.c

jit_rt_text\$(OBJ_EXT) : src/jit_rt_text.c src/jit_runtime.h src/jit_perl_offsets.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_rt_text.c

jit_ir\$(OBJ_EXT) : src/jit_ir.c src/jit_ir.h src/jit_runtime.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_ir.c

jit_ir_sv\$(OBJ_EXT) : src/jit_ir_sv.c src/jit_ir_sv.h src/jit_runtime.h src/jit_perl_offsets.h vendor/ir/ir.h vendor/ir/ir_builder.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_ir_sv.c

jit_fe_cfg\$(OBJ_EXT) : src/jit_fe_cfg.c src/jit_frontend_internal.h src/jit_frontend.h src/jit_ir.h src/jit_runtime.h src/jit_perl_offsets.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_fe_cfg.c

jit_fe_inline\$(OBJ_EXT) : src/jit_fe_inline.c src/jit_frontend_internal.h src/jit_frontend.h src/jit_ir.h src/jit_runtime.h src/jit_perl_offsets.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_fe_inline.c

jit_frontend\$(OBJ_EXT) : src/jit_frontend.c src/jit_frontend_internal.h src/jit_frontend.h src/jit_ir.h src/jit_runtime.h src/jit_perl_offsets.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_frontend.c

jit_sub_common\$(OBJ_EXT) : src/jit_sub_common.c src/jit_sub_common.h src/jit_runtime.h src/jit_ir.h src/jit_perl_offsets.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_sub_common.c

jit_sub\$(OBJ_EXT) : src/jit_sub.c src/jit_sub.h src/jit_sub_common.h src/jit_ir_sv.h src/jit_codegen_ir.h src/jit_frontend_internal.h src/jit_ir.h src/jit_runtime.h src/jit_perl_offsets.h vendor/ir/ir.h vendor/ir/ir_builder.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_sub.c

jit_stateful_sub\$(OBJ_EXT) : src/jit_stateful_sub.c src/jit_stateful_sub.h src/jit_sub_common.h src/jit_ir_sv.h src/jit_codegen_ir.h src/jit_runtime.h src/jit_perl_offsets.h vendor/ir/ir.h vendor/ir/ir_builder.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_stateful_sub.c

jit_mapgrep\$(OBJ_EXT) : src/jit_mapgrep.c src/jit_mapgrep.h src/jit_sub_common.h src/jit_ir_sv.h src/jit_codegen_ir.h src/jit_runtime.h src/jit_perl_offsets.h vendor/ir/ir.h vendor/ir/ir_builder.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_mapgrep.c

jit_cg_arena\$(OBJ_EXT) : src/jit_cg_arena.c src/jit_codegen_internal.h src/jit_codegen_ir.h src/jit_runtime.h src/jit_perl_offsets.h src/jit_ir.h vendor/ir/ir.h vendor/ir/ir_builder.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_cg_arena.c

jit_cg_ops\$(OBJ_EXT) : src/jit_cg_ops.c src/jit_codegen_internal.h src/jit_ir_sv.h src/jit_codegen_ir.h src/jit_runtime.h src/jit_perl_offsets.h src/jit_ir.h vendor/ir/ir.h vendor/ir/ir_builder.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_cg_ops.c

jit_codegen_ir\$(OBJ_EXT) : src/jit_codegen_ir.c src/jit_codegen_internal.h src/jit_codegen_ir.h src/jit_sub.h src/jit_stateful_sub.h src/jit_mapgrep.h src/jit_runtime.h src/jit_perl_offsets.h src/jit_ir.h src/jit_frontend.h vendor/ir/ir.h vendor/ir/ir_builder.h
	\$(CCCMD) \$(CCCDLFLAGS) "-I\$(PERL_INC)" \$(PASTHRU_DEFINE) \$(DEFINE) src/jit_codegen_ir.c

minilua\$(EXE_EXT) : vendor/ir/dynasm/minilua.c
	$host_cc -O2 vendor/ir/dynasm/minilua.c -lm -o minilua\$(EXE_EXT)

$ir_emit_h : $ir_dasc minilua\$(EXE_EXT)
	./minilua\$(EXE_EXT) vendor/ir/dynasm/dynasm.lua $dasm_flags -o $ir_emit_h $ir_dasc

gen_ir_fold_hash\$(EXE_EXT) : vendor/ir/gen_ir_fold_hash.c vendor/ir/ir_strtab.c vendor/ir/ir.h
	$host_cc -O2 -Ivendor/ir vendor/ir/gen_ir_fold_hash.c -o gen_ir_fold_hash\$(EXE_EXT)

vendor/ir/ir_fold_hash.h : gen_ir_fold_hash\$(EXE_EXT) vendor/ir/ir_fold.h vendor/ir/ir.h
	./gen_ir_fold_hash\$(EXE_EXT) < vendor/ir/ir_fold.h > vendor/ir/ir_fold_hash.h

MAKE_FRAG

    for my $s (@ir_sources) {
        my $extra_deps = '';
        $extra_deps .= ' vendor/ir/ir_fold.h vendor/ir/ir_fold_hash.h' if $s eq 'ir';
        $extra_deps .= " $ir_arch_h $ir_emit_h" if $s eq 'ir_emit';
        $extra_deps .= " $ir_arch_h" if $s eq 'ir_ra' || $s eq 'ir_ra_fast';
        $rules .= <<"MAKE_FRAG";
$s\$(OBJ_EXT) : vendor/ir/$s.c vendor/ir/ir.h vendor/ir/ir_private.h$extra_deps
	\$(CC) -c $ir_cflags -o \$@ vendor/ir/$s.c

MAKE_FRAG
    }

    return $rules;
}
