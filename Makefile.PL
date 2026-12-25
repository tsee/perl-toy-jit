use strict;
use warnings;
use ExtUtils::MakeMaker;

WriteMakefile(
    NAME             => 'Perl::JIT',
    VERSION_FROM     => 'lib/Perl/JIT.pm',
    MIN_PERL_VERSION => '5.038000',
    ABSTRACT         => 'Incremental pure-C XS JIT compiler for Perl 5',
    AUTHOR           => 'Steffen Mueller',
    LICENSE          => 'perl_5',
    XS               => { 'src/JIT.xs' => 'JIT.c' },
    OBJECT           => 'JIT$(OBJ_EXT) jit_runtime$(OBJ_EXT)',
    INC              => '-Isrc',
    clean            => { FILES => 'JIT.c JIT.bs JIT.xsc jit_runtime$(OBJ_EXT)' },
);

sub MY::postamble {
    return <<'MAKE_FRAG';
JIT.c : src/JIT.xs
	$(XSUBPPRUN) $(XSPROTOARG) $(XSUBPPARGS) $(XSUBPP_EXTRA_ARGS) src/JIT.xs > JIT.xsc
	$(MV) JIT.xsc JIT.c

JIT$(OBJ_EXT) : src/jit_perl_offsets.h src/jit_runtime.h

jit_runtime$(OBJ_EXT) : src/jit_runtime.c src/jit_runtime.h src/jit_perl_offsets.h
	$(CCCMD) $(CCCDLFLAGS) "-I$(PERL_INC)" $(PASTHRU_DEFINE) $(DEFINE) src/jit_runtime.c
MAKE_FRAG
}
