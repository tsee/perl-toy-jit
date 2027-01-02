package Perl::JIT;

our $VERSION = '0.001';

{
    my $loaded;
    if (!defined(&DynaLoader::dl_error) && defined(&DynaLoader::boot_DynaLoader)) {
        DynaLoader::boot_DynaLoader('DynaLoader');
    }
    if (defined &DynaLoader::dl_load_file) {
        my $ext = $^O eq 'darwin' ? 'bundle'
                : $^O eq 'MSWin32' ? 'dll'
                : 'so';
        for my $dir (@INC) {
            next if !defined($dir) || ref($dir);
            my $lib = "$dir/auto/Perl/JIT/JIT.$ext";
            if (-f $lib) {
                my $libref = DynaLoader::dl_load_file($lib, 0);
                if ($libref) {
                    my $sym = DynaLoader::dl_find_symbol($libref, 'boot_Perl__JIT');
                    if ($sym) {
                        my $boot = DynaLoader::dl_install_xsub(
                            'Perl::JIT::bootstrap', $sym, $lib
                        );
                        push(@DynaLoader::dl_librefs, $libref);
                        push(@DynaLoader::dl_modules, 'Perl::JIT');
                        push(@DynaLoader::dl_shared_objects, $lib);
                        $boot->('Perl::JIT', $VERSION);
                        $loaded = 1;
                        last;
                    }
                }
            }
        }
    }
    if (!$loaded) {
        require XSLoader;
        XSLoader::load('Perl::JIT', $VERSION);
    }
}

1;

__END__

=head1 NAME

Perl::JIT - Incremental pure-C XS JIT compiler for Perl 5

=head1 SYNOPSIS

  # Enable JIT compilation for a script from the command line:
  perl -MPerl::JIT script.pl
  
  # Or load it directly in Perl code:
  use Perl::JIT;
  
  if (Perl::JIT::is_enabled()) {
      my $stats = Perl::JIT::stats();
      printf "Compiled %u regions (%u bytes of native code)\n",
          $stats->{regions_compiled}, $stats->{code_bytes_used};
  }
  
  # Temporarily fall back to the Perl interpreter:
  Perl::JIT::disable();
  
  # Re-enable later in the same process:
  Perl::JIT::enable();

=head1 DESCRIPTION

C<Perl::JIT> is an experimental, incremental Just-In-Time (JIT) compiler for
Perl 5.44 and later, shipped as a standalone pure-C XS module without requiring
a forked Perl core.

It compiles hot Perl loops, C<map>/C<grep> blocks, and subroutines directly to
native machine code at runtime using the vendored C<dstogov/ir> C compiler
backend. Supported targets are 64-bit x86-64 and ARM64 (AArch64), including
macOS Apple Silicon W^X memory protection, across threaded (C<MULTIPLICITY>),
non-threaded (C<!MULTIPLICITY>), and reference-counted stack
(C<PERL_RC_STACK>) Perl builds.

C<Perl::JIT> is designed to be transparent: you load it with C<use Perl::JIT;>
or C<-MPerl::JIT>, and unmodified Perl code is profiled, compiled lazily when
hot, guarded at runtime, and seamlessly deoptimized back to the standard Perl
interpreter whenever an unsupported construct, edge case, or dynamic mutation
is encountered.

=head1 ARCHITECTURE OVERVIEW

C<Perl::JIT> operates as a lazy, speculative, multi-tier compilation pipeline
attached to Perl's existing optree execution model:

=over 4

=item 1. Candidate Discovery (C<PL_rpeepp>)

During Perl's post-peephole pass (C<PL_rpeepp>), C<Perl::JIT> scans newly
compiled optrees for eligible loop entries (C<OP_ENTERITER>, C<OP_ENTERLOOP>),
C<map>/C<grep> entries (C<OP_MAPSTART>, C<OP_GREPSTART>), and subroutine entry
ops. Candidate entry ops have their C<op_ppaddr> swapped to a lightweight
profiling trampoline while leaving the optree structure, flags, and child
links intact. C<PL_opfreehook> is chained to evict freed C<OP*> entries safely.

=item 2. Hotness Profiling

Each time a candidate entry op runs, its hit counter is incremented. Once the
counter reaches C<PERL_JIT_THRESHOLD> (default C<50>), compilation is
triggered. Candidates that are rejected immediately restore their original
C<op_ppaddr> so they incur zero further profiling overhead.

=item 3. Compilation Tiers

Hot regions are compiled through four specialized frontends sharing common SV
lowering primitives:

=over 4

=item *

B<Loop JIT>: Lowers post-peephole loop optrees into a small CFG-SSA
intermediate representation (Perl-IR) with type inference, dominator-tree GVN,
callee inlining, and loop-local unboxing before lowering to C<dstogov/ir>.

=item *

B<C<map>/C<grep> JIT>: Compiles C<map { ... } @list> and C<grep { ... } @list>
expressions directly to native code in void, scalar, and list contexts,
including multi-item C<map> bodies and Perl call-outs with C<$_>
synchronization and safe tail deoptimization.

=item *

B<Stateless Sub-JIT>: Compiles pure, leaf, and self-recursive subroutines and
accessors directly to C<dstogov/ir> with inline argument unboxing and fast
return helpers.

=item *

B<Stateful Sub-JIT>: Compiles 0-to-4-argument subroutines, methods, and
C<CvCLONED> closures -- including DAGs with outgoing Perl/JIT calls, lexicals,
and loop-wrapper routines -- both when invoked directly from compiled loops
and as standalone top-level C<entersub> targets.

=back

=item 4. Native Codegen & Direct Dispatch

C<dstogov/ir> performs SCCP, global code motion, instruction selection,
register allocation, and machine-code emission into a capped executable bump
arena (with W^X unprotect/flush/protect bracketing). The entry op's
C<op_ppaddr> is hot-swapped directly to the compiled function pointer for zero
hash-lookup dispatch overhead.

=item 5. Guards, Deoptimization & Adaptive Circuit-Breakers

Compiled code validates assumptions at entry and inline (SV type/flag masks,
reference counts, absence of magic/overloading, sub/MRO generation counters,
signal flags, and arithmetic overflow). When a guard fails, execution transfers
to a C deoptimization helper that reconstructs Perl's context stack, pad
lexicals, C<PL_curcop>, and operand stack, then resumes seamlessly in the Perl
interpreter.

To prevent deoptimization or bailout storms on highly dynamic workloads,
adaptive circuit-breakers automatically disable regions and restore their
original C<op_ppaddr> after repeated entry bailouts (16), mid-loop type-guard
deopts (16), high-rate loop cold exits (at least 64 at 50% or higher rate),
or stateful-sub deopt/bailout storms (16 consecutive deopts with zero native
completions, at least 32 deopts at 33% or higher rate, or at least 16 guard
bailouts at 50% or higher rate).

=back

=head1 SUPPORTED CONSTRUCTS

C<Perl::JIT> uses a strict opcode and flag whitelist. Unsupported operations
either cause a candidate region to fall back to the interpreter or compile as
cold side-exits/Perl call-outs when encountered on rare branches.

=over 4

=item * B<Loops, C<map> & C<grep>>

Integer range loops (C<for my $i (0 .. $n)>), C<for>/C<foreach> array and
list iteration (including C<keys %h>, list literals, C<reverse>, pre-declared
iterators, and default C<$_>), C<while>/C<for> loops, C<map>/C<grep> blocks
(in void, scalar, and list contexts, including multi-item C<map> outputs and
Perl call-outs), nested lexical blocks, C<last>/C<next>/C<redo>, loop-local
C<my> variables, and early C<return> from within compiled loops.

=item * B<Numeric & Bitwise Operations>

Unboxed 64-bit signed integer (C<IV>) and floating-point (C<NV>) arithmetic
with overflow guards, C<use integer> wrapping arithmetic, floored Perl modulo,
pre/post increment and decrement, comparisons, ternary/short-circuit boolean
expressions, C<//> (defined-or), and numeric bitwise/shift operators (C<&>,
C<|>, C<^>, C<~>, C<E<lt>E<lt>>, C<E<gt>E<gt>>).

=item * B<Strings & Regular Expressions>

Fast paths for C<length>, C<ord>, C<index>, C<substr>, C<uc>, C<lc>, C<join>,
C<sprintf>, string comparisons (C<eq>/C<ne>/C<lt>/C<le>/C<gt>/C<ge>),
concatenation and C<OP_MULTICONCAT>, ASCII C<tr///> (including C</r>, C</d>,
C</s>, C</c>), constant-replacement ASCII C<s///> (including C</g>, C</r>,
and anchors), ASCII character-class and general static/C<qr//> regex matches
(including C<m/\G.../gc>), C<pos()>, and regex capture variables (C<$1>..C<$99>,
C<$&>, C<$`>, C<$'>, C<$+>).

=item * B<Containers & Object-Oriented Perl>

Hash and array reads, writes, C<exists>, C<delete>, C<push>, C<pop>, C<shift>,
C<scalar(@a)>, C<$#a>, anonymous hash/array constructors (C<{...}>, C<[...]>),
C<bless>, Perl 5.44 C<feature 'class'> object fields (C<SVt_PVOBJ>), and
blessed-hash OO accessors/constructors.

=item * B<Calls, Closures & Type Intrinsics>

Pure-leaf and branching callee inlining (including C<OP_MULTIPARAM>
signatures, classic C<@_> unpacking, and constructor inlining), direct
loop-to-sub-JIT calls, general Perl call-outs with JMPENV exception safety,
2-entry inline polymorphic method caches (PICs), C<CvCLONED> closure
compilation with shared native code, and fast inline paths for C<isa> (with a
2-entry inline cache), C<blessed>, C<reftype>, C<ref>, and C<defined>.

=back

=head1 FUNCTIONS

C<Perl::JIT> does not export any functions; call them with the C<Perl::JIT::>
package prefix.

=over 4

=item C<Perl::JIT::is_enabled()>

Returns a boolean indicating whether JIT profiling, compilation, and execution
are currently active. Returns false if the ABI self-test failed, if
C<PERL_JIT_DISABLE=1> was set (and C<enable()> has not been called), if
C<disable()> was called, or if the JIT was permanently disabled due to
C<ithreads> / multiple interpreters.

=item C<Perl::JIT::disable()>

Disables JIT compilation and execution and restores the original C<op_ppaddr>
pointers on all registered ops. Safe to call at any time.

=item C<Perl::JIT::enable()>

Re-enables JIT hooks and re-attaches profiling or compiled C<op_ppaddr>
pointers. If the module was loaded with C<PERL_JIT_DISABLE=1>, this installs
the C<PL_rpeepp>, C<PL_opfreehook>, and interpreter-exit teardown hooks on
first call. Returns true on success, or false if the ABI check failed or
C<ithreads>/multi-interpreter mode permanently disabled the JIT.

=item C<Perl::JIT::abi_ok()>

Returns a boolean indicating whether the startup Perl ABI self-test passed.
If false, C<Perl::JIT> fails closed and remains disabled.

=item C<Perl::JIT::verify_abi()>

Runs the full Perl ABI struct-offset and build-flag verification self-test on
demand. Emits a warning describing any mismatch and returns a boolean.

=item C<Perl::JIT::stats()>

Returns a hash reference containing runtime configuration, Perl build flags,
and execution telemetry with the following keys:

=over 4

=item C<abi_ok>

Boolean (C<1> or C<0>): whether startup ABI verification succeeded.

=item C<enabled>

Boolean (C<1> or C<0>): whether the JIT is currently enabled.

=item C<disabled_threads>

Non-zero if the JIT was disabled because an C<ithreads> clone or second
interpreter was created.

=item C<threshold>

Current hotness threshold (hits before compilation).

=item C<max_code_bytes>

Maximum executable arena size in bytes.

=item C<rc_stack>

Boolean (C<1> or C<0>): whether Perl was built with C<PERL_RC_STACK>.

=item C<multiplicity>

Boolean (C<1> or C<0>): whether Perl was built with C<MULTIPLICITY>.

=item C<stack_off_size>

Size in bytes of Perl's C<Stack_off_t> type.

=item C<rpeep_calls>

Number of post-peephole (C<PL_rpeepp>) scans processed.

=item C<opfree_calls>

Number of C<PL_opfreehook> callbacks observed.

=item C<candidates_registered>

Total loop and subroutine entry ops registered for profiling.

=item C<regions_compiled>

Total regions successfully compiled to native machine code.

=item C<regions_rejected>

Total compilation attempts rejected (restored to interpreter execution).

=item C<regions_disabled>

Total compiled regions disabled at runtime by adaptive circuit-breakers.

=item C<entry_bailouts>

Total entry-guard bailouts falling back to the original Perl op.

=item C<mid_deopts>

Total mid-execution deoptimizations (type guards, arithmetic overflow, or
pending signals).

=item C<cold_exits>

Total planned cold-branch side exits back to the interpreter.

=item C<arena_bytes_mapped>

Total executable arena bytes mapped from the operating system.

=item C<code_bytes_used>

Total bytes of emitted native machine code in the arena.

=back

=item C<Perl::JIT::rejections()>

Returns an array reference of hash references summarizing why candidate
regions were rejected during compilation (up to 512 distinct buckets). Each
entry has the keys C<stage>, C<reason>, C<op> (opcode name or empty string),
C<count>, C<file> (sample filename), and C<line> (sample line number).

=back

=head1 ENVIRONMENT VARIABLES

All runtime environment variables are read when C<Perl::JIT> boots (except
C<PERL_JIT_PROFILE_DIR>, which is read at interpreter exit):

=over 4

=item C<PERL_JIT_DISABLE>

When set to C<1>, prevents C<Perl::JIT> from installing its hooks at startup
(leaving C<is_enabled()> false unless C<Perl::JIT::enable()> is later called).

=item C<PERL_JIT_THRESHOLD>

Integer between C<1> and C<1000000> (default C<50>) setting the number of
entry executions required before a candidate loop or subroutine is compiled.

=item C<PERL_JIT_MAX_CODE_MB>

Integer between C<1> and C<1024> (default C<32>) capping the total executable
code arena mapped by the JIT, in megabytes (MiB).

=item C<PERL_JIT_TRACE>

Comma- or whitespace-separated list of diagnostic trace channels written to
C<STDERR>:

=over 4

=item C<compile> -- log compiled region labels, addresses, and byte sizes.

=item C<reject> -- log candidate rejection stage, reason, op, and location.

=item C<deopt> -- log mid-execution deoptimizations and adaptive disables.

=item C<bailout> -- log entry-guard bailouts.

=item C<ir> -- dump Perl-IR CFG-SSA prior to lowering.

=item C<ir_low> -- dump lowered C<dstogov/ir> CFG, rules, and registers.

=item C<asm> -- dump emitted native machine code bytes in hex.

=item C<perf> -- register compiled region symbols for Linux C<perf> maps.

=item C<all> -- enable all trace channels above.

=back

=item C<PERL_JIT_FILTER>

Optional substring filter (up to 159 bytes) applied to filenames and region
labels for C<PERL_JIT_TRACE> logging. This filters trace output only; it does
not restrict which regions are compiled.

=item C<PERL_JIT_PROFILE_DIR>

If set to an existing directory path, writes a JSON telemetry report to
C<E<lt>dirE<gt>/jit-E<lt>pidE<gt>.json> at interpreter exit containing runtime
C<stats> counters and aggregated C<rejections>.

=back

=head1 CAVEATS AND LIMITATIONS

=over 4

=item * B<Experimental Status>

C<Perl::JIT> is experimental software under active development. Internal IR,
diagnostics, and compilation heuristics may change between releases.

=item * B<Perl Version & Platform Support>

Requires Perl 5.44 or newer on 64-bit x86-64 or ARM64 (AArch64) platforms.
Startup ABI verification fails closed if internal core struct layouts do not
match expectations.

=item * B<Debugger & Taint Mode>

Compiled regions automatically guard against the Perl debugger (C<PL_perldb> /
C<-d>) and taint mode (C<PL_tainting> / C<-T>), falling back transparently to
the Perl interpreter whenever either is active.

=item * B<Threads & Multiple Interpreters>

Creating an C<ithreads> thread (via C<CLONE>) or booting C<Perl::JIT> in a
second interpreter under C<MULTIPLICITY> permanently disables the JIT for the
lifetime of the process and falls back safely to the Perl interpreter.

=item * B<Magic, Tied Variables & Overloading>

Variables carrying get/set/random magic, tied containers, overloaded objects,
and unusual SV states are detected by runtime guards and transparently
deoptimized to the Perl interpreter so exact Perl semantics are preserved.

=item * B<Cold Startup vs. Steady-State Performance>

Although C<Perl::JIT> uses a lean zero-dependency XS loader and lazy
compilation to minimize startup overhead, short-lived scripts that never warm
hot loops or functions may see little benefit or slight compilation overhead
compared to steady-state workloads.

=back

=head1 SEE ALSO

=over 4

=item * L<https://github.com/dstogov/ir> -- The pure-C JIT compiler backend
vendored by C<Perl::JIT>.

=item * F<docs/INDEX.md> in the distribution repository -- Architecture specs,
Perl-IR/deoptimization protocol, ABI verification rules, and benchmark design.

=back

=head1 AUTHOR

Steffen Mueller

=head1 LICENSE

This library is free software; you can redistribute it and/or modify it under
the same terms as Perl itself.

=cut
