#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include "jit_perl_offsets.h"
#include "jit_runtime.h"
#include "jit_codegen_ir.h"

MODULE = Perl::JIT		PACKAGE = Perl::JIT

PROTOTYPES: DISABLE

BOOT:
    jit_runtime_boot(aTHX);

bool
abi_ok()
    CODE:
        RETVAL = jit_runtime_abi_ok();
    OUTPUT:
        RETVAL

bool
verify_abi()
    CODE:
    {
        const char *abi_err = NULL;
        RETVAL = jit_verify_perl_abi(aTHX_ &abi_err);
        if (!RETVAL && abi_err) {
            Perl_warn(aTHX_ "Perl::JIT ABI verification failed: %s", abi_err);
        }
    }
    OUTPUT:
        RETVAL

bool
is_enabled()
    CODE:
        RETVAL = jit_runtime_is_enabled();
    OUTPUT:
        RETVAL

void
disable()
    CODE:
        jit_runtime_disable(aTHX);

bool
enable()
    CODE:
        RETVAL = jit_runtime_enable(aTHX);
    OUTPUT:
        RETVAL

void
CLONE(...)
    CODE:
        PERL_UNUSED_VAR(items);
        jit_runtime_clone();

SV *
stats()
    CODE:
    {
        JitStats s;
        HV *hv = newHV();
        jit_runtime_get_stats(&s);

        (void)hv_stores(hv, "abi_ok",                newSViv(s.abi_ok ? 1 : 0));
        (void)hv_stores(hv, "enabled",               newSViv(s.enabled ? 1 : 0));
        (void)hv_stores(hv, "disabled_threads",      newSVuv(s.disabled_threads));
        (void)hv_stores(hv, "threshold",             newSVuv(s.threshold));
        (void)hv_stores(hv, "max_code_bytes",        newSVuv(s.max_code_bytes));
#ifdef PERL_RC_STACK
        (void)hv_stores(hv, "rc_stack",              newSViv(1));
#else
        (void)hv_stores(hv, "rc_stack",              newSViv(0));
#endif
#ifdef MULTIPLICITY
        (void)hv_stores(hv, "multiplicity",          newSViv(1));
#else
        (void)hv_stores(hv, "multiplicity",          newSViv(0));
#endif
        (void)hv_stores(hv, "stack_off_size",        newSViv((IV)sizeof(Stack_off_t)));
        (void)hv_stores(hv, "rpeep_calls",           newSVuv(s.rpeep_calls));
        (void)hv_stores(hv, "opfree_calls",          newSVuv(s.opfree_calls));
        (void)hv_stores(hv, "candidates_registered", newSVuv(s.candidates_registered));
        (void)hv_stores(hv, "regions_compiled",      newSVuv(s.regions_compiled));
        (void)hv_stores(hv, "regions_rejected",      newSVuv(s.regions_rejected));
        (void)hv_stores(hv, "regions_disabled",      newSVuv(s.regions_disabled));
        (void)hv_stores(hv, "entry_bailouts",        newSVuv(s.entry_bailouts));
        (void)hv_stores(hv, "mid_deopts",            newSVuv(s.mid_deopts));
        (void)hv_stores(hv, "cold_exits",            newSVuv(s.cold_exits));
        (void)hv_stores(hv, "arena_bytes_mapped",    newSVuv(s.arena_bytes_mapped));
        (void)hv_stores(hv, "code_bytes_used",       newSVuv(s.code_bytes_used));
        RETVAL = newRV_noinc((SV *)hv);
    }
    OUTPUT:
        RETVAL

SV *
rejections()
    CODE:
    {
        JitRejectBucket buf[JIT_MAX_REJECT_BUCKETS];
        U32 n = jit_runtime_get_rejects(buf, JIT_MAX_REJECT_BUCKETS);
        AV *av = newAV();
        U32 i;
        for (i = 0; i < n; i++) {
            HV *hv = newHV();
            const char *opname = (buf[i].bad_op != OP_NULL && buf[i].bad_op < OP_max)
                                 ? PL_op_name[buf[i].bad_op] : "";
            (void)hv_stores(hv, "stage",  newSVpv(buf[i].stage ? buf[i].stage : "", 0));
            (void)hv_stores(hv, "reason", newSVpv(buf[i].reason ? buf[i].reason : "", 0));
            (void)hv_stores(hv, "op",     newSVpv(opname, 0));
            (void)hv_stores(hv, "count",  newSVuv(buf[i].count));
            (void)hv_stores(hv, "file",   newSVpv(buf[i].sample_file, 0));
            (void)hv_stores(hv, "line",   newSViv(buf[i].sample_line));
            av_push(av, newRV_noinc((SV *)hv));
        }
        RETVAL = newRV_noinc((SV *)av);
    }
    OUTPUT:
        RETVAL

void
_test_kernel_0a_croak(SV *sv, IV new_val, const char *msg)
    CODE:
    {
        JitKernel0AFn fn;
#ifdef PERL_RC_STACK
        const U32 expected_rc = 2; /* pad + argument stack */
#else
        const U32 expected_rc = 1;
#endif
        if (!jit_runtime_abi_ok()) {
            Perl_croak(aTHX_ "Perl::JIT ABI not ok");
        }
        if ((SvFLAGS(sv) & JIT_SV_WRITE_MASK) != JIT_SV_WRITE_IV_EXPECT
            || SvREFCNT(sv) != expected_rc) {
            Perl_croak(aTHX_ "Kernel 0A requires writable unaliased SVt_IV");
        }
        fn = jit_get_kernel_0a();
        if (!fn) {
            Perl_croak(aTHX_ "Failed to compile Kernel 0A");
        }
        fn(
#ifdef MULTIPLICITY
            aTHX_
#endif
            sv, new_val, msg
        );
    }
