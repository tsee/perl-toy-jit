#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <stdlib.h>
#include <string.h>

#include "jit_perl_offsets.h"

#if defined(__GNUC__) || defined(__clang__)
static U32
jit_atomic_load_u32(const U32 *p)
{
    return __atomic_load_n(p, __ATOMIC_ACQUIRE);
}
static void
jit_atomic_store_u32(U32 *p, U32 v)
{
    __atomic_store_n(p, v, __ATOMIC_RELEASE);
}
#else
static U32
jit_atomic_load_u32(const volatile U32 *p)
{
    return *p;
}
static void
jit_atomic_store_u32(volatile U32 *p, U32 v)
{
    *p = v;
}
#endif

static U32           jit_disabled_threads = 0;
static bool          jit_abi_ok           = FALSE;
static bool          jit_enabled          = FALSE;
static bool          jit_hooks_installed  = FALSE;
static peep_t        orig_rpeepp          = NULL;
static Perl_ophook_t orig_opfreehook      = NULL;
static UV            jit_rpeep_calls      = 0;
static UV            jit_opfree_calls     = 0;

#ifdef USE_ITHREADS
static perl_mutex    jit_table_mutex;
static bool          jit_mutex_inited     = FALSE;
#endif

#ifdef MULTIPLICITY
static PerlInterpreter *jit_owner_thx     = NULL;
#endif

static void
jit_rpeep(pTHX_ OP *o)
{
    if (orig_rpeepp) {
        orig_rpeepp(aTHX_ o);
    }
    if (!jit_abi_ok || !jit_enabled || jit_atomic_load_u32(&jit_disabled_threads)) {
        return;
    }
    jit_rpeep_calls++;
}

static void
jit_opfreehook(pTHX_ OP *o)
{
    if (jit_abi_ok) {
#ifdef USE_ITHREADS
        if (jit_mutex_inited) {
            MUTEX_LOCK(&jit_table_mutex);
            jit_opfree_calls++;
            MUTEX_UNLOCK(&jit_table_mutex);
        }
#else
        jit_opfree_calls++;
#endif
    }
    if (orig_opfreehook) {
        orig_opfreehook(aTHX_ o);
    }
}

static void
jit_atexit(pTHX_ void *ptr)
{
    PERL_UNUSED_ARG(ptr);
#ifdef MULTIPLICITY
    if (aTHX != jit_owner_thx) {
        return;
    }
#endif
    jit_enabled = FALSE;
    if (jit_hooks_installed) {
        if (PL_rpeepp == jit_rpeep) {
            PL_rpeepp = orig_rpeepp;
        }
        if (PL_opfreehook == jit_opfreehook) {
            PL_opfreehook = orig_opfreehook;
        }
        jit_hooks_installed = FALSE;
    }
}

MODULE = Perl::JIT		PACKAGE = Perl::JIT

PROTOTYPES: DISABLE

BOOT:
    {
        const char *abi_err = NULL;
        const char *disable_env = getenv("PERL_JIT_DISABLE");
#ifdef USE_ITHREADS
        if (!jit_mutex_inited) {
            MUTEX_INIT(&jit_table_mutex);
            jit_mutex_inited = TRUE;
        }
#endif
#ifdef MULTIPLICITY
        jit_owner_thx = aTHX;
#endif
        jit_abi_ok = jit_verify_perl_abi(aTHX_ &abi_err);
        if (!jit_abi_ok) {
            Perl_warn(aTHX_ "Perl::JIT disabled: ABI self-test failed (%s)",
                      abi_err ? abi_err : "unknown");
            jit_enabled = FALSE;
        }
        else if (disable_env && strcmp(disable_env, "1") == 0) {
            jit_enabled = FALSE;
        }
        else {
            orig_rpeepp = PL_rpeepp;
            PL_rpeepp   = jit_rpeep;
            orig_opfreehook = PL_opfreehook;
            PL_opfreehook   = jit_opfreehook;
            jit_hooks_installed = TRUE;
            jit_enabled = TRUE;
            Perl_call_atexit(aTHX_ jit_atexit, NULL);
        }
    }

bool
abi_ok()
    CODE:
        RETVAL = jit_abi_ok;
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
        RETVAL = (jit_abi_ok && jit_enabled && !jit_atomic_load_u32(&jit_disabled_threads));
    OUTPUT:
        RETVAL

void
disable()
    CODE:
        jit_enabled = FALSE;

bool
enable()
    CODE:
        if (!jit_abi_ok || jit_atomic_load_u32(&jit_disabled_threads)) {
            RETVAL = FALSE;
        }
        else {
            if (!jit_hooks_installed) {
                orig_rpeepp         = PL_rpeepp;
                PL_rpeepp           = jit_rpeep;
                orig_opfreehook     = PL_opfreehook;
                PL_opfreehook       = jit_opfreehook;
                jit_hooks_installed = TRUE;
                Perl_call_atexit(aTHX_ jit_atexit, NULL);
            }
            jit_enabled = TRUE;
            RETVAL = TRUE;
        }
    OUTPUT:
        RETVAL

void
CLONE(...)
    CODE:
        PERL_UNUSED_VAR(items);
        jit_atomic_store_u32(&jit_disabled_threads, 1);

SV *
stats()
    CODE:
    {
        HV *hv = newHV();
        UV opfree_snap;
#ifdef USE_ITHREADS
        if (jit_mutex_inited) {
            MUTEX_LOCK(&jit_table_mutex);
            opfree_snap = jit_opfree_calls;
            MUTEX_UNLOCK(&jit_table_mutex);
        }
        else {
            opfree_snap = jit_opfree_calls;
        }
#else
        opfree_snap = jit_opfree_calls;
#endif
        (void)hv_stores(hv, "abi_ok",           newSViv(jit_abi_ok ? 1 : 0));
        (void)hv_stores(hv, "enabled",          newSViv((jit_abi_ok && jit_enabled && !jit_atomic_load_u32(&jit_disabled_threads)) ? 1 : 0));
        (void)hv_stores(hv, "disabled_threads", newSVuv(jit_atomic_load_u32(&jit_disabled_threads)));
#ifdef PERL_RC_STACK
        (void)hv_stores(hv, "rc_stack",         newSViv(1));
#else
        (void)hv_stores(hv, "rc_stack",         newSViv(0));
#endif
#ifdef MULTIPLICITY
        (void)hv_stores(hv, "multiplicity",     newSViv(1));
#else
        (void)hv_stores(hv, "multiplicity",     newSViv(0));
#endif
        (void)hv_stores(hv, "stack_off_size",   newSViv((IV)sizeof(Stack_off_t)));
        (void)hv_stores(hv, "rpeep_calls",      newSVuv(jit_rpeep_calls));
        (void)hv_stores(hv, "opfree_calls",     newSVuv(opfree_snap));
        RETVAL = newRV_noinc((SV *)hv);
    }
    OUTPUT:
        RETVAL
