#ifndef PERL_JIT_PERL_OFFSETS_H
#define PERL_JIT_PERL_OFFSETS_H

#include "EXTERN.h"
#include "perl.h"
#include <stddef.h>

#if IVSIZE != 8 || NVSIZE != 8
#  error "Perl::JIT M0/M1 requires 64-bit IV and IEEE-754 double NV"
#endif

/* Uniform SV offsets (valid across SVt_IV, SVt_PVIV, SVt_NV, SVt_PVNV, SVt_PVMG) */
#define JIT_OFF_SV_ANY        offsetof(SV, sv_any)
#define JIT_OFF_SV_REFCNT     offsetof(SV, sv_refcnt)
#define JIT_OFF_SV_FLAGS      offsetof(SV, sv_flags)
#define JIT_OFF_XPVIV_IV      offsetof(XPVIV, xiv_u.xivu_iv)
#define JIT_OFF_XPVNV_NV      offsetof(XPVNV, xnv_u.xnv_nv)

/* Container & object offsets (M2+) */
#define JIT_OFF_SV_RV         offsetof(SV, sv_u.svu_rv)
#define JIT_OFF_SV_PVX        offsetof(SV, sv_u.svu_pv)
#define JIT_OFF_XPV_CUR       offsetof(XPV, xpv_cur)
#define JIT_OFF_XPV_LEN       offsetof(XPV, xpv_len_u.xpvlenu_len)
#define JIT_OFF_AV_ARRAY      offsetof(AV, sv_u.svu_array)
#define JIT_OFF_XPVAV_FILL    offsetof(XPVAV, xav_fill)
#define JIT_OFF_HV_ARRAY      offsetof(HV, sv_u.svu_hash)
#define JIT_OFF_XPVHV_MAX     offsetof(XPVHV, xhv_max)
#define JIT_OFF_HE_NEXT       offsetof(HE, hent_next)
#define JIT_OFF_HE_HEK        offsetof(HE, hent_hek)
#define JIT_OFF_HE_VAL        offsetof(HE, he_valu.hent_val)
#define JIT_OFF_HEK_HASH      offsetof(HEK, hek_hash)
#define JIT_OFF_XPVMG_STASH   offsetof(XPVMG, xmg_stash)
#define JIT_OFF_GV_GP         offsetof(GV, sv_u.svu_gp)
#define JIT_OFF_GP_CV         offsetof(GP, gp_cv)
#define JIT_OFF_GP_CVGEN      offsetof(GP, gp_cvgen)
#define JIT_OFF_XPVCV_ROOT    offsetof(XPVCV, xcv_root_u.xcv_root)
#define JIT_OFF_XPVCV_DEPTH   offsetof(XPVCV, xcv_depth)
#define JIT_OFF_XPVCV_FLAGS   offsetof(XPVCV, xcv_flags)
#define JIT_OFF_XPVCV_PADLIST offsetof(XPVCV, xcv_padlist_u.xcv_padlist)
#define JIT_OFF_PADLIST_MAX       offsetof(PADLIST, xpadl_max)
#define JIT_OFF_PADLIST_ARR       offsetof(PADLIST, xpadl_arr.xpadlarr_alloc)
#define JIT_OFF_MROMETA_CACHE_GEN offsetof(struct mro_meta, cache_gen)
#define JIT_OFF_MROMETA_PKG_GEN   offsetof(struct mro_meta, pkg_gen)

#ifdef ObjectFIELDS
#  define JIT_OFF_XPVOBJ_MAXFIELD offsetof(XPVOBJ, xobject_maxfield)
#  define JIT_OFF_XPVOBJ_FIELDS   offsetof(XPVOBJ, xobject_fields)
#endif

#ifdef PERL_RC_STACK
#  define JIT_OFF_SI_NONRC_BASE offsetof(PERL_SI, si_stack_nonrc_base)
#endif

/* MULTIPLICITY-agnostic interpreter field size, offset, and C pointer access */
#ifdef MULTIPLICITY
#  define JIT_PL_FIELD_SIZE(field)   sizeof(((PerlInterpreter *)0)->I##field)
#  define JIT_PL_FIELD_OFFSET(field) offsetof(PerlInterpreter, I##field)
#  define JIT_C_PL_FIELD_PTR(field) \
       ((const void *)((const char *)(aTHX) + JIT_PL_FIELD_OFFSET(field)))
#else
#  define JIT_PL_FIELD_SIZE(field)   sizeof(PL_##field)
#  define JIT_C_PL_FIELD_PTR(field)  ((const void *)&PL_##field)
#endif

/* Exact field-width compile-time assertions */
STATIC_ASSERT_DECL(sizeof(((SV *)0)->sv_flags)  == 4);
STATIC_ASSERT_DECL(sizeof(((SV *)0)->sv_refcnt) == 4);
STATIC_ASSERT_DECL(sizeof(void *)               == 8);
STATIC_ASSERT_DECL(sizeof(Stack_off_t) == 4 || sizeof(Stack_off_t) == 8);
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(perldb)         == 4);
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(sig_pending)    == 4);
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(sub_generation) == 4);
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(tmps_ix)     == 8);
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(tmps_floor)  == 8);
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(curpm)       == 8);
#ifndef NO_TAINT_SUPPORT
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(tainting)    == 1);
#endif
#ifdef PERL_RC_STACK
STATIC_ASSERT_DECL(sizeof(((PERL_SI *)0)->si_stack_nonrc_base) == 4);
#endif
STATIC_ASSERT_DECL(offsetof(XPVIV, xiv_u.xivu_iv) == offsetof(XPVNV, xiv_u.xivu_iv));
STATIC_ASSERT_DECL(sizeof(((XPVAV *)0)->xav_fill) == 8);
STATIC_ASSERT_DECL(sizeof(((XPVHV *)0)->xhv_max) == 8);
STATIC_ASSERT_DECL(sizeof(((HEK *)0)->hek_hash) == 4);
#ifdef ObjectFIELDS
STATIC_ASSERT_DECL(sizeof(SSize_t) == 8);
STATIC_ASSERT_DECL(sizeof(((XPVOBJ *)0)->xobject_maxfield) == sizeof(SSize_t));
#endif
STATIC_ASSERT_DECL(sizeof(((XPV *)0)->xpv_cur) == 8);
STATIC_ASSERT_DECL(sizeof(((XPV *)0)->xpv_len_u.xpvlenu_len) == 8);
STATIC_ASSERT_DECL(sizeof(((GP *)0)->gp_cvgen) == 4);
STATIC_ASSERT_DECL(sizeof(((XPVCV *)0)->xcv_depth) == 4);
STATIC_ASSERT_DECL(sizeof(((XPVCV *)0)->xcv_flags) == 4);
STATIC_ASSERT_DECL(sizeof(((PADLIST *)0)->xpadl_max) == 8);
STATIC_ASSERT_DECL(sizeof(((struct mro_meta *)0)->cache_gen) == 4);
STATIC_ASSERT_DECL(sizeof(((struct mro_meta *)0)->pkg_gen)   == 4);
STATIC_ASSERT_DECL(sizeof(HE *) == 8);
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(comppad) == 8);
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(curpad)  == 8);
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(curcop)  == 8);
STATIC_ASSERT_DECL(JIT_PL_FIELD_SIZE(op)      == 8);

/* Verified SvFLAGS read & write bitmasks */
#define JIT_SV_READ_IV_MASK   (SVf_IOK | SVf_IVisUV | SVf_ROK | SVs_GMG)
#define JIT_SV_READ_IV_EXPECT (SVf_IOK)

#define JIT_SV_READ_BOUND_IV_MASK \
    (SVf_IOK | SVf_NOK | SVf_IVisUV | SVf_ROK | SVs_GMG | SVs_OBJECT | SVs_RMG)
#define JIT_SV_READ_BOUND_IV_EXPECT (SVf_IOK)

#define JIT_SV_READ_NV_MASK   (SVf_NOK | SVf_ROK | SVs_GMG)
#define JIT_SV_READ_NV_EXPECT (SVf_NOK)

#define JIT_SV_READ_PV_MASK   (SVf_POK | SVs_GMG | SVf_ROK | SVf_UTF8)
#define JIT_SV_READ_PV_EXPECT (SVf_POK)

#define JIT_SV_WRITE_PV_MASK \
    (SVf_POK | SVp_POK | SVf_IOK | SVf_NOK | SVp_IOK | SVp_NOK | SVf_ROK \
     | SVf_UTF8 | SVf_IsCOW | SVf_FAKE | SVf_OOK | SVf_READONLY | SVf_PROTECT \
     | SVs_GMG | SVs_SMG | SVs_RMG | SVs_PADSTALE)
#define JIT_SV_WRITE_PV_EXPECT (SVf_POK | SVp_POK)

#define JIT_SV_WRITE_MASK       0xFFFFFFFFU
#define JIT_SV_WRITE_IV_EXPECT  (SVt_IV | SVf_IOK | SVp_IOK)
#define JIT_SV_WRITE_NV_EXPECT  (SVt_NV | SVf_NOK | SVp_NOK)
#define JIT_SV_WRITE_FLAGS_MASK (~((U32)SVTYPEMASK))
#define JIT_SV_WRITE_IV_FLAGS   (SVf_IOK | SVp_IOK)
#define JIT_SV_WRITE_NV_FLAGS   (SVf_NOK | SVp_NOK)

#define JIT_AV_PLAIN_MASK (SVTYPEMASK | SVs_RMG | SVs_GMG | SVf_ROK | SVpav_REAL)
#define JIT_AV_PLAIN_EXPECT (SVt_PVAV | SVpav_REAL)
#define JIT_AV_WRITE_MASK \
    (SVTYPEMASK | SVs_RMG | SVs_GMG | SVs_SMG | SVf_ROK | SVf_READONLY | SVpav_REAL)
#define JIT_AV_WRITE_EXPECT (SVt_PVAV | SVpav_REAL)
#define JIT_HV_PLAIN_MASK \
    (SVTYPEMASK | SVs_RMG | SVs_GMG | SVs_SMG | SVf_ROK | SVf_READONLY | SVphv_SHAREKEYS)
#define JIT_HV_PLAIN_EXPECT (SVt_PVHV | SVphv_SHAREKEYS)

PERL_STATIC_INLINE bool
jit_sv_flags_writable_iv(U32 f)
{
    U32 svt = f & SVTYPEMASK;
    return (f & JIT_SV_WRITE_FLAGS_MASK) == JIT_SV_WRITE_IV_FLAGS
        && (svt == SVt_IV || svt == SVt_PVIV || svt == SVt_PVNV);
}

PERL_STATIC_INLINE bool
jit_sv_flags_writable_nv(U32 f)
{
    U32 svt = f & SVTYPEMASK;
    return (f & JIT_SV_WRITE_FLAGS_MASK) == JIT_SV_WRITE_NV_FLAGS
        && (svt == SVt_NV || svt == SVt_PVNV);
}

/* Uniform SvANY C-side address helpers for ABI verification */
#define JIT_C_SV_IV_PTR(sv) \
    ((const void *)((const char *)SvANY(sv) + JIT_OFF_XPVIV_IV))
#define JIT_C_SV_NV_PTR(sv) \
    ((const void *)((const char *)SvANY(sv) + JIT_OFF_XPVNV_NV))

PERL_STATIC_INLINE bool
jit_verify_perl_abi(pTHX_ const char **err_out)
{
    SV *sv_iv    = NULL;
    SV *sv_pviv  = NULL;
    SV *sv_nv    = NULL;
    SV *sv_pvnv  = NULL;
    SV *sv_trunc = NULL;
    SV *sv_uv    = NULL;
    AV *av       = NULL;
    HV *hv       = NULL;
    SV *rv       = NULL;
    CV *cv_chk   = NULL;
#ifdef ObjectFIELDS
    SV *obj      = NULL;
#endif
    bool ok      = TRUE;
    const char *err = NULL;

    /* 1. SVt_IV */
    sv_iv = newSViv(123456789LL);
    if ((const void *)((const char *)sv_iv + JIT_OFF_SV_ANY) != (const void *)&SvANY(sv_iv)
        || (const void *)((const char *)sv_iv + JIT_OFF_SV_REFCNT) != (const void *)&SvREFCNT(sv_iv)
        || (const void *)((const char *)sv_iv + JIT_OFF_SV_FLAGS) != (const void *)&SvFLAGS(sv_iv)
        || JIT_C_SV_IV_PTR(sv_iv) != (const void *)&SvIVX(sv_iv)
        || (SvFLAGS(sv_iv) & JIT_SV_READ_IV_MASK) != JIT_SV_READ_IV_EXPECT
        || (SvFLAGS(sv_iv) & JIT_SV_READ_BOUND_IV_MASK) != JIT_SV_READ_BOUND_IV_EXPECT
        || (SvFLAGS(sv_iv) & JIT_SV_WRITE_MASK) != JIT_SV_WRITE_IV_EXPECT) {
        err = "SVt_IV layout or flags mismatch";
        ok = FALSE;
        goto cleanup;
    }

    /* 2. SVt_PVIV dualvar ("42" + SvIV), plus PVX/XPV_CUR/XPV_LEN and recycled SVt_PVIV */
    sv_pviv = newSVpvs("42");
    if (SvPVX(sv_pviv) != *(char * const *)((const char *)sv_pviv + JIT_OFF_SV_PVX)
        || SvCUR(sv_pviv) != *(const STRLEN *)((const char *)SvANY(sv_pviv) + JIT_OFF_XPV_CUR)
        || SvLEN(sv_pviv) != *(const STRLEN *)((const char *)SvANY(sv_pviv) + JIT_OFF_XPV_LEN)
        || (SvFLAGS(sv_pviv) & JIT_SV_WRITE_PV_MASK) != JIT_SV_WRITE_PV_EXPECT) {
        err = "SV PVX / XPV_CUR / XPV_LEN layout mismatch";
        ok = FALSE;
        goto cleanup;
    }
    if (SvIV(sv_pviv) != 42
        || SvTYPE(sv_pviv) != SVt_PVIV
        || JIT_C_SV_IV_PTR(sv_pviv) != (const void *)&SvIVX(sv_pviv)
        || (SvFLAGS(sv_pviv) & JIT_SV_READ_IV_MASK) != JIT_SV_READ_IV_EXPECT
        || (SvFLAGS(sv_pviv) & JIT_SV_READ_BOUND_IV_MASK) != JIT_SV_READ_BOUND_IV_EXPECT
        || (SvFLAGS(sv_pviv) & JIT_SV_WRITE_MASK) == JIT_SV_WRITE_IV_EXPECT) {
        err = "SVt_PVIV layout or flags mismatch";
        ok = FALSE;
        goto cleanup;
    }
    sv_setiv(sv_pviv, 7);
    if (!jit_sv_flags_writable_iv(SvFLAGS(sv_pviv))
        || JIT_C_SV_IV_PTR(sv_pviv) != (const void *)&SvIVX(sv_pviv)) {
        err = "recycled SVt_PVIV write flags or offset mismatch";
        ok = FALSE;
        goto cleanup;
    }

    /* 3. SVt_NV */
    sv_nv = newSVnv(3.25);
    if (JIT_C_SV_NV_PTR(sv_nv) != (const void *)&SvNVX(sv_nv)
        || (SvFLAGS(sv_nv) & JIT_SV_READ_NV_MASK) != JIT_SV_READ_NV_EXPECT
        || (SvFLAGS(sv_nv) & JIT_SV_WRITE_MASK) != JIT_SV_WRITE_NV_EXPECT) {
        err = "SVt_NV layout or flags mismatch";
        ok = FALSE;
        goto cleanup;
    }

    /* 4. SVt_PVNV dualvar ("3.5" + SvNV), plus clean recycled SVt_PVNV */
    sv_pvnv = newSVpvs("3.5");
    if (SvNV(sv_pvnv) != 3.5
        || SvTYPE(sv_pvnv) < SVt_PVNV
        || JIT_C_SV_NV_PTR(sv_pvnv) != (const void *)&SvNVX(sv_pvnv)
        || (SvFLAGS(sv_pvnv) & JIT_SV_READ_NV_MASK) != JIT_SV_READ_NV_EXPECT
        || (SvFLAGS(sv_pvnv) & JIT_SV_WRITE_MASK) == JIT_SV_WRITE_NV_EXPECT) {
        err = "SVt_PVNV layout or flags mismatch";
        ok = FALSE;
        goto cleanup;
    }
    sv_setnv(sv_pvnv, 2.5);
    if (!jit_sv_flags_writable_nv(SvFLAGS(sv_pvnv))
        || JIT_C_SV_NV_PTR(sv_pvnv) != (const void *)&SvNVX(sv_pvnv)) {
        err = "recycled SVt_PVNV write flags or offset mismatch";
        ok = FALSE;
        goto cleanup;
    }

    /* 5. Truncated float 1.5 (SVp_IOK only after SvIV) must be rejected by IV read masks */
    sv_trunc = newSVnv(1.5);
    if (SvIV(sv_trunc) != 1
        || (SvFLAGS(sv_trunc) & JIT_SV_READ_IV_MASK) == JIT_SV_READ_IV_EXPECT
        || (SvFLAGS(sv_trunc) & JIT_SV_READ_BOUND_IV_MASK) == JIT_SV_READ_BOUND_IV_EXPECT) {
        err = "truncated float 1.5 was not rejected by IV read mask";
        ok = FALSE;
        goto cleanup;
    }

    /* 6. UV_MAX must be rejected by signed IV read masks */
    sv_uv = newSVuv(UV_MAX);
    if ((SvFLAGS(sv_uv) & JIT_SV_READ_IV_MASK) == JIT_SV_READ_IV_EXPECT
        || (SvFLAGS(sv_uv) & JIT_SV_READ_BOUND_IV_MASK) == JIT_SV_READ_BOUND_IV_EXPECT) {
        err = "UV_MAX was not rejected by IV read mask";
        ok = FALSE;
        goto cleanup;
    }

    /* 7. AV & HV offsets */
    av = newAV();
    av_push(av, newSViv(1));
    if ((const void *)((const char *)av + JIT_OFF_AV_ARRAY) != (const void *)&AvARRAY(av)
        || (const void *)((const char *)SvANY(av) + JIT_OFF_XPVAV_FILL) != (const void *)&AvFILLp(av)) {
        err = "SVt_PVAV layout mismatch";
        ok = FALSE;
        goto cleanup;
    }

    hv = newHV();
    (void)hv_stores(hv, "k", newSViv(1));
    {
        HV *stash = gv_stashpvs("Perl::JIT", 0);
        sv_bless(rv = newRV_inc((SV *)hv), stash ? stash : PL_defstash);
    }
    if ((const void *)((const char *)hv + JIT_OFF_HV_ARRAY) != (const void *)&HvARRAY(hv)
        || (const void *)((const char *)SvANY(hv) + JIT_OFF_XPVHV_MAX) != (const void *)&HvMAX(hv)
        || (const void *)((const char *)SvANY(hv) + JIT_OFF_XPVMG_STASH) != (const void *)&SvSTASH(hv)
        || (const void *)((const char *)rv + JIT_OFF_SV_RV) != (const void *)&SvRV(rv)
        || (SvFLAGS(hv) & JIT_HV_PLAIN_MASK) != JIT_HV_PLAIN_EXPECT
        || (SvFLAGS(av) & JIT_AV_PLAIN_MASK) != JIT_AV_PLAIN_EXPECT
        || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT) {
        err = "SVt_PVHV / RV / AV flags or layout mismatch";
        ok = FALSE;
        goto cleanup;
    }
    SvREADONLY_on((SV *)av);
    if ((SvFLAGS((SV *)av) & JIT_AV_WRITE_MASK) == JIT_AV_WRITE_EXPECT) {
        err = "readonly AV (SVf_READONLY) was not rejected by JIT_AV_WRITE_MASK";
        ok = FALSE;
        goto cleanup;
    }
    SvREADONLY_off((SV *)av);
    {
        HE **bkt = HvARRAY(hv);
        HE *he = NULL;
        Size_t i;
        if (bkt) {
            for (i = 0; i <= HvMAX(hv); i++) {
                if (bkt[i]) {
                    he = bkt[i];
                    break;
                }
            }
        }
        if (!he
            || (const void *)((const char *)he + JIT_OFF_HE_NEXT) != (const void *)&HeNEXT(he)
            || (const void *)((const char *)he + JIT_OFF_HE_HEK) != (const void *)&HeKEY_hek(he)
            || (const void *)((const char *)he + JIT_OFF_HE_VAL) != (const void *)&HeVAL(he)
            || (const void *)((const char *)HeKEY_hek(he) + JIT_OFF_HEK_HASH) != (const void *)&HeKEY_hek(he)->hek_hash) {
            err = "HE / HEK layout mismatch";
            ok = FALSE;
            goto cleanup;
        }
        SvREADONLY_on(hv);
        if ((SvFLAGS((SV *)hv) & JIT_HV_PLAIN_MASK) == JIT_HV_PLAIN_EXPECT) {
            err = "restricted HV (SVf_READONLY) was not rejected by JIT_HV_PLAIN_MASK";
            ok = FALSE;
            goto cleanup;
        }
        SvREADONLY_off(hv);
    }

#ifdef ObjectFIELDS
    /* 8. SVt_PVOBJ offsets */
    obj = newSV_type(SVt_PVOBJ);
    if ((const void *)((const char *)SvANY(obj) + JIT_OFF_XPVOBJ_MAXFIELD) != (const void *)&ObjectMAXFIELD(obj)
        || (const void *)((const char *)SvANY(obj) + JIT_OFF_XPVOBJ_FIELDS) != (const void *)&ObjectFIELDS(obj)) {
        err = "SVt_PVOBJ layout mismatch";
        ok = FALSE;
        goto cleanup;
    }
#endif

    /* 8b. GV / GP / CV / PADLIST offsets */
    cv_chk = (CV *)newSV_type(SVt_PVCV);
    if (!PL_defgv || !isGV_with_GP(PL_defgv) || !GvGP(PL_defgv)
        || (const void *)((const char *)PL_defgv + JIT_OFF_GV_GP) != (const void *)&PL_defgv->sv_u.svu_gp
        || (const void *)((const char *)GvGP(PL_defgv) + JIT_OFF_GP_CV) != (const void *)&GvGP(PL_defgv)->gp_cv
        || (const void *)((const char *)GvGP(PL_defgv) + JIT_OFF_GP_CVGEN) != (const void *)&GvGP(PL_defgv)->gp_cvgen
        || (const void *)((const char *)SvANY(cv_chk) + JIT_OFF_XPVCV_ROOT) != (const void *)&CvROOT(cv_chk)
        || (const void *)((const char *)SvANY(cv_chk) + JIT_OFF_XPVCV_DEPTH) != (const void *)&CvDEPTH(cv_chk)
        || (const void *)((const char *)SvANY(cv_chk) + JIT_OFF_XPVCV_FLAGS) != (const void *)&CvFLAGS(cv_chk)
        || (const void *)((const char *)SvANY(cv_chk) + JIT_OFF_XPVCV_PADLIST) != (const void *)&CvPADLIST(cv_chk)
        || (PL_defstash && HvMROMETA(PL_defstash)
            && ((const void *)((const char *)HvMROMETA(PL_defstash) + JIT_OFF_MROMETA_CACHE_GEN)
                != (const void *)&HvMROMETA(PL_defstash)->cache_gen
                || (const void *)((const char *)HvMROMETA(PL_defstash) + JIT_OFF_MROMETA_PKG_GEN)
                != (const void *)&HvMROMETA(PL_defstash)->pkg_gen))
        || (PL_main_cv && CvPADLIST(PL_main_cv)
            && ((const void *)((const char *)CvPADLIST(PL_main_cv) + JIT_OFF_PADLIST_MAX)
                != (const void *)&PadlistMAX(CvPADLIST(PL_main_cv))
                || (const void *)((const char *)CvPADLIST(PL_main_cv) + JIT_OFF_PADLIST_ARR)
                != (const void *)&PadlistARRAY(CvPADLIST(PL_main_cv))))) {
        err = "GV / GP / XPVCV / PADLIST layout mismatch";
        ok = FALSE;
        goto cleanup;
    }

    /* 9. Interpreter field addresses */
    if (JIT_C_PL_FIELD_PTR(curpad) != (const void *)&PL_curpad
        || JIT_C_PL_FIELD_PTR(comppad) != (const void *)&PL_comppad
        || JIT_C_PL_FIELD_PTR(curcop) != (const void *)&PL_curcop
        || JIT_C_PL_FIELD_PTR(op) != (const void *)&PL_op
        || JIT_C_PL_FIELD_PTR(sig_pending) != (const void *)&PL_sig_pending
        || JIT_C_PL_FIELD_PTR(sub_generation) != (const void *)&PL_sub_generation
        || JIT_C_PL_FIELD_PTR(perldb) != (const void *)&PL_perldb
        || JIT_C_PL_FIELD_PTR(stack_sp) != (const void *)&PL_stack_sp
        || JIT_C_PL_FIELD_PTR(stack_base) != (const void *)&PL_stack_base
        || JIT_C_PL_FIELD_PTR(markstack_ptr) != (const void *)&PL_markstack_ptr
        || JIT_C_PL_FIELD_PTR(tmps_ix) != (const void *)&PL_tmps_ix
        || JIT_C_PL_FIELD_PTR(tmps_floor) != (const void *)&PL_tmps_floor
        || JIT_C_PL_FIELD_PTR(curstack) != (const void *)&PL_curstack
        || JIT_C_PL_FIELD_PTR(curstackinfo) != (const void *)&PL_curstackinfo
        || JIT_C_PL_FIELD_PTR(sv_no) != (const void *)&PL_sv_no
#ifndef NO_TAINT_SUPPORT
        || JIT_C_PL_FIELD_PTR(tainting) != (const void *)&PL_tainting
#endif
    ) {
        err = "PerlInterpreter field offset mismatch";
        ok = FALSE;
        goto cleanup;
    }

#ifdef PERL_RC_STACK
    if ((const void *)((const char *)PL_curstackinfo + JIT_OFF_SI_NONRC_BASE)
        != (const void *)&PL_curstackinfo->si_stack_nonrc_base) {
        err = "PERL_SI si_stack_nonrc_base offset mismatch";
        ok = FALSE;
        goto cleanup;
    }
    if (!PL_curstack || !(SvFLAGS(PL_curstack) & SVpav_REAL)) {
        err = "PERL_RC_STACK build loaded into non-RC-stack perl (PL_curstack lacks SVpav_REAL)";
        ok = FALSE;
        goto cleanup;
    }
#else
    if (!PL_curstack || (SvFLAGS(PL_curstack) & SVpav_REAL)) {
        err = "non-RC-stack build loaded into PERL_RC_STACK perl (PL_curstack has SVpav_REAL)";
        ok = FALSE;
        goto cleanup;
    }
#endif

cleanup:
    if (sv_iv)    SvREFCNT_dec(sv_iv);
    if (sv_pviv)  SvREFCNT_dec(sv_pviv);
    if (sv_nv)    SvREFCNT_dec(sv_nv);
    if (sv_pvnv)  SvREFCNT_dec(sv_pvnv);
    if (sv_trunc) SvREFCNT_dec(sv_trunc);
    if (sv_uv)    SvREFCNT_dec(sv_uv);
    if (av)       SvREFCNT_dec((SV *)av);
    if (rv)       SvREFCNT_dec(rv);
    if (hv)       SvREFCNT_dec((SV *)hv);
    if (cv_chk)   SvREFCNT_dec((SV *)cv_chk);
#ifdef ObjectFIELDS
    if (obj)      SvREFCNT_dec(obj);
#endif
    if (err_out) *err_out = err;
    return ok;
}

/* Zero-allocation startup ABI check used by BOOT: */
PERL_STATIC_INLINE bool
jit_verify_perl_abi_fast(pTHX_ const char **err_out)
{
    const char *err = NULL;
    bool ok = TRUE;

    if (JIT_C_PL_FIELD_PTR(curpad) != (const void *)&PL_curpad
        || JIT_C_PL_FIELD_PTR(comppad) != (const void *)&PL_comppad
        || JIT_C_PL_FIELD_PTR(curcop) != (const void *)&PL_curcop
        || JIT_C_PL_FIELD_PTR(op) != (const void *)&PL_op
        || JIT_C_PL_FIELD_PTR(sig_pending) != (const void *)&PL_sig_pending
        || JIT_C_PL_FIELD_PTR(sub_generation) != (const void *)&PL_sub_generation
        || JIT_C_PL_FIELD_PTR(perldb) != (const void *)&PL_perldb
        || JIT_C_PL_FIELD_PTR(stack_sp) != (const void *)&PL_stack_sp
        || JIT_C_PL_FIELD_PTR(stack_base) != (const void *)&PL_stack_base
        || JIT_C_PL_FIELD_PTR(markstack_ptr) != (const void *)&PL_markstack_ptr
        || JIT_C_PL_FIELD_PTR(tmps_ix) != (const void *)&PL_tmps_ix
        || JIT_C_PL_FIELD_PTR(tmps_floor) != (const void *)&PL_tmps_floor
        || JIT_C_PL_FIELD_PTR(curstack) != (const void *)&PL_curstack
        || JIT_C_PL_FIELD_PTR(curstackinfo) != (const void *)&PL_curstackinfo
        || JIT_C_PL_FIELD_PTR(sv_no) != (const void *)&PL_sv_no
#ifndef NO_TAINT_SUPPORT
        || JIT_C_PL_FIELD_PTR(tainting) != (const void *)&PL_tainting
#endif
    ) {
        err = "PerlInterpreter field offset mismatch";
        ok = FALSE;
    }
#ifdef PERL_RC_STACK
    else if ((const void *)((const char *)PL_curstackinfo + JIT_OFF_SI_NONRC_BASE)
             != (const void *)&PL_curstackinfo->si_stack_nonrc_base) {
        err = "PERL_SI si_stack_nonrc_base offset mismatch";
        ok = FALSE;
    }
    else if (!PL_curstack || !(SvFLAGS(PL_curstack) & SVpav_REAL)) {
        err = "PERL_RC_STACK build loaded into non-RC-stack perl (PL_curstack lacks SVpav_REAL)";
        ok = FALSE;
    }
#else
    else if (!PL_curstack || (SvFLAGS(PL_curstack) & SVpav_REAL)) {
        err = "non-RC-stack build loaded into PERL_RC_STACK perl (PL_curstack has SVpav_REAL)";
        ok = FALSE;
    }
#endif

    if (err_out) *err_out = err;
    return ok;
}

#endif /* PERL_JIT_PERL_OFFSETS_H */
