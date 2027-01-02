#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_runtime.h"

bool
jit_hv_fetch_rval_fallback(pTHX_ HV *hv, SV *keysv, U32 hash, SV **out_sv)
{
    HE *he;
    if (!hv || !keysv || !out_sv || SvGMAGICAL(keysv) || !SvOK(keysv) || SvROK(keysv)) {
        return FALSE;
    }
    he = hv_fetch_ent(hv, keysv, 0, hash);
    *out_sv = (he && HeVAL(he)) ? HeVAL(he) : &PL_sv_undef;
    return TRUE;
}

bool
jit_sv_store_iv_safe(pTHX_ SV *sv, IV val)
{
    if (!sv || sv == &PL_sv_undef || SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT)
        || SvMAGICAL(sv) || SvROK(sv) || SvTYPE(sv) > SVt_PVMG) {
        return FALSE;
    }
    if (SvPADMY(sv) && !SvPADTMP(sv)) {
        SvPADSTALE_off(sv);
    }
    sv_setiv(sv, val);
    return TRUE;
}

bool
jit_sv_store_nv_safe(pTHX_ SV *sv, NV val)
{
    if (!sv || sv == &PL_sv_undef || SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT)
        || SvMAGICAL(sv) || SvROK(sv) || SvTYPE(sv) > SVt_PVMG) {
        return FALSE;
    }
    if (SvPADMY(sv) && !SvPADTMP(sv)) {
        SvPADSTALE_off(sv);
    }
    sv_setnv(sv, val);
    return TRUE;
}

bool
jit_av_store_iv(pTHX_ AV *av, IV idx, IV val, AV *iter_av)
{
    if (!av || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT
        || idx < 0 || idx > (IV)0x0FFFFFFF) {
        return FALSE;
    }
    if (av == iter_av && idx > AvFILLp(av)) {
        return FALSE;
    }
    if (idx <= AvFILLp(av) && AvARRAY(av) && AvARRAY(av)[idx]
        && AvARRAY(av)[idx] != &PL_sv_undef) {
        return jit_sv_store_iv_safe(aTHX_ AvARRAY(av)[idx], val);
    }
    {
        SV *nsv = newSViv(val);
        if (!av_store(av, idx, nsv)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_av_store_nv(pTHX_ AV *av, IV idx, NV val, AV *iter_av)
{
    if (!av || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT
        || idx < 0 || idx > (IV)0x0FFFFFFF) {
        return FALSE;
    }
    if (av == iter_av && idx > AvFILLp(av)) {
        return FALSE;
    }
    if (idx <= AvFILLp(av) && AvARRAY(av) && AvARRAY(av)[idx]
        && AvARRAY(av)[idx] != &PL_sv_undef) {
        return jit_sv_store_nv_safe(aTHX_ AvARRAY(av)[idx], val);
    }
    {
        SV *nsv = newSVnv(val);
        if (!av_store(av, idx, nsv)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_av_store_sv(pTHX_ AV *av, IV idx, SV *val, AV *iter_av)
{
    if (!av || !val || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT
        || idx < 0 || idx > (IV)0x0FFFFFFF || SvGMAGICAL(val)) {
        return FALSE;
    }
    if (av == iter_av && idx > AvFILLp(av)) {
        return FALSE;
    }
    if (idx <= AvFILLp(av) && AvARRAY(av) && AvARRAY(av)[idx]
        && AvARRAY(av)[idx] != &PL_sv_undef) {
        return jit_sv_store_sv_safe(aTHX_ AvARRAY(av)[idx], val);
    }
    {
        SV *nsv = newSVsv(val);
        if (!av_store(av, idx, nsv)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_hv_store_iv(pTHX_ HV *hv, SV *keysv, U32 hash, IV val)
{
    HE *he;
    if (!hv || !keysv || (SvFLAGS(hv) & JIT_HV_PLAIN_MASK) != JIT_HV_PLAIN_EXPECT
        || !SvOK(keysv) || SvROK(keysv) || SvGMAGICAL(keysv)) {
        return FALSE;
    }
    he = hv_fetch_ent(hv, keysv, 0, hash);
    if (he && HeVAL(he) && HeVAL(he) != &PL_sv_undef) {
        return jit_sv_store_iv_safe(aTHX_ HeVAL(he), val);
    }
    {
        SV *nsv = newSViv(val);
        if (!hv_store_ent(hv, keysv, nsv, hash)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_hv_store_nv(pTHX_ HV *hv, SV *keysv, U32 hash, NV val)
{
    HE *he;
    if (!hv || !keysv || (SvFLAGS(hv) & JIT_HV_PLAIN_MASK) != JIT_HV_PLAIN_EXPECT
        || !SvOK(keysv) || SvROK(keysv) || SvGMAGICAL(keysv)) {
        return FALSE;
    }
    he = hv_fetch_ent(hv, keysv, 0, hash);
    if (he && HeVAL(he) && HeVAL(he) != &PL_sv_undef) {
        return jit_sv_store_nv_safe(aTHX_ HeVAL(he), val);
    }
    {
        SV *nsv = newSVnv(val);
        if (!hv_store_ent(hv, keysv, nsv, hash)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_hv_store_sv(pTHX_ HV *hv, SV *keysv, U32 hash, SV *val)
{
    HE *he;
    if (!hv || !keysv || !val || (SvFLAGS(hv) & JIT_HV_PLAIN_MASK) != JIT_HV_PLAIN_EXPECT
        || !SvOK(keysv) || SvROK(keysv) || SvGMAGICAL(keysv) || SvGMAGICAL(val)) {
        return FALSE;
    }
    he = hv_fetch_ent(hv, keysv, 0, hash);
    if (he && HeVAL(he) && HeVAL(he) != &PL_sv_undef) {
        if (SvREFCNT(HeVAL(he)) > 1) {
            return FALSE;
        }
        return jit_sv_store_sv_safe(aTHX_ HeVAL(he), val);
    }
    {
        SV *nsv = newSVsv(val);
        if (!hv_store_ent(hv, keysv, nsv, hash)) {
            SvREFCNT_dec(nsv);
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_hv_delete_safe(pTHX_ HV *hv, SV *keysv, U32 hash, bool want_val, SV **out_sv)
{
    HE *he;
    SV *ret;
    if (!hv || !keysv || (SvFLAGS(hv) & JIT_HV_PLAIN_MASK) != JIT_HV_PLAIN_EXPECT
        || !SvOK(keysv) || SvROK(keysv) || SvGMAGICAL(keysv)
        || (want_val && !out_sv)) {
        return FALSE;
    }
    he = hv_fetch_ent(hv, keysv, 0, hash);
    if (!he) {
        if (want_val) {
            *out_sv = &PL_sv_undef;
        }
        return TRUE;
    }
    {
        SV *v = HeVAL(he);
        if (v && v != &PL_sv_undef) {
            if (SvROK(v) || SvOBJECT(v) || SvMAGICAL(v) || SvREADONLY(v)
                || (SvFLAGS(v) & SVf_PROTECT) || SvTYPE(v) > SVt_PVMG) {
                return FALSE;
            }
        }
    }
    ret = hv_delete_ent(hv, keysv, want_val ? 0 : G_DISCARD, hash);
    if (want_val) {
        *out_sv = ret ? ret : &PL_sv_undef;
    }
    return TRUE;
}

bool
jit_check_list_no_alias(pTHX_ SV **list_base, IV list_cnt, SV *sv)
{
    IV i;
    PERL_UNUSED_CONTEXT;
    if (!sv || list_cnt < 0 || list_cnt > 256) {
        return FALSE;
    }
    for (i = 0; i < list_cnt; i++) {
        if (list_base[i] == sv) {
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_preheader_key_info(pTHX_ SV *keysv, JitDynKey *out)
{
    STRLEN len = 0;
    const char *pv;
    U32 hash;
    HEK *found_hek = NULL;

    if (!keysv || !out || !SvPOK(keysv) || SvGMAGICAL(keysv)
        || SvROK(keysv) || SvUTF8(keysv)) {
        return FALSE;
    }

    if (SvIsCOW_shared_hash(keysv)) {
        HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(keysv));
        out->shared_hek = hek;
        out->hash       = hek->hek_hash;
        out->pad_unused = 0;
        return TRUE;
    }

    pv = SvPV_nomg(keysv, len);
    PERL_HASH(hash, pv, len);

    if (PL_strtab && HvARRAY(PL_strtab)) {
        HE *he = HvARRAY(PL_strtab)[hash & HvMAX(PL_strtab)];
        for (; he != NULL; he = HeNEXT(he)) {
            HEK *hek = HeKEY_hek(he);
            if (hek && hek->hek_hash == hash && hek->hek_len == (I32)len
                && !HEK_UTF8(hek) && memcmp(HEK_KEY(hek), pv, len) == 0) {
                found_hek = hek;
                break;
            }
        }
    }

    out->shared_hek = found_hek;
    out->hash       = hash;
    out->pad_unused = 0;
    return TRUE;
}

void
jit_sv_setiv_safe(pTHX_ SV *sv, IV val)
{
    if (jit_sv_flags_writable_iv(SvFLAGS(sv))) {
        SvIV_set(sv, val);
    }
    else {
        if (SvPADMY(sv) && !SvPADTMP(sv)) {
            SvPADSTALE_off(sv);
        }
        sv_setiv(sv, val);
    }
}

void
jit_sv_setnv_safe(pTHX_ SV *sv, NV val)
{
    if (jit_sv_flags_writable_nv(SvFLAGS(sv))) {
        SvNV_set(sv, val);
    }
    else {
        if (SvPADMY(sv) && !SvPADTMP(sv)) {
            SvPADSTALE_off(sv);
        }
        sv_setnv(sv, val);
    }
}

bool
jit_sv_length(pTHX_ SV *sv, IV *out_len)
{
    STRLEN len = 0;
    if (!sv || SvGMAGICAL(sv) || !SvOK(sv) || SvROK(sv)) {
        return FALSE;
    }
    if (SvPOK(sv)) {
        *out_len = SvUTF8(sv) ? (IV)sv_len_utf8_nomg(sv) : (IV)SvCUR(sv);
        return TRUE;
    }
    if (SvIOK(sv) || SvNOK(sv)) {
        (void)SvPV_nomg_const(sv, len);
        *out_len = (IV)len;
        return TRUE;
    }
    return FALSE;
}

bool
jit_sv_cmp_str(pTHX_ SV *a, SV *b, IV *out_cmp)
{
    if (!a || !b || SvGMAGICAL(a) || SvGMAGICAL(b) || SvROK(a) || SvROK(b)
        || !SvOK(a) || !SvOK(b)) {
        return FALSE;
    }
    if ((SvFLAGS(a) & (SVf_POK | SVf_UTF8)) == SVf_POK
        && (SvFLAGS(b) & (SVf_POK | SVf_UTF8)) == SVf_POK) {
        STRLEN la = SvCUR(a);
        STRLEN lb = SvCUR(b);
        STRLEN lmin = (la < lb) ? la : lb;
        int c = lmin ? memcmp(SvPVX_const(a), SvPVX_const(b), lmin) : 0;
        if (c == 0) {
            *out_cmp = (la < lb) ? -1 : ((la > lb) ? 1 : 0);
        }
        else {
            *out_cmp = (c < 0) ? -1 : 1;
        }
        return TRUE;
    }
    if (SvPOK(a) && SvUTF8(a) && !is_utf8_string((const U8 *)SvPVX_const(a), SvCUR(a))) {
        return FALSE;
    }
    if (SvPOK(b) && SvUTF8(b) && !is_utf8_string((const U8 *)SvPVX_const(b), SvCUR(b))) {
        return FALSE;
    }
    *out_cmp = (IV)sv_cmp_flags(a, b, 0);
    return TRUE;
}

bool
jit_sv_ord(pTHX_ SV *sv, IV *out_ord)
{
    STRLEN len = 0;
    const char *pv;
    if (!sv || SvGMAGICAL(sv) || !SvOK(sv) || SvROK(sv)) {
        return FALSE;
    }
    pv = SvPV_nomg_const(sv, len);
    if (len == 0) {
        *out_ord = 0;
        return TRUE;
    }
    if (SvUTF8(sv)) {
        if (!isUTF8_CHAR((const U8 *)pv, (const U8 *)pv + len)) {
            return FALSE;
        }
        *out_ord = (IV)utf8_to_uvchr_buf((const U8 *)pv, (const U8 *)pv + len, NULL);
    }
    else {
        *out_ord = (IV)(U8)pv[0];
    }
    return TRUE;
}

bool
jit_sv_index(pTHX_ SV *big, SV *little, IV offset, bool has_offset, IV *out_pos)
{
    const char *big_pv, *lit_pv, *found;
    STRLEN blen, llen;
    IV start;
    if (!big || !little || SvGMAGICAL(big) || SvGMAGICAL(little)
        || SvROK(big) || SvROK(little)
        || !SvPOK(big) || !SvPOK(little) || SvUTF8(big) || SvUTF8(little)) {
        return FALSE;
    }
    big_pv = SvPVX_const(big);
    blen   = SvCUR(big);
    lit_pv = SvPVX_const(little);
    llen   = SvCUR(little);

    start = has_offset ? offset : 0;
    if (start < 0) {
        start = 0;
    }
    if (llen == 0) {
        *out_pos = (start > (IV)blen) ? (IV)blen : start;
        return TRUE;
    }
    if (start > (IV)blen || (STRLEN)(blen - (STRLEN)start) < llen) {
        *out_pos = -1;
        return TRUE;
    }
    if (llen == 1) {
        found = (const char *)memchr(big_pv + start, (unsigned char)lit_pv[0],
                                     blen - (STRLEN)start);
    }
    else {
        found = ninstr(big_pv + start, big_pv + blen, lit_pv, lit_pv + llen);
    }
    *out_pos = found ? (IV)(found - big_pv) : -1;
    return TRUE;
}

bool
jit_sv_store_sv_safe(pTHX_ SV *dst, SV *src)
{
    if (!dst || !src || dst == &PL_sv_undef || SvREADONLY(dst)
        || (SvFLAGS(dst) & SVf_PROTECT) || SvMAGICAL(dst)
        || SvROK(dst) || SvTYPE(dst) > SVt_PVMG || SvGMAGICAL(src)) {
        return FALSE;
    }
    if (SvPADMY(dst) && !SvPADTMP(dst)) {
        SvPADSTALE_off(dst);
    }
    if (dst != src) {
        if (SvTYPE(dst) == SVt_IV
            && !(SvFLAGS(dst) & (SVf_OK | SVf_FAKE))
            && (SvFLAGS(src) & (SVf_ROK | SVprv_WEAKREF | SVs_GMG)) == SVf_ROK
            && SvRV(src) != NULL) {
            SvRV_set(dst, SvREFCNT_inc_simple_NN(SvRV(src)));
            SvROK_on(dst);
            return TRUE;
        }
        if (SvTYPE(dst) >= SVt_PV
            && !(SvFLAGS(dst) & (SVf_IsCOW | SVf_FAKE | SVf_OOK))
            && (SvFLAGS(src) & (SVf_POK | SVf_IOK | SVf_NOK | SVp_IOK | SVp_NOK | SVf_ROK | SVf_UTF8)) == SVf_POK
            && SvPVX(dst) != NULL
            && SvCUR(src) < SvLEN(dst)) {
            STRLEN slen = SvCUR(src);
            char *dpv = SvPVX(dst);
            if (slen == 1) {
                dpv[0] = SvPVX_const(src)[0];
                dpv[1] = '\0';
            }
            else if (slen > 0) {
                memcpy(dpv, SvPVX_const(src), slen);
                dpv[slen] = '\0';
            }
            else {
                dpv[0] = '\0';
            }
            SvCUR_set(dst, slen);
            SvPOK_only(dst);
            return TRUE;
        }
        sv_setsv_nomg(dst, src);
    }
    return TRUE;
}

bool
jit_sv_store_ret_arg_safe(pTHX_ SV *dst, const JitStatefulRet *ret, U8 idx)
{
    U8 type;
    if (!ret || idx >= ret->argc || idx >= JIT_STATEFUL_MAX_ARGS) {
        return jit_sv_set_undef_safe(aTHX_ dst);
    }
    type = ret->arg_types[idx];
    if (type == 4) { /* JT_SV */
        return jit_sv_store_sv_safe(aTHX_ dst, ret->args[idx].sv ? ret->args[idx].sv : &PL_sv_undef);
    }
    if (type == 1) { /* JT_I64 */
        return jit_sv_store_iv_safe(aTHX_ dst, ret->args[idx].iv);
    }
    if (type == 2) { /* JT_F64 */
        return jit_sv_store_nv_safe(aTHX_ dst, ret->args[idx].nv);
    }
    if (type == 3) { /* JT_BOOL */
        return jit_sv_store_sv_safe(aTHX_ dst, ret->args[idx].iv ? &PL_sv_yes : &PL_sv_no);
    }
    return jit_sv_set_undef_safe(aTHX_ dst);
}

SV *
jit_stateful_arg_to_sv(pTHX_ const JitStatefulRet *ret, U8 idx)
{
    U8 at;
    if (!ret || idx >= ret->argc || idx >= JIT_STATEFUL_MAX_ARGS) {
        return &PL_sv_undef;
    }
    at = ret->arg_types[idx];
    if (at == 4) { /* JT_SV */
        return ret->args[idx].sv ? ret->args[idx].sv : &PL_sv_undef;
    }
    if (at == 1) { /* JT_I64 */
        return sv_2mortal(newSViv(ret->args[idx].iv));
    }
    if (at == 2) { /* JT_F64 */
        return sv_2mortal(newSVnv(ret->args[idx].nv));
    }
    if (at == 3) { /* JT_BOOL */
        return ret->args[idx].iv ? &PL_sv_yes : &PL_sv_no;
    }
    return &PL_sv_undef;
}

SV *
jit_sv_newmortal_iv(pTHX_ IV val)
{
    return sv_2mortal(newSViv(val));
}

SV *
jit_sv_newmortal_nv(pTHX_ NV val)
{
    return sv_2mortal(newSVnv(val));
}

bool
jit_sv_isa_check(pTHX_ SV *sv, SV *class_sv, IV *out_bool)
{
    SV *rv;
    HV *stash;
    GV *isa_gv;
    GV *u_isa_gv;
    if (!sv || !class_sv || !out_bool || SvGMAGICAL(sv) || SvGMAGICAL(class_sv)
        || !SvOK(class_sv) || SvROK(class_sv) || !SvPOK(class_sv)) {
        return FALSE;
    }
    if (!SvROK(sv) || !(rv = SvRV(sv)) || !SvOBJECT(rv)) {
        *out_bool = 0;
        return TRUE;
    }
    stash = SvSTASH(rv);
    if (!stash) {
        *out_bool = 0;
        return TRUE;
    }
    /* Guard against custom ->isa() overrides: only inline standard UNIVERSAL::isa */
    isa_gv   = gv_fetchmethod_pvn_flags(stash, "isa", 3, 0);
    u_isa_gv = gv_fetchpvs("UNIVERSAL::isa", 0, SVt_PVCV);
    if (isa_gv && isGV_with_GP(isa_gv) && GvCV(isa_gv)) {
        if (!u_isa_gv || !isGV_with_GP(u_isa_gv) || GvCV(isa_gv) != GvCV(u_isa_gv)) {
            return FALSE;
        }
    }
    /* Fast exact-class match before full MRO linear_isa check */
    {
        HEK *hek = HvNAME_HEK(stash);
        if (hek
            && SvCUR(class_sv) == (STRLEN)HEK_LEN(hek)
            && (SvUTF8(class_sv) ? 1 : 0) == (HEK_UTF8(hek) ? 1 : 0)
            && memcmp(SvPVX_const(class_sv), HEK_KEY(hek), SvCUR(class_sv)) == 0) {
            *out_bool = 1;
            return TRUE;
        }
    }
    *out_bool = sv_derived_from_sv(sv, class_sv, 0) ? 1 : 0;
    return TRUE;
}

bool
jit_sv_isa_check_pic(pTHX_ SV *sv, SV *class_sv, JitIsaPic *pic, IV *out_bool)
{
    SV *rv;
    HV *stash;
    if (!jit_sv_isa_check(aTHX_ sv, class_sv, out_bool)) {
        return FALSE;
    }
    if (pic && sv && SvROK(sv) && (rv = SvRV(sv)) != NULL && SvOBJECT(rv)
        && (stash = SvSTASH(rv)) != NULL
        && HvARRAY(stash) != NULL && HvHasAUX(stash)) {
        struct mro_meta *meta = HvMROMETA(stash);
        if (meta) {
            U8 idx;
            if (pic->entries[0].stash == stash) {
                idx = 0;
            }
            else if (pic->entries[1].stash == stash) {
                idx = 1;
            }
            else if (pic->entries[0].stash == NULL) {
                idx = 0;
            }
            else if (pic->entries[1].stash == NULL) {
                idx = 1;
            }
            else {
                idx = pic->next_evict;
                pic->next_evict ^= 1;
            }
            pic->entries[idx].stash     = stash;
            pic->entries[idx].mro_meta  = meta;
            pic->entries[idx].pkg_gen   = meta->pkg_gen;
            pic->entries[idx].cache_gen = meta->cache_gen;
            pic->entries[idx].sub_gen   = PL_sub_generation;
            pic->entries[idx].result    = (*out_bool) ? 1 : 0;
        }
    }
    return TRUE;
}

bool
jit_sv_reftype_nonref_ok(pTHX_ const COP *cop)
{
    COP *saved_cop = PL_curcop;
    bool warn_uninit;
    if (cop) {
        PL_curcop = (COP *)cop;
    }
    warn_uninit = ckWARN(WARN_UNINITIALIZED) ? TRUE : FALSE;
    PL_curcop = saved_cop;
    return warn_uninit ? FALSE : TRUE;
}

bool
jit_classify_reftype_const(pTHX_ SV *sv, U32 *out_svtype)
{
    const char *pv;
    STRLEN len = 0;
    U32 svt;
    if (!sv || !SvPOK(sv) || SvGMAGICAL(sv) || SvUTF8(sv)) {
        return FALSE;
    }
    pv = SvPV_nomg_const(sv, len);
    if (len == 4 && memcmp(pv, "HASH", 4) == 0) {
        svt = SVt_PVHV;
    }
    else if (len == 5 && memcmp(pv, "ARRAY", 5) == 0) {
        svt = SVt_PVAV;
    }
    else if (len == 4 && memcmp(pv, "CODE", 4) == 0) {
        svt = SVt_PVCV;
    }
    else if (len == 6 && memcmp(pv, "REGEXP", 6) == 0) {
        svt = SVt_REGEXP;
    }
    else if (len == 4 && memcmp(pv, "GLOB", 4) == 0) {
        svt = SVt_PVGV;
    }
    else if (len == 2 && memcmp(pv, "IO", 2) == 0) {
        svt = SVt_PVIO;
    }
#ifdef ObjectFIELDS
    else if (len == 6 && memcmp(pv, "OBJECT", 6) == 0) {
        svt = SVt_PVOBJ;
    }
#endif
    else {
        return FALSE;
    }
    if (out_svtype) {
        *out_svtype = svt;
    }
    return TRUE;
}

SV *
jit_sv_blessed_str(pTHX_ SV *sv, SV *targ)
{
    SV *rv;
    HV *stash;
    HEK *hek;
    if (!sv || !SvROK(sv) || !(rv = SvRV(sv)) || !SvOBJECT(rv)) {
        return &PL_sv_undef;
    }
    stash = SvSTASH(rv);
    hek   = stash ? HvNAME_HEK(stash) : NULL;
    if (!hek) {
        if (targ) {
            sv_setpvs(targ, "__ANON__");
            SvUTF8_off(targ);
            return targ;
        }
        return newSVpvs_flags("__ANON__", SVs_TEMP);
    }
    if (targ) {
        sv_setpvn(targ, HEK_KEY(hek), HEK_LEN(hek));
        if (HEK_UTF8(hek)) SvUTF8_on(targ);
        else SvUTF8_off(targ);
        return targ;
    }
    return newSVpvn_flags(HEK_KEY(hek), HEK_LEN(hek),
                          SVs_TEMP | (HEK_UTF8(hek) ? SVf_UTF8 : 0));
}

SV *
jit_sv_reftype_str(pTHX_ SV *rv, SV *targ)
{
    const char *rt;
    if (!rv) {
        return &PL_sv_undef;
    }
    rt = sv_reftype(rv, 0);
    if (!rt) {
        return &PL_sv_undef;
    }
    if (targ) {
        sv_setpv(targ, rt);
        SvUTF8_off(targ);
        return targ;
    }
    return newSVpvn_flags(rt, strlen(rt), SVs_TEMP);
}

bool
jit_sv_set_undef_safe(pTHX_ SV *dst)
{
    if (!dst || dst == &PL_sv_undef || SvREADONLY(dst)
        || (SvFLAGS(dst) & SVf_PROTECT) || SvMAGICAL(dst)
        || SvROK(dst) || SvTYPE(dst) > SVt_PVMG) {
        return FALSE;
    }
    if (SvPADMY(dst) && !SvPADTMP(dst)) {
        SvPADSTALE_off(dst);
    }
    sv_set_undef(dst);
    return TRUE;
}

bool
jit_sv_can_store_sv(pTHX_ SV *dst)
{
    PERL_UNUSED_CONTEXT;
    if (!dst || dst == &PL_sv_undef || SvREADONLY(dst)
        || (SvFLAGS(dst) & SVf_PROTECT) || SvMAGICAL(dst)
        || SvROK(dst) || SvTYPE(dst) > SVt_PVMG) {
        return FALSE;
    }
    return TRUE;
}

bool
jit_sv_clear_padlocal_nothrow(pTHX_ SV *sv)
{
    U32 fl;
    PERL_UNUSED_CONTEXT;
    if (!sv || SvREFCNT(sv) > 1) {
        return FALSE;
    }
    fl = SvFLAGS(sv);
    if (LIKELY((fl & (SVf_ROK | SVs_GMG | SVs_SMG | SVs_RMG | SVs_OBJECT
                      | SVf_READONLY | SVf_PROTECT | SVf_IsCOW | SVf_FAKE | SVf_OOK)) == 0
               && (fl & SVTYPEMASK) <= SVt_PVMG)) {
        if ((fl & (SVf_IOK | SVf_NOK | SVf_POK | SVp_IOK | SVp_NOK | SVp_POK)) == 0) {
            SvPADSTALE_on(sv);
            return TRUE;
        }
        if ((fl & SVTYPEMASK) < SVt_PV || SvPVX(sv) == NULL || SvLEN(sv) <= 4096) {
            SvOK_off(sv);
            SvPADSTALE_on(sv);
            return TRUE;
        }
    }
    /* Anything that could invoke DESTROY, magic, readonly croak, or free a large
     * buffer falls back to Perl so no unguarded croak can escape a stateful sub. */
    return FALSE;
}

void
jit_sv_clear_padlocal(pTHX_ SV *sv)
{
    if (!sv || SvREFCNT(sv) > 1) {
        return;
    }
    if (LIKELY(jit_sv_clear_padlocal_nothrow(aTHX_ sv))) {
        return;
    }
    if (UNLIKELY(SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT) || SvMAGICAL(sv))) {
        if (*jit_runtime_loop_catch_throw_addr() == 0) {
            if (SvMAGICAL(sv) && !SvGMAGICAL(sv) && !SvRMAGICAL(sv)) {
                if (mg_find(sv, PERL_MAGIC_regex_global)) {
                    sv_unmagic(sv, PERL_MAGIC_regex_global);
                }
                if (mg_find(sv, PERL_MAGIC_utf8)) {
                    sv_unmagic(sv, PERL_MAGIC_utf8);
                }
            }
            if (SvOK(sv) || SvROK(sv)) {
                sv_set_undef(sv);
            }
            SvPADSTALE_on(sv);
        }
        return;
    }
    if (SvROK(sv)) {
        SV *rv = SvRV(sv);
        SvRV_set(sv, NULL);
        SvROK_off(sv);
        jit_sv_refcnt_dec_slow(aTHX_ rv);
    }
    if (SvOK(sv)) {
        sv_set_undef(sv);
    }
    SvPADSTALE_on(sv);
}

bool
jit_sv_append_sv(pTHX_ SV *dst, SV *src)
{
    if (!dst || !src || dst == &PL_sv_undef || SvREADONLY(dst)
        || (SvFLAGS(dst) & SVf_PROTECT) || SvMAGICAL(dst)
        || SvTYPE(dst) > SVt_PVMG || SvGMAGICAL(src)
        || !SvOK(dst) || !SvOK(src)
        || SvROK(dst) || SvROK(src)) {
        return FALSE;
    }
    if (dst != src
        && (SvFLAGS(dst) & (SVf_POK | SVf_UTF8 | SVf_IsCOW | SVf_FAKE | SVf_OOK)) == SVf_POK
        && (SvFLAGS(src) & (SVf_POK | SVf_UTF8)) == SVf_POK) {
        STRLEN dcur = SvCUR(dst);
        STRLEN scur = SvCUR(src);
        if (dcur < SvLEN(dst) && scur < SvLEN(dst) - dcur) {
            char *dpv = SvPVX(dst);
            if (scur == 1) {
                dpv[dcur]     = SvPVX_const(src)[0];
                dpv[dcur + 1] = '\0';
                SvCUR_set(dst, dcur + 1);
            }
            else if (scur > 0) {
                memcpy(dpv + dcur, SvPVX_const(src), scur);
                dcur += scur;
                SvCUR_set(dst, dcur);
                dpv[dcur] = '\0';
            }
            SvPOK_only(dst);
            return TRUE;
        }
    }
    sv_catsv_nomg(dst, src);
    return TRUE;
}

bool
jit_sv_multiconcat_n(pTHX_ SV *dst, const OP *op, const JitValue *args,
                     U32 type_mask, U8 nargs)
{
    UNOP_AUX_item *aux;
    const char *plain_pv;
    SSize_t *lengths;
    STRLEN pos = 0;
    bool is_append;
    U8 i;

    if (!dst || !op || !args || dst == &PL_sv_undef || SvREADONLY(dst)
        || (SvFLAGS(dst) & SVf_PROTECT) || SvMAGICAL(dst)
        || SvTYPE(dst) > SVt_PVMG || SvROK(dst) || nargs > 6) {
        return FALSE;
    }
    is_append = (op->op_private & OPpMULTICONCAT_APPEND) ? TRUE : FALSE;
    if (is_append && (!SvOK(dst) || SvUTF8(dst))) {
        return FALSE;
    }
    aux = cUNOP_AUXx((OP *)op)->op_aux;
    if (!aux) {
        return FALSE;
    }
    for (i = 0; i < nargs; i++) {
        U32 kind = (type_mask >> (i * 2)) & 3U;
        if (kind == 0) {
            SV *a = args[i].sv;
            if (!a || a == dst || SvGMAGICAL(a) || SvROK(a) || !SvOK(a) || SvUTF8(a)) {
                return FALSE;
            }
        }
        else if (kind != 1) {
            return FALSE;
        }
    }
    plain_pv = aux[PERL_MULTICONCAT_IX_PLAIN_PV].pv;
    lengths  = &aux[PERL_MULTICONCAT_IX_LENGTHS].ssize;

    for (i = 0; i <= nargs; i++) {
        if (lengths[i] > 0 && !plain_pv) {
            return FALSE;
        }
    }

    if (!is_append) {
        if (SvPADMY(dst) && !SvPADTMP(dst)) {
            SvPADSTALE_off(dst);
        }
        sv_setpvn(dst, "", 0);
        SvUTF8_off(dst);
    }
    for (i = 0; i <= nargs; i++) {
        SSize_t seglen = lengths[i];
        if (seglen > 0) {
            sv_catpvn_nomg(dst, plain_pv + pos, (STRLEN)seglen);
            pos += (STRLEN)seglen;
        }
        if (i < nargs) {
            U32 kind = (type_mask >> (i * 2)) & 3U;
            if (kind == 0) {
                STRLEN alen = 0;
                const char *apv = SvPV_nomg_const(args[i].sv, alen);
                sv_catpvn_nomg(dst, apv, alen);
            }
            else {
                char numbuf[32];
                int nlen = my_snprintf(numbuf, sizeof(numbuf), "%" IVdf, args[i].iv);
                if (nlen > 0 && (size_t)nlen < sizeof(numbuf)) {
                    sv_catpvn_nomg(dst, numbuf, (STRLEN)nlen);
                }
            }
        }
    }
    return TRUE;
}

bool
jit_sv_ref_str(pTHX_ SV *sv, SV *targ, SV **out_sv)
{
    if (!sv || !targ || !out_sv || SvGMAGICAL(sv)) {
        return FALSE;
    }
    if (!SvROK(sv)) {
        *out_sv = &PL_sv_no;
        return TRUE;
    }
    if (SvREADONLY(targ) || (SvFLAGS(targ) & SVf_PROTECT)
        || SvMAGICAL(targ) || SvROK(targ) || SvTYPE(targ) > SVt_PVMG) {
        return FALSE;
    }
    {
        SV *rv = SvRV(sv);
        if (SvOBJECT(rv)) {
            HV *stash = SvSTASH(rv);
            HEK *namehek = stash ? HvNAME_HEK(stash) : NULL;
            if (!namehek || HEK_UTF8(namehek)) {
                return FALSE;
            }
            sv_setpvn(targ, HEK_KEY(namehek), HEK_LEN(namehek));
            *out_sv = targ;
            return TRUE;
        }
        sv_setpv(targ, sv_reftype(rv, FALSE));
        *out_sv = targ;
        return TRUE;
    }
}

bool
jit_sv_case_fold(pTHX_ SV *src, bool is_uc, SV *targ, SV **out_sv)
{
    const char *pv;
    STRLEN len, i;
    char *dst;

    if (!src || !targ || !out_sv || src == targ
        || SvGMAGICAL(src) || SvROK(src) || !SvPOK(src) || SvUTF8(src)) {
        return FALSE;
    }
    if (SvREADONLY(targ) || (SvFLAGS(targ) & SVf_PROTECT)
        || SvMAGICAL(targ) || SvROK(targ) || SvTYPE(targ) > SVt_PVMG) {
        return FALSE;
    }
    pv  = SvPVX_const(src);
    len = SvCUR(src);
    for (i = 0; i < len; i++) {
        if ((unsigned char)pv[i] >= 0x80) {
            return FALSE;
        }
    }
    if (SvPADMY(targ) && !SvPADTMP(targ)) {
        SvPADSTALE_off(targ);
    }
    sv_setpvn(targ, "", 0);
    SvUTF8_off(targ);
    dst = SvGROW(targ, len + 1);
    if (is_uc) {
        for (i = 0; i < len; i++) {
            unsigned char c = (unsigned char)pv[i];
            dst[i] = (char)((c >= 'a' && c <= 'z') ? (c - ('a' - 'A')) : c);
        }
    }
    else {
        for (i = 0; i < len; i++) {
            unsigned char c = (unsigned char)pv[i];
            dst[i] = (char)((c >= 'A' && c <= 'Z') ? (c + ('a' - 'A')) : c);
        }
    }
    dst[len] = '\0';
    SvCUR_set(targ, len);
    SvPOK_only(targ);
    *out_sv = targ;
    return TRUE;
}

bool
jit_sv_substr(pTHX_ SV *src, IV off, IV len, bool has_len, SV *targ, SV **out_sv)
{
    const char *pv;
    IV slen, start, take;

    if (!src || !targ || !out_sv || src == targ
        || SvGMAGICAL(src) || SvROK(src) || !SvPOK(src) || SvUTF8(src)) {
        return FALSE;
    }
    if (SvREADONLY(targ) || (SvFLAGS(targ) & SVf_PROTECT)
        || SvMAGICAL(targ) || SvROK(targ) || SvTYPE(targ) > SVt_PVMG) {
        return FALSE;
    }
    pv   = SvPVX_const(src);
    slen = (IV)SvCUR(src);
    if (off < -slen || off > slen) {
        return FALSE;
    }
    start = (off < 0) ? (slen + off) : off;
    if (!has_len) {
        take = slen - start;
    }
    else if (len >= 0) {
        take = (len > slen - start) ? (slen - start) : len;
    }
    else {
        IV end = slen + len;
        take = (end <= start) ? 0 : (end - start);
    }
    if (SvTYPE(targ) >= SVt_PV
        && !(SvFLAGS(targ) & (SVf_IsCOW | SVf_FAKE | SVf_OOK))
        && SvPVX(targ) != NULL
        && (STRLEN)take < SvLEN(targ)) {
        char *dpv = SvPVX(targ);
        if (SvPADMY(targ) && !SvPADTMP(targ)) {
            SvPADSTALE_off(targ);
        }
        if (take == 1) {
            dpv[0] = pv[start];
            dpv[1] = '\0';
        }
        else if (take > 0) {
            memcpy(dpv, pv + start, (STRLEN)take);
            dpv[take] = '\0';
        }
        else {
            dpv[0] = '\0';
        }
        SvCUR_set(targ, (STRLEN)take);
        SvPOK_only(targ);
        *out_sv = targ;
        return TRUE;
    }
    if (SvPADMY(targ) && !SvPADTMP(targ)) {
        SvPADSTALE_off(targ);
    }
    sv_setpvn(targ, pv + start, (STRLEN)take);
    SvUTF8_off(targ);
    *out_sv = targ;
    return TRUE;
}

bool
jit_av_pop_shift(pTHX_ AV *av, AV *iter_av, bool is_shift, bool want_val, SV **out_sv)
{
    SV *ret;
    if (!av || av == iter_av
        || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT
        || (want_val && !out_sv)) {
        return FALSE;
    }
    if (AvFILLp(av) < 0) {
        if (want_val) {
            *out_sv = &PL_sv_undef;
        }
        return TRUE;
    }
    if (AvARRAY(av)) {
        SV *v = AvARRAY(av)[is_shift ? 0 : AvFILLp(av)];
        if (v && v != &PL_sv_undef) {
            if (SvOBJECT(v) || SvMAGICAL(v) || SvREADONLY(v)
                || (SvFLAGS(v) & SVf_PROTECT) || SvTYPE(v) > SVt_PVMG) {
                return FALSE;
            }
            if (SvROK(v) && (!want_val || SvOBJECT(SvRV(v)))) {
                return FALSE;
            }
        }
    }
    ret = is_shift ? av_shift(av) : av_pop(av);
    if (!ret || ret == &PL_sv_undef) {
        if (want_val) {
            *out_sv = &PL_sv_undef;
        }
    }
    else if (!want_val) {
        SvREFCNT_dec_NN(ret);
    }
    else {
        *out_sv = sv_2mortal(ret);
    }
    return TRUE;
}

bool
jit_hv_exists_fallback(pTHX_ HV *hv, SV *keysv, U32 hash, IV *out_exists)
{
    if (!hv || !keysv || !out_exists || SvGMAGICAL(keysv) || !SvOK(keysv) || SvROK(keysv)) {
        return FALSE;
    }
    *out_exists = hv_exists_ent(hv, keysv, hash) ? 1 : 0;
    return TRUE;
}

bool
jit_av_push_iv(pTHX_ AV *av, IV val, AV *iter_av)
{
    if (!av || av == iter_av
        || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT) {
        return FALSE;
    }
    av_push(av, newSViv(val));
    return TRUE;
}

bool
jit_av_push_nv(pTHX_ AV *av, NV val, AV *iter_av)
{
    if (!av || av == iter_av
        || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT) {
        return FALSE;
    }
    av_push(av, newSVnv(val));
    return TRUE;
}

bool
jit_av_push_sv(pTHX_ AV *av, SV *val, AV *iter_av)
{
    if (!av || !val || av == iter_av || SvGMAGICAL(val)
        || (SvFLAGS(av) & JIT_AV_WRITE_MASK) != JIT_AV_WRITE_EXPECT) {
        return FALSE;
    }
    av_push(av, newSVsv(val));
    return TRUE;
}

static SV *
jit_anon_make_sv(pTHX_ U8 vt, const JitValue *val)
{
    if (vt == 1) { /* JT_I64 */
        return newSViv(val->iv);
    }
    if (vt == 2) { /* JT_F64 */
        return newSVnv(val->nv);
    }
    if (vt == 3) { /* JT_BOOL */
        return newSVsv(val->iv ? &PL_sv_yes : &PL_sv_no);
    }
    return newSVsv(val->sv ? val->sv : &PL_sv_undef);
}

SV *
jit_new_anonhash(pTHX_ const JitAnonRuntime *site, const JitValue *vals)
{
    HV *hv;
    U8 npairs = (U8)(site->nitems / 2);
    U8 p;
    SV *rv;

    for (p = 0; p < npairs; p++) {
        if (!site->const_keys[p] && site->item_types[p * 2] == 4) {
            SV *ksv = vals[p * 2].sv;
            if (!ksv || !SvOK(ksv) || SvROK(ksv) || SvGMAGICAL(ksv) || SvAMAGIC(ksv)) {
                return NULL;
            }
        }
        if (site->item_types[p * 2 + 1] == 4) {
            SV *vsv = vals[p * 2 + 1].sv;
            if (vsv && SvGMAGICAL(vsv)) {
                return NULL;
            }
        }
    }

    hv = newHV();
    if (npairs > 0) {
        hv_ksplit(hv, (IV)npairs);
    }
    for (p = 0; p < npairs; p++) {
        SV *ksv = site->const_keys[p];
        U32 hash = site->key_hashes[p];
        SV *vsv = jit_anon_make_sv(aTHX_ site->item_types[p * 2 + 1], &vals[p * 2 + 1]);
        if (!ksv) {
            U8 kt = site->item_types[p * 2];
            if (kt == 4 && vals[p * 2].sv) {
                ksv = vals[p * 2].sv;
                hash = 0;
            }
            else {
                ksv = sv_2mortal(jit_anon_make_sv(aTHX_ kt, &vals[p * 2]));
                hash = 0;
            }
        }
        if (!hv_store_ent(hv, ksv, vsv, hash)) {
            SvREFCNT_dec(vsv);
        }
    }
    rv = sv_2mortal(newRV_noinc((SV *)hv));
    if (site->bless_stash) {
        if (UNLIKELY(site->stash_needs_recheck)) {
            const char *hname = HvNAME(site->bless_stash);
            STRLEN hlen = hname ? HvNAMELEN(site->bless_stash) : 0;
            HV *live = hname
                ? gv_stashpvn(hname, hlen, HvNAMEUTF8(site->bless_stash) ? SVf_UTF8 : 0)
                : NULL;
            if (UNLIKELY(live != site->bless_stash)) {
                return NULL;
            }
        }
        sv_bless(rv, site->bless_stash);
    }
    return rv;
}

SV *
jit_new_anonlist(pTHX_ const JitAnonRuntime *site, const JitValue *vals)
{
    AV *av;
    U8 i;
    for (i = 0; i < site->nitems; i++) {
        if (site->item_types[i] == 4) {
            SV *vsv = vals[i].sv;
            if (vsv && SvGMAGICAL(vsv)) {
                return NULL;
            }
        }
    }
    av = newAV();
    if (site->nitems > 0) {
        av_extend(av, (SSize_t)site->nitems - 1);
        for (i = 0; i < site->nitems; i++) {
            SV *vsv = jit_anon_make_sv(aTHX_ site->item_types[i], &vals[i]);
            if (!av_store(av, (SSize_t)i, vsv)) {
                SvREFCNT_dec(vsv);
            }
        }
    }
    return sv_2mortal(newRV_noinc((SV *)av));
}

bool
jit_sv_bless(pTHX_ SV *rv, SV *class_sv, HV *hint_stash)
{
    HV *stash = NULL;
    SV *referent;
    if (!rv || !SvROK(rv) || SvGMAGICAL(rv)) {
        return FALSE;
    }
    referent = SvRV(rv);
    if (!referent || SvREADONLY(referent) || SvTYPE(referent) == SVt_PVOBJ) {
        return FALSE;
    }
    if (class_sv && SvGMAGICAL(class_sv)) {
        return FALSE;
    }
    if (hint_stash && class_sv && SvPOK(class_sv)) {
        const char *hname = HvNAME(hint_stash);
        STRLEN hlen = hname ? HvNAMELEN(hint_stash) : 0;
        STRLEN clen = 0;
        const char *cname = SvPV_const(class_sv, clen);
        if (hname && clen == hlen && memcmp(cname, hname, hlen) == 0
            && (bool)SvUTF8(class_sv) == (bool)HvNAMEUTF8(hint_stash)) {
            HV *live = gv_stashpvn(hname, hlen, HvNAMEUTF8(hint_stash) ? SVf_UTF8 : 0);
            if (live == hint_stash) {
                stash = hint_stash;
            }
        }
    }
    if (!stash) {
        if (!class_sv || !SvPOK(class_sv) || SvROK(class_sv) || SvCUR(class_sv) == 0) {
            return FALSE;
        }
        stash = gv_stashsv(class_sv, GV_ADD);
        if (!stash) {
            return FALSE;
        }
    }
    sv_bless(rv, stash);
    if (UNLIKELY(HvAMAGIC(stash))) {
        (void)Gv_AMG(stash);
    }
    return TRUE;
}

SV *
jit_new_empty_hv_mortal(pTHX)
{
    HV *hv = newHV();
    return sv_2mortal(newRV_noinc((SV *)hv));
}

SV *
jit_new_rv_inc_mortal(pTHX_ SV *referent)
{
    if (!referent) {
        return NULL;
    }
    return sv_2mortal(newRV_inc(referent));
}

SV *
jit_ssub_new_anonhash(pTHX_ const JitValue *vals, const U8 *types, U8 nitems)
{
    HV *hv;
    U8 npairs, p;

    if ((nitems & 1) != 0) {
        return NULL;
    }
    npairs = (U8)(nitems / 2);
    for (p = 0; p < npairs; p++) {
        U8 kt = types[p * 2];
        U8 vt = types[p * 2 + 1];
        if (kt == 4) {
            SV *ksv = vals[p * 2].sv;
            if (!ksv || !SvOK(ksv) || SvROK(ksv) || SvGMAGICAL(ksv) || SvAMAGIC(ksv)) {
                return NULL;
            }
        }
        else if (kt != 1 && kt != 2 && kt != 3) {
            return NULL;
        }
        if (vt == 4) {
            SV *vsv = vals[p * 2 + 1].sv;
            if (vsv && SvGMAGICAL(vsv)) {
                return NULL;
            }
        }
        else if (vt != 1 && vt != 2 && vt != 3) {
            return NULL;
        }
    }
    hv = newHV();
    if (npairs > 0) {
        hv_ksplit(hv, (IV)npairs);
    }
    for (p = 0; p < npairs; p++) {
        U8 kt = types[p * 2];
        SV *ksv;
        SV *vsv = jit_anon_make_sv(aTHX_ types[p * 2 + 1], &vals[p * 2 + 1]);
        if (kt == 4) {
            ksv = vals[p * 2].sv;
        }
        else {
            ksv = sv_2mortal(jit_anon_make_sv(aTHX_ kt, &vals[p * 2]));
        }
        if (!hv_store_ent(hv, ksv, vsv, 0)) {
            SvREFCNT_dec(vsv);
        }
    }
    return sv_2mortal(newRV_noinc((SV *)hv));
}

SV *
jit_ssub_new_anonlist(pTHX_ const JitValue *vals, const U8 *types, U8 nitems)
{
    AV *av;
    U8 i;
    for (i = 0; i < nitems; i++) {
        U8 vt = types[i];
        if (vt == 4) {
            SV *vsv = vals[i].sv;
            if (vsv && SvGMAGICAL(vsv)) {
                return NULL;
            }
        }
        else if (vt != 1 && vt != 2 && vt != 3) {
            return NULL;
        }
    }
    av = newAV();
    if (nitems > 0) {
        av_extend(av, (SSize_t)nitems - 1);
        for (i = 0; i < nitems; i++) {
            SV *vsv = jit_anon_make_sv(aTHX_ types[i], &vals[i]);
            if (!av_store(av, (SSize_t)i, vsv)) {
                SvREFCNT_dec(vsv);
            }
        }
    }
    return sv_2mortal(newRV_noinc((SV *)av));
}

SV *
jit_new_empty_av_mortal(pTHX)
{
    AV *av = newAV();
    return sv_2mortal(newRV_noinc((SV *)av));
}

bool
jit_sv_inc_dec_iv(pTHX_ SV *sv, IV delta, bool is_post, IV *out_val)
{
    IV cur, next;
    PERL_UNUSED_CONTEXT;
    if (!sv || (SvFLAGS(sv) & JIT_SV_WRITE_FLAGS_MASK) != JIT_SV_WRITE_IV_FLAGS) {
        return FALSE;
    }
    cur = SvIVX(sv);
    if ((delta > 0 && cur > IV_MAX - delta) || (delta < 0 && cur < IV_MIN - delta)) {
        return FALSE;
    }
    next = cur + delta;
    SvIV_set(sv, next);
    if (out_val) {
        *out_val = is_post ? cur : next;
    }
    return TRUE;
}

bool
jit_sv_add_iv_inplace(pTHX_ SV *sv, IV delta)
{
    IV cur;
    PERL_UNUSED_CONTEXT;
    if (!sv || (SvFLAGS(sv) & JIT_SV_WRITE_FLAGS_MASK) != JIT_SV_WRITE_IV_FLAGS) {
        return FALSE;
    }
    cur = SvIVX(sv);
    if ((delta > 0 && cur > IV_MAX - delta) || (delta < 0 && cur < IV_MIN - delta)) {
        return FALSE;
    }
    SvIV_set(sv, cur + delta);
    return TRUE;
}

bool
jit_sv_unbox_iv_opt(pTHX_ SV *sv, IV *out_iv)
{
    U32 f;
    PERL_UNUSED_CONTEXT;
    if (!sv || !out_iv) {
        return FALSE;
    }
    f = SvFLAGS(sv);
    if ((f & JIT_SV_READ_BOUND_IV_MASK) == JIT_SV_READ_BOUND_IV_EXPECT) {
        *out_iv = SvIVX(sv);
        return TRUE;
    }
    if ((f & (SVf_IOK | SVf_NOK | SVf_IVisUV | SVf_ROK | SVs_GMG | SVs_RMG))
        == (SVf_IOK | SVf_NOK)) {
        IV iv = SvIVX(sv);
        if (iv >= -((IV)1 << 53) && iv <= ((IV)1 << 53) && (NV)iv == SvNVX(sv)) {
            *out_iv = iv;
            return TRUE;
        }
    }
    return FALSE;
}

bool
jit_stash_allows_direct_deref(pTHX_ HV *stash, bool is_hv)
{
    if (!stash) {
        return TRUE;
    }
    if (!Gv_AMG(stash)) {
        return TRUE;
    }
    return gv_handler(stash, is_hv ? to_hv_amg : to_av_amg) == NULL;
}

bool
jit_sv_cmp_iv(pTHX_ SV *a, SV *b, IV *out_cmp)
{
    IV va, vb;
    if (!jit_sv_unbox_iv_opt(aTHX_ a, &va) || !jit_sv_unbox_iv_opt(aTHX_ b, &vb)) {
        return FALSE;
    }
    *out_cmp = (va < vb) ? -1 : ((va > vb) ? 1 : 0);
    return TRUE;
}

I32
jit_sv_is_defined(pTHX_ SV *sv)
{
    PERL_UNUSED_CONTEXT;
    if (!sv) {
        return 0;
    }
    if (SvGMAGICAL(sv)) {
        return -1;
    }
    return SvOK(sv) ? 1 : 0;
}

I32
jit_sv_is_truthy(pTHX_ SV *sv)
{
    if (!sv) {
        return 0;
    }
    if (SvGMAGICAL(sv)
        || (SvROK(sv) && (SvAMAGIC(sv) || SvOBJECT(SvRV(sv))))) {
        return -1;
    }
    return SvTRUE(sv) ? 1 : 0;
}

SV *
jit_gv_sv_fetch(pTHX_ GV *gv)
{
    SV *sv;
    if (!gv || !isGV(gv) || !GvGP(gv)) {
        return &PL_sv_undef;
    }
    sv = GvSV(gv);
    return sv ? sv : &PL_sv_undef;
}

