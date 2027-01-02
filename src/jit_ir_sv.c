#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include "jit_ir_sv.h"

#ifdef MULTIPLICITY
#  define JIT_SV_PL_ADDR(thx, field) \
       ir_ADD_OFFSET((thx), (intptr_t)JIT_PL_FIELD_OFFSET(field))
#else
#  define JIT_SV_PL_ADDR(thx, field) \
       ir_CONST_ADDR(&PL_##field)
#endif

ir_ref
jit_sv_emit_i64_to_f64_exact(const JitSvEmit *e, ir_ref iv)
{
    ir_ctx *ctx = e->ctx;
    ir_ref too_big = ir_OR_B(ir_GT(iv, ir_CONST_I64(9007199254740992LL)),
                             ir_LT(iv, ir_CONST_I64(-9007199254740992LL)));
    ir_ref if_big = ir_IF(too_big);
    ir_IF_TRUE_cold(if_big);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_big);
    return ir_INT2FP(IR_DOUBLE, iv);
}

ir_ref
jit_sv_emit_unbox_iv(const JitSvEmit *e, ir_ref sv)
{
    ir_ctx *ctx = e->ctx;
    ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref if_bad = ir_IF(ir_NE(
        ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK | SVf_NOK)),
        ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
    ir_IF_TRUE_cold(if_bad);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_bad);
    return ir_LOAD_I64(ir_ADD_OFFSET(
        ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
        (intptr_t)JIT_OFF_XPVIV_IV));
}

ir_ref
jit_sv_emit_unbox_nv(const JitSvEmit *e, ir_ref sv,
                     bool allow_iv, bool check_53bit)
{
    ir_ctx *ctx = e->ctx;
    ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref if_nv = ir_IF(ir_EQ(
        ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_NV_MASK)),
        ir_CONST_U32(JIT_SV_READ_NV_EXPECT)));

    if (!allow_iv) {
        ir_IF_FALSE_cold(if_nv);
        e->emit_fail(ctx, e->fail_ctx);
        ir_IF_TRUE(if_nv);
        return ir_LOAD_D(ir_ADD_OFFSET(
            ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
            (intptr_t)JIT_OFF_XPVNV_NV));
    }

    {
        ir_ref ends[2], vals[2];
        ir_IF_TRUE(if_nv);
        vals[0] = ir_LOAD_D(ir_ADD_OFFSET(
            ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
            (intptr_t)JIT_OFF_XPVNV_NV));
        ends[0] = ir_END();
        ir_IF_FALSE(if_nv);
        {
            ir_ref if_iv = ir_IF(ir_EQ(
                ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK)),
                ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
            ir_ref iv;
            ir_IF_TRUE(if_iv);
            iv = ir_LOAD_I64(ir_ADD_OFFSET(
                ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
                (intptr_t)JIT_OFF_XPVIV_IV));
            vals[1] = check_53bit ? jit_sv_emit_i64_to_f64_exact(e, iv)
                                  : ir_INT2FP(IR_DOUBLE, iv);
            ends[1] = ir_END();
            ir_IF_FALSE_cold(if_iv);
            e->emit_fail(ctx, e->fail_ctx);
        }
        ir_MERGE_2(ends[0], ends[1]);
        return ir_PHI_2(IR_DOUBLE, vals[0], vals[1]);
    }
}

ir_ref
jit_sv_emit_truthy(const JitSvEmit *e, ir_ref sv)
{
    ir_ctx *ctx = e->ctx;
    ir_ref thx_ref = e->thx_ref;
    ir_ref ok_ends[8], ok_vals[8];
    uint32_t n_ok = 0;
    ir_ref if_undef, f, if_iv, if_rok, if_pok, if_nv, if_cur_z, if_c0, if_null;
    ir_ref pv_cur, pvx, b0;
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    if_undef = ir_IF(ir_EQ(sv, JIT_SV_PL_ADDR(thx_ref, sv_undef)));
    ir_IF_TRUE(if_undef);
    ok_ends[n_ok] = ir_END();
    ok_vals[n_ok] = ir_CONST_BOOL(0);
    n_ok++;
    ir_IF_FALSE(if_undef);

    f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));

    /* Exclude SVf_POK/SVf_NOK on IV fast path so dualvars use PV truthiness. */
    if_iv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_IV_MASK | SVf_POK | SVf_NOK)),
                        ir_CONST_U32(JIT_SV_READ_IV_EXPECT)));
    ir_IF_TRUE(if_iv);
    {
        ir_ref iv = ir_LOAD_I64(ir_ADD_OFFSET(
            ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
            (intptr_t)JIT_OFF_XPVIV_IV));
        ok_ends[n_ok] = ir_END();
        ok_vals[n_ok] = ir_NE(iv, ir_CONST_I64(0));
        n_ok++;
    }
    ir_IF_FALSE(if_iv);

    /* Plain non-object reference (very hot for tree/hash/array traversal). */
    if_rok = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                         ir_CONST_U32(SVf_ROK)));
    ir_IF_TRUE(if_rok);
    {
        ir_ref rv  = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
        ir_ref rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
        ir_ref if_obj = ir_IF(ir_NE(ir_AND_U32(rvf, ir_CONST_U32(SVs_OBJECT)), ir_CONST_U32(0)));
        ir_IF_TRUE_cold(if_obj);
        e->emit_fail(ctx, e->fail_ctx);
        ir_IF_FALSE(if_obj);
        ok_ends[n_ok] = ir_END();
        ok_vals[n_ok] = ir_CONST_BOOL(1);
        n_ok++;
    }
    ir_IF_FALSE(if_rok);

    /* Plain SVf_POK (including PL_sv_yes/PL_sv_no and dualvars): "" and "0" are false. */
    if_pok = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVf_POK | SVs_GMG | SVf_ROK)),
                         ir_CONST_U32(SVf_POK)));
    ir_IF_TRUE(if_pok);
    pv_cur = ir_LOAD_U64(ir_ADD_OFFSET(
        ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
        (intptr_t)JIT_OFF_XPV_CUR));
    if_cur_z = ir_IF(ir_EQ(pv_cur, ir_CONST_U64(0)));
    ir_IF_TRUE(if_cur_z);
    ok_ends[n_ok] = ir_END();
    ok_vals[n_ok] = ir_CONST_BOOL(0);
    n_ok++;
    ir_IF_FALSE(if_cur_z);
    if_c0 = ir_IF(ir_EQ(pv_cur, ir_CONST_U64(1)));
    ir_IF_TRUE(if_c0);
    pvx = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_PVX));
    b0 = ir_LOAD_U8(pvx);
    ok_ends[n_ok] = ir_END();
    ok_vals[n_ok] = ir_NE(b0, ir_CONST_U8('0'));
    n_ok++;
    ir_IF_FALSE(if_c0);
    ok_ends[n_ok] = ir_END();
    ok_vals[n_ok] = ir_CONST_BOOL(1);
    n_ok++;
    ir_IF_FALSE(if_pok);

    if_nv = ir_IF(ir_EQ(ir_AND_U32(f, ir_CONST_U32(JIT_SV_READ_NV_MASK | SVf_POK)),
                        ir_CONST_U32(JIT_SV_READ_NV_EXPECT)));
    ir_IF_TRUE(if_nv);
    {
        ir_ref dv = ir_LOAD_D(ir_ADD_OFFSET(
            ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_ANY)),
            (intptr_t)JIT_OFF_XPVNV_NV));
        ok_ends[n_ok] = ir_END();
        ok_vals[n_ok] = ir_NE(dv, ir_CONST_DOUBLE(0.0));
        n_ok++;
    }
    ir_IF_FALSE(if_nv);

    /* Cleared undef scalars (SVt_NULL..SVt_PVMG with no OK flags and no get-magic). */
    if_null = ir_IF(ir_AND_B(
        ir_EQ(ir_AND_U32(f, ir_CONST_U32(SVf_OK | SVs_GMG)), ir_CONST_U32(0)),
        ir_ULE(ir_AND_U32(f, ir_CONST_U32(SVTYPEMASK)), ir_CONST_U32(SVt_PVMG))));
    ir_IF_TRUE(if_null);
    ok_ends[n_ok] = ir_END();
    ok_vals[n_ok] = ir_CONST_BOOL(0);
    n_ok++;
    ir_IF_FALSE_cold(if_null);
    e->emit_fail(ctx, e->fail_ctx);

    ir_MERGE_N(n_ok, ok_ends);
    return ir_PHI_N(IR_BOOL, n_ok, ok_vals);
}

ir_ref
jit_sv_emit_rv_to_container(const JitSvEmit *e, ir_ref sv,
                            bool is_hv, bool is_write)
{
    ir_ctx *ctx = e->ctx;
    U32 mask = is_hv ? JIT_HV_PLAIN_MASK
                     : (is_write ? JIT_AV_WRITE_MASK : JIT_AV_PLAIN_MASK);
    U32 exp  = is_hv ? JIT_HV_PLAIN_EXPECT
                     : (is_write ? JIT_AV_WRITE_EXPECT : JIT_AV_PLAIN_EXPECT);
    ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref if_not_rok = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK | SVs_GMG)),
                                    ir_CONST_U32(SVf_ROK)));
    ir_ref rv, rvf, if_bad, if_obj, end_obj_ok, end_not_obj;

    ir_IF_TRUE_cold(if_not_rok);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_not_rok);

    rv  = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
    rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
    if_bad = ir_IF(ir_NE(ir_AND_U32(rvf, ir_CONST_U32(mask)), ir_CONST_U32(exp)));
    ir_IF_TRUE_cold(if_bad);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_bad);

    if_obj = ir_IF(ir_NE(ir_AND_U32(rvf, ir_CONST_U32(SVs_OBJECT)), ir_CONST_U32(0)));
    ir_IF_TRUE_cold(if_obj);
    {
        ir_ref stash = ir_LOAD_A(ir_ADD_OFFSET(
            ir_LOAD_A(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_ANY)),
            (intptr_t)JIT_OFF_XPVMG_STASH));
        ir_ref if_st = ir_IF(ir_NE(stash, ir_CONST_ADDR(NULL)));
        ir_ref end_st_ok, end_no_st;
        ir_IF_TRUE(if_st);
        {
            ir_ref stf = ir_LOAD_U32(ir_ADD_OFFSET(stash, (intptr_t)JIT_OFF_SV_FLAGS));
            ir_ref if_amg = ir_IF(ir_NE(ir_AND_U32(stf, ir_CONST_U32(SVf_AMAGIC)),
                                        ir_CONST_U32(0)));
            ir_ref end_amg_ok, end_no_amg;
            ir_IF_TRUE_cold(if_amg);
            {
#ifdef MULTIPLICITY
                if (e->thx_ref != IR_UNUSED) {
                    ir_ref ok_deref = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_stash_allows_direct_deref),
                                                e->thx_ref, stash, ir_CONST_BOOL(is_hv ? 1 : 0));
                    ir_ref if_ovl = ir_IF(ir_EQ(ok_deref, ir_CONST_BOOL(0)));
                    ir_IF_TRUE_cold(if_ovl);
                    e->emit_fail(ctx, e->fail_ctx);
                    ir_IF_FALSE(if_ovl);
                    end_amg_ok = ir_END();
                }
                else {
                    e->emit_fail(ctx, e->fail_ctx);
                    end_amg_ok = IR_UNUSED;
                }
#else
                ir_ref ok_deref = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_stash_allows_direct_deref),
                                            stash, ir_CONST_BOOL(is_hv ? 1 : 0));
                ir_ref if_ovl = ir_IF(ir_EQ(ok_deref, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_ovl);
                e->emit_fail(ctx, e->fail_ctx);
                ir_IF_FALSE(if_ovl);
                end_amg_ok = ir_END();
#endif
            }
            ir_IF_FALSE(if_amg);
            if (end_amg_ok != IR_UNUSED) {
                end_no_amg = ir_END();
                ir_MERGE_2(end_amg_ok, end_no_amg);
            }
            end_st_ok = ir_END();
        }
        ir_IF_FALSE(if_st);
        end_no_st = ir_END();
        ir_MERGE_2(end_st_ok, end_no_st);
        end_obj_ok = ir_END();
    }
    ir_IF_FALSE(if_obj);
    end_not_obj = ir_END();
    ir_MERGE_2(end_obj_ok, end_not_obj);
    return rv;
}

ir_ref
jit_sv_emit_pad_container(const JitSvEmit *e, ir_ref sv, bool is_hv)
{
    ir_ctx *ctx = e->ctx;
    ir_ref f = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
    U32 mask = is_hv ? JIT_HV_PLAIN_MASK : JIT_AV_PLAIN_MASK;
    U32 exp  = is_hv ? JIT_HV_PLAIN_EXPECT : JIT_AV_PLAIN_EXPECT;
    ir_ref if_bad = ir_IF(ir_NE(ir_AND_U32(f, ir_CONST_U32(mask)), ir_CONST_U32(exp)));
    ir_IF_TRUE_cold(if_bad);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_bad);
    return sv;
}

ir_ref
jit_sv_emit_av_fetch(const JitSvEmit *e, ir_ref av, ir_ref idx,
                     bool is_defer, bool is_write)
{
    ir_ctx *ctx = e->ctx;
    ir_ref thx_ref = e->thx_ref;
    ir_ref fill, if_inb;
    ir_ref ok_ends[3], ok_vals[3];
    uint32_t n_ok = 0;
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    if (is_write) {
        ir_ref avf = ir_LOAD_U32(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_FLAGS));
        ir_ref if_bad_av = ir_IF(ir_NE(ir_AND_U32(avf, ir_CONST_U32(JIT_AV_WRITE_MASK)),
                                       ir_CONST_U32(JIT_AV_WRITE_EXPECT)));
        ir_IF_TRUE_cold(if_bad_av);
        e->emit_fail(ctx, e->fail_ctx);
        ir_IF_FALSE(if_bad_av);
    }

    fill = ir_LOAD_I64(ir_ADD_OFFSET(
        ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_ANY)),
        (intptr_t)JIT_OFF_XPVAV_FILL));
    if_inb = ir_IF(ir_AND_B(ir_GE(fill, ir_CONST_I64(0)), ir_ULE(idx, fill)));

    ir_IF_TRUE(if_inb);
    {
        ir_ref arr  = ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_AV_ARRAY));
        ir_ref elem = ir_LOAD_A(ir_ADD_A(arr, ir_SHL_A(ir_BITCAST_A(idx), ir_CONST_ADDR(3))));
        ir_ref if_null = ir_IF(ir_EQ(elem, ir_CONST_ADDR(NULL)));
        ir_IF_TRUE_cold(if_null);
        if (is_defer) {
            e->emit_fail(ctx, e->fail_ctx);
        }
        else {
            ok_ends[n_ok] = ir_END();
            ok_vals[n_ok] = JIT_SV_PL_ADDR(thx_ref, sv_undef);
            n_ok++;
        }
        ir_IF_FALSE(if_null);
        ok_ends[n_ok] = ir_END();
        ok_vals[n_ok] = elem;
        n_ok++;
    }
    ir_IF_FALSE(if_inb);
    if (is_defer) {
        e->emit_fail(ctx, e->fail_ctx);
    }
    else {
        ir_ref if_neg = ir_IF(ir_LT(idx, ir_CONST_I64(0)));
        ir_IF_TRUE_cold(if_neg);
        e->emit_fail(ctx, e->fail_ctx);
        ir_IF_FALSE(if_neg);
        ok_ends[n_ok] = ir_END();
        ok_vals[n_ok] = JIT_SV_PL_ADDR(thx_ref, sv_undef);
        n_ok++;
    }

    if (n_ok == 1) {
        ir_BEGIN(ok_ends[0]);
        return ok_vals[0];
    }
    ir_MERGE_N(n_ok, ok_ends);
    return ir_PHI_N(IR_ADDR, n_ok, ok_vals);
}

ir_ref
jit_sv_emit_av_fill(const JitSvEmit *e, ir_ref av)
{
    ir_ctx *ctx = e->ctx;
    return ir_LOAD_I64(ir_ADD_OFFSET(
        ir_LOAD_A(ir_ADD_OFFSET(av, (intptr_t)JIT_OFF_SV_ANY)),
        (intptr_t)JIT_OFF_XPVAV_FILL));
}

ir_ref
jit_sv_emit_av_len(const JitSvEmit *e, ir_ref av, bool want_bool)
{
    ir_ctx *ctx = e->ctx;
    ir_ref fill = jit_sv_emit_av_fill(e, av);
    return want_bool ? ir_GE(fill, ir_CONST_I64(0))
                     : ir_ADD_I64(fill, ir_CONST_I64(1));
}

ir_ref
jit_sv_emit_hv_fetch_const(const JitSvEmit *e, ir_ref hv, SV *ksv,
                           ir_ref scratch_sv_slot, bool is_exists)
{
    ir_ctx *ctx = e->ctx;
    ir_ref thx_ref = e->thx_ref;
    HEK *hek = SvSHARED_HEK_FROM_PV(SvPVX_const(ksv));
    ir_ref target_hek = ir_CONST_ADDR(hek);
    ir_ref hash_u32   = ir_CONST_U32(hek->hek_hash);
    ir_ref hv_arr     = ir_LOAD_A(ir_ADD_OFFSET(hv, (intptr_t)JIT_OFF_HV_ARRAY));
    ir_ref if_no_arr  = ir_IF(ir_EQ(hv_arr, ir_CONST_ADDR(NULL)));
    ir_ref ok_ends[10], ok_vals[10];
    uint32_t n_ok = 0;
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    ir_IF_TRUE_cold(if_no_arr);
    ok_ends[n_ok] = ir_END();
    ok_vals[n_ok] = is_exists ? ir_CONST_BOOL(0) : JIT_SV_PL_ADDR(thx_ref, sv_undef);
    n_ok++;
    ir_IF_FALSE(if_no_arr);
    {
        ir_ref hv_max = ir_LOAD_A(ir_ADD_OFFSET(
            ir_LOAD_A(ir_ADD_OFFSET(hv, (intptr_t)JIT_OFF_SV_ANY)),
            (intptr_t)JIT_OFF_XPVHV_MAX));
        ir_ref bucket_idx = ir_AND_A(ir_ZEXT_A(hash_u32), hv_max);
        ir_ref he = ir_LOAD_A(ir_ADD_A(hv_arr, ir_SHL_A(bucket_idx, ir_CONST_ADDR(3))));
        ir_ref null_ends[4];
        ir_ref fb_ends[2];
        ir_ref hvf, if_kflags;
        uint32_t step;
        for (step = 0; step < 4; step++) {
            ir_ref if_null = ir_IF(ir_EQ(he, ir_CONST_ADDR(NULL)));
            ir_ref he_hek, if_hit;
            ir_IF_TRUE(if_null);
            null_ends[step] = ir_END();
            ir_IF_FALSE(if_null);

            he_hek = ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_HEK));
            if_hit = ir_IF(ir_EQ(he_hek, target_hek));
            ir_IF_TRUE(if_hit);
            ok_vals[n_ok] = is_exists ? ir_CONST_BOOL(1)
                                      : ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_VAL));
            ok_ends[n_ok] = ir_END();
            n_ok++;
            ir_IF_FALSE(if_hit);
            he = ir_LOAD_A(ir_ADD_OFFSET(he, (intptr_t)JIT_OFF_HE_NEXT));
        }
        fb_ends[0] = ir_END(); /* chain length >= 4 */

        /*
         * On bucket-chain miss, if SVphv_HASKFLAGS is set on the HV, the key
         * may still exist under a UTF-8-flagged HEK* (different pointer from
         * the non-UTF-8 compile-time shared HEK). Route to Perl fallback with
         * zero deopts and zero overhead on the fast hit path.
         */
        ir_MERGE_N(4, null_ends);
        hvf = ir_LOAD_U32(ir_ADD_OFFSET(hv, (intptr_t)JIT_OFF_SV_FLAGS));
        if_kflags = ir_IF(ir_NE(ir_AND_U32(hvf, ir_CONST_U32(SVphv_HASKFLAGS)),
                                ir_CONST_U32(0)));
        ir_IF_FALSE(if_kflags);
        ok_ends[n_ok] = ir_END();
        ok_vals[n_ok] = is_exists ? ir_CONST_BOOL(0) : JIT_SV_PL_ADDR(thx_ref, sv_undef);
        n_ok++;

        ir_IF_TRUE_cold(if_kflags);
        fb_ends[1] = ir_END();
        ir_MERGE_2(fb_ends[0], fb_ends[1]);
        {
            ir_ref ok, if_fail;
            if (is_exists) {
#ifdef MULTIPLICITY
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                               thx_ref, hv, ir_CONST_ADDR(ksv), hash_u32, scratch_sv_slot);
#else
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_exists_fallback),
                               hv, ir_CONST_ADDR(ksv), hash_u32, scratch_sv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                e->emit_fail(ctx, e->fail_ctx);
                ir_IF_FALSE(if_fail);
                ok_vals[n_ok] = ir_NE(ir_LOAD_I64(scratch_sv_slot), ir_CONST_I64(0));
                ok_ends[n_ok] = ir_END();
                n_ok++;
            }
            else {
#ifdef MULTIPLICITY
                ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                               thx_ref, hv, ir_CONST_ADDR(ksv), hash_u32, scratch_sv_slot);
#else
                ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_hv_fetch_rval_fallback),
                               hv, ir_CONST_ADDR(ksv), hash_u32, scratch_sv_slot);
#endif
                if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
                ir_IF_TRUE_cold(if_fail);
                e->emit_fail(ctx, e->fail_ctx);
                ir_IF_FALSE(if_fail);
                ok_vals[n_ok] = ir_LOAD_A(scratch_sv_slot);
                ok_ends[n_ok] = ir_END();
                n_ok++;
            }
        }
    }
    ir_MERGE_N(n_ok, ok_ends);
    return ir_PHI_N(is_exists ? IR_BOOL : IR_ADDR, n_ok, ok_vals);
}

ir_ref
jit_sv_emit_store_iv_fast(ir_ctx *ctx, ir_ref thx_ref,
                          ir_ref dst_sv, ir_ref iv_val)
{
    ir_ref sf    = ir_LOAD_U32(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref svt   = ir_AND_U32(sf, ir_CONST_U32(SVTYPEMASK));
    ir_ref fl_ok = ir_AND_B(
        ir_EQ(ir_AND_U32(sf, ir_CONST_U32(JIT_SV_WRITE_FLAGS_MASK)),
              ir_CONST_U32(JIT_SV_WRITE_IV_FLAGS)),
        ir_OR_B(ir_EQ(svt, ir_CONST_U32(SVt_IV)),
                ir_OR_B(ir_EQ(svt, ir_CONST_U32(SVt_PVIV)),
                        ir_EQ(svt, ir_CONST_U32(SVt_PVNV)))));
    ir_ref if_iv = ir_IF(fl_ok);
    ir_ref e0, e1, v1;
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    ir_IF_TRUE(if_iv);
    {
        ir_ref any_p = ir_LOAD_A(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_ANY));
        ir_STORE(ir_ADD_OFFSET(any_p, (intptr_t)JIT_OFF_XPVIV_IV), iv_val);
        e0 = ir_END();
    }
    ir_IF_FALSE_cold(if_iv);
    {
#ifdef MULTIPLICITY
        v1 = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_store_iv_safe), thx_ref, dst_sv, iv_val);
#else
        v1 = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_store_iv_safe), dst_sv, iv_val);
#endif
        e1 = ir_END();
    }
    ir_MERGE_2(e0, e1);
    return ir_PHI_2(IR_BOOL, ir_CONST_BOOL(1), v1);
}

ir_ref
jit_sv_emit_store_sv_fast(ir_ctx *ctx, ir_ref thx_ref,
                          ir_ref dst_sv, ir_ref src_sv)
{
    ir_ref df  = ir_LOAD_U32(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref sf  = ir_LOAD_U32(ir_ADD_OFFSET(src_sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref dty = ir_AND_U32(df, ir_CONST_U32(SVTYPEMASK));
    ir_ref d_ok = ir_AND_B(
        ir_NE(dst_sv, src_sv),
        ir_AND_B(
            ir_AND_B(ir_UGE(dty, ir_CONST_U32(SVt_PV)), ir_ULE(dty, ir_CONST_U32(SVt_PVMG))),
            ir_EQ(ir_AND_U32(df, ir_CONST_U32(SVf_READONLY | SVf_PROTECT | SVs_GMG | SVs_SMG
                                              | SVs_RMG | SVf_ROK | SVf_IsCOW | SVf_FAKE | SVf_OOK)),
                  ir_CONST_U32(0))));
    ir_ref s_ok = ir_EQ(
        ir_AND_U32(sf, ir_CONST_U32(SVf_POK | SVf_IOK | SVf_NOK | SVp_IOK | SVp_NOK
                                    | SVf_ROK | SVf_UTF8 | SVs_GMG)),
        ir_CONST_U32(SVf_POK));
    ir_ref if_fl = ir_IF(ir_AND_B(d_ok, s_ok));
    ir_ref slow_ends[2], e_fast, e_slow, v_slow;
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    ir_IF_TRUE(if_fl);
    {
        ir_ref dpv  = ir_LOAD_A(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_PVX));
        ir_ref dany = ir_LOAD_A(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_ANY));
        ir_ref sany = ir_LOAD_A(ir_ADD_OFFSET(src_sv, (intptr_t)JIT_OFF_SV_ANY));
        ir_ref scur = ir_LOAD_I64(ir_ADD_OFFSET(sany, (intptr_t)JIT_OFF_XPV_CUR));
        ir_ref dlen = ir_LOAD_I64(ir_ADD_OFFSET(dany, (intptr_t)JIT_OFF_XPV_LEN));
        ir_ref fit  = ir_AND_B(
            ir_NE(dpv, ir_CONST_ADDR(NULL)),
            ir_AND_B(ir_ULE(scur, ir_CONST_I64(1)), ir_ULT(scur, dlen)));
        ir_ref if_fit = ir_IF(fit);
        ir_IF_TRUE(if_fit);
        {
            ir_ref if_one = ir_IF(ir_EQ(scur, ir_CONST_I64(1)));
            ir_ref b_e0, b_e1;
            ir_IF_TRUE(if_one);
            {
                ir_ref spv = ir_LOAD_A(ir_ADD_OFFSET(src_sv, (intptr_t)JIT_OFF_SV_PVX));
                ir_STORE(dpv, ir_LOAD_U8(spv));
                ir_STORE(ir_ADD_OFFSET(dpv, 1), ir_CONST_U8(0));
                b_e0 = ir_END();
            }
            ir_IF_FALSE(if_one);
            {
                ir_STORE(dpv, ir_CONST_U8(0));
                b_e1 = ir_END();
            }
            ir_MERGE_2(b_e0, b_e1);
            ir_STORE(ir_ADD_OFFSET(dany, (intptr_t)JIT_OFF_XPV_CUR), scur);
            {
                ir_ref nfl = ir_OR_U32(
                    ir_AND_U32(df, ir_CONST_U32(~(U32)(SVf_IOK | SVf_NOK | SVp_IOK | SVp_NOK
                                                       | SVf_ROK | SVf_UTF8 | SVf_IVisUV
                                                       | SVs_PADSTALE))),
                    ir_CONST_U32(SVf_POK | SVp_POK));
                ir_STORE(ir_ADD_OFFSET(dst_sv, (intptr_t)JIT_OFF_SV_FLAGS), nfl);
            }
            e_fast = ir_END();
        }
        ir_IF_FALSE_cold(if_fit);
        slow_ends[0] = ir_END();
    }
    ir_IF_FALSE_cold(if_fl);
    slow_ends[1] = ir_END();

    ir_MERGE_2(slow_ends[0], slow_ends[1]);
#ifdef MULTIPLICITY
    v_slow = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_store_sv_safe), thx_ref, dst_sv, src_sv);
#else
    v_slow = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_store_sv_safe), dst_sv, src_sv);
#endif
    e_slow = ir_END();

    ir_MERGE_2(e_fast, e_slow);
    return ir_PHI_2(IR_BOOL, ir_CONST_BOOL(1), v_slow);
}

ir_ref
jit_sv_emit_isa(const JitSvEmit *e, ir_ref sv, ir_ref class_sv,
                ir_ref tmp_iv_slot, ir_ref ic_ref)
{
    ir_ctx *ctx = e->ctx;
    ir_ref thx_ref = e->thx_ref;
    ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref if_gmg = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)));
    ir_ref if_rok, rv, rvf, if_obj, ok, if_fail;
    ir_ref ends[5], vals[5];
    int n_done = 0;
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    ir_IF_TRUE_cold(if_gmg);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_gmg);

    if_rok = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK)), ir_CONST_U32(0)));
    ir_IF_FALSE(if_rok);
    vals[n_done] = ir_CONST_BOOL(0);
    ends[n_done] = ir_END();
    n_done++;

    ir_IF_TRUE(if_rok);
    rv  = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
    rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
    if_obj = ir_IF(ir_NE(ir_AND_U32(rvf, ir_CONST_U32(SVs_OBJECT)), ir_CONST_U32(0)));
    ir_IF_FALSE(if_obj);
    vals[n_done] = ir_CONST_BOOL(0);
    ends[n_done] = ir_END();
    n_done++;

    ir_IF_TRUE(if_obj);
    if (ic_ref != IR_UNUSED) {
        ir_ref rv_any = ir_LOAD_A(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_ANY));
        ir_ref stash  = ir_LOAD_A(ir_ADD_OFFSET(rv_any, (intptr_t)JIT_OFF_XPVMG_STASH));
        ir_ref if_nst = ir_IF(ir_EQ(stash, ir_CONST_ADDR(NULL)));
        ir_ref miss_ends[6];
        int n_miss = 0;

        ir_IF_TRUE_cold(if_nst);
        vals[n_done] = ir_CONST_BOOL(0);
        ends[n_done] = ir_END();
        n_done++;

        ir_IF_FALSE(if_nst);
        {
            ir_ref p0_ref = ir_ADD_OFFSET(ic_ref, (intptr_t)offsetof(JitIsaPic, entries));
            ir_ref p1_ref = ir_ADD_OFFSET(p0_ref, (intptr_t)sizeof(JitIsaPicEntry));
            ir_ref st0    = ir_LOAD_A(ir_ADD_OFFSET(p0_ref, (intptr_t)offsetof(JitIsaPicEntry, stash)));
            ir_ref if_p0  = ir_IF(ir_EQ(stash, st0));
            ir_ref hit_ends[2], hit_entries[2];
            ir_ref entry_ref, hv_arr, if_nha, meta_ref, if_nm;
            ir_ref cur_pg, exp_pg, cur_cg, exp_cg, cur_sg, exp_sg, bad_gen, if_gen;

            ir_IF_TRUE(if_p0);
            hit_entries[0] = p0_ref;
            hit_ends[0]    = ir_END();

            ir_IF_FALSE(if_p0);
            {
                ir_ref st1   = ir_LOAD_A(ir_ADD_OFFSET(p1_ref, (intptr_t)offsetof(JitIsaPicEntry, stash)));
                ir_ref if_p1 = ir_IF(ir_EQ(stash, st1));
                ir_IF_TRUE(if_p1);
                hit_entries[1] = p1_ref;
                hit_ends[1]    = ir_END();
                ir_IF_FALSE_cold(if_p1);
                miss_ends[n_miss++] = ir_END();
            }

            ir_MERGE_2(hit_ends[0], hit_ends[1]);
            entry_ref = ir_PHI_2(IR_ADDR, hit_entries[0], hit_entries[1]);

            hv_arr = ir_LOAD_A(ir_ADD_OFFSET(stash, (intptr_t)JIT_OFF_HV_ARRAY));
            if_nha = ir_IF(ir_EQ(hv_arr, ir_CONST_ADDR(NULL)));
            ir_IF_TRUE_cold(if_nha);
            miss_ends[n_miss++] = ir_END();
            ir_IF_FALSE(if_nha);

            meta_ref = ir_LOAD_A(ir_ADD_OFFSET(entry_ref, (intptr_t)offsetof(JitIsaPicEntry, mro_meta)));
            if_nm    = ir_IF(ir_EQ(meta_ref, ir_CONST_ADDR(NULL)));
            ir_IF_TRUE_cold(if_nm);
            miss_ends[n_miss++] = ir_END();
            ir_IF_FALSE(if_nm);

            cur_pg = ir_LOAD_U32(ir_ADD_OFFSET(meta_ref, (intptr_t)JIT_OFF_MROMETA_PKG_GEN));
            exp_pg = ir_LOAD_U32(ir_ADD_OFFSET(entry_ref, (intptr_t)offsetof(JitIsaPicEntry, pkg_gen)));
            cur_cg = ir_LOAD_U32(ir_ADD_OFFSET(meta_ref, (intptr_t)JIT_OFF_MROMETA_CACHE_GEN));
            exp_cg = ir_LOAD_U32(ir_ADD_OFFSET(entry_ref, (intptr_t)offsetof(JitIsaPicEntry, cache_gen)));
            cur_sg = ir_LOAD_U32(JIT_SV_PL_ADDR(thx_ref, sub_generation));
            exp_sg = ir_LOAD_U32(ir_ADD_OFFSET(entry_ref, (intptr_t)offsetof(JitIsaPicEntry, sub_gen)));
            bad_gen = ir_OR_B(ir_OR_B(ir_NE(cur_pg, exp_pg), ir_NE(cur_cg, exp_cg)),
                              ir_NE(cur_sg, exp_sg));
            if_gen = ir_IF(bad_gen);
            ir_IF_TRUE_cold(if_gen);
            miss_ends[n_miss++] = ir_END();
            ir_IF_FALSE(if_gen);

            vals[n_done] = ir_NE(ir_LOAD_U8(ir_ADD_OFFSET(entry_ref,
                                                          (intptr_t)offsetof(JitIsaPicEntry, result))),
                                 ir_CONST_U8(0));
            ends[n_done] = ir_END();
            n_done++;
        }

        /* Cold miss path: verify and populate 2-entry IC */
        ir_MERGE_N(n_miss, miss_ends);
#ifdef MULTIPLICITY
        ok = ir_CALL_5(IR_BOOL, ir_CONST_ADDR(jit_sv_isa_check_pic),
                       thx_ref, sv, class_sv, ic_ref, tmp_iv_slot);
#else
        ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_isa_check_pic),
                       sv, class_sv, ic_ref, tmp_iv_slot);
#endif
        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
        ir_IF_TRUE_cold(if_fail);
        e->emit_fail(ctx, e->fail_ctx);
        ir_IF_FALSE(if_fail);
        vals[n_done] = ir_NE(ir_LOAD_I64(tmp_iv_slot), ir_CONST_I64(0));
        ends[n_done] = ir_END();
        n_done++;
    }
    else {
#ifdef MULTIPLICITY
        ok = ir_CALL_4(IR_BOOL, ir_CONST_ADDR(jit_sv_isa_check),
                       thx_ref, sv, class_sv, tmp_iv_slot);
#else
        ok = ir_CALL_3(IR_BOOL, ir_CONST_ADDR(jit_sv_isa_check),
                       sv, class_sv, tmp_iv_slot);
#endif
        if_fail = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
        ir_IF_TRUE_cold(if_fail);
        e->emit_fail(ctx, e->fail_ctx);
        ir_IF_FALSE(if_fail);
        vals[n_done] = ir_NE(ir_LOAD_I64(tmp_iv_slot), ir_CONST_I64(0));
        ends[n_done] = ir_END();
        n_done++;
    }

    ir_MERGE_N(n_done, ends);
    return ir_PHI_N(IR_BOOL, n_done, vals);
}

ir_ref
jit_sv_emit_is_blessed(const JitSvEmit *e, ir_ref sv)
{
    ir_ctx *ctx = e->ctx;
    ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref if_gmg = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)));
    ir_ref if_rok, rv, rvf;
    ir_ref ends[2], vals[2];

    ir_IF_TRUE_cold(if_gmg);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_gmg);

    /*
     * Perl's pp_blessed returns &PL_sv_undef iff !SvROK(sv) || !SvOBJECT(SvRV(sv)).
     * For any SvOBJECT referent (including deleted stashes, which sv_ref maps
     * to "__ANON__"), blessed($x) always returns a defined string.
     */
    if_rok = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK)), ir_CONST_U32(0)));
    ir_IF_FALSE(if_rok);
    vals[0] = ir_CONST_BOOL(0);
    ends[0] = ir_END();

    ir_IF_TRUE(if_rok);
    rv  = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
    rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
    vals[1] = ir_NE(ir_AND_U32(rvf, ir_CONST_U32(SVs_OBJECT)), ir_CONST_U32(0));
    ends[1] = ir_END();

    ir_MERGE_N(2, ends);
    return ir_PHI_N(IR_BOOL, 2, vals);
}

ir_ref
jit_sv_emit_reftype_eq(const JitSvEmit *e, ir_ref sv, U32 target_svtype,
                       bool is_ne, const COP *cop)
{
    ir_ctx *ctx = e->ctx;
    ir_ref thx_ref = e->thx_ref;
    ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref if_gmg = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)));
    ir_ref if_rok, rv, rvf, svt, ok, if_warn;
    ir_ref ends[2], vals[2];
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    ir_IF_TRUE_cold(if_gmg);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_gmg);

    if_rok = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK)), ir_CONST_U32(0)));
    ir_IF_FALSE_cold(if_rok);
#ifdef MULTIPLICITY
    ok = ir_CALL_2(IR_BOOL, ir_CONST_ADDR(jit_sv_reftype_nonref_ok),
                   thx_ref, ir_CONST_ADDR(cop));
#else
    ok = ir_CALL_1(IR_BOOL, ir_CONST_ADDR(jit_sv_reftype_nonref_ok),
                   ir_CONST_ADDR(cop));
#endif
    if_warn = ir_IF(ir_EQ(ok, ir_CONST_BOOL(0)));
    ir_IF_TRUE_cold(if_warn);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_warn);
    vals[0] = ir_CONST_BOOL(is_ne ? 1 : 0);
    ends[0] = ir_END();

    ir_IF_TRUE(if_rok);
    rv  = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
    rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
    svt = ir_AND_U32(rvf, ir_CONST_U32(SVTYPEMASK));
    vals[1] = is_ne ? ir_NE(svt, ir_CONST_U32(target_svtype))
                    : ir_EQ(svt, ir_CONST_U32(target_svtype));
    ends[1] = ir_END();

    ir_MERGE_2(ends[0], ends[1]);
    return ir_PHI_2(IR_BOOL, vals[0], vals[1]);
}

ir_ref
jit_sv_emit_blessed(const JitSvEmit *e, ir_ref sv, ir_ref targ_sv)
{
    ir_ctx *ctx = e->ctx;
    ir_ref thx_ref = e->thx_ref;
    ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref if_gmg = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)));
    ir_ref if_rok, rv, rvf, if_obj, targ_arg;
    ir_ref ends[3], vals[3];
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    ir_IF_TRUE_cold(if_gmg);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_gmg);

    if_rok = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK)), ir_CONST_U32(0)));
    ir_IF_FALSE(if_rok);
    vals[0] = JIT_SV_PL_ADDR(thx_ref, sv_undef);
    ends[0] = ir_END();

    ir_IF_TRUE(if_rok);
    rv  = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
    rvf = ir_LOAD_U32(ir_ADD_OFFSET(rv, (intptr_t)JIT_OFF_SV_FLAGS));
    if_obj = ir_IF(ir_NE(ir_AND_U32(rvf, ir_CONST_U32(SVs_OBJECT)), ir_CONST_U32(0)));
    ir_IF_FALSE(if_obj);
    vals[1] = JIT_SV_PL_ADDR(thx_ref, sv_undef);
    ends[1] = ir_END();

    ir_IF_TRUE(if_obj);
    targ_arg = (targ_sv != IR_UNUSED) ? targ_sv : ir_CONST_ADDR(NULL);
#ifdef MULTIPLICITY
    vals[2] = ir_CALL_3(IR_ADDR, ir_CONST_ADDR(jit_sv_blessed_str),
                        thx_ref, sv, targ_arg);
#else
    vals[2] = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_blessed_str),
                        sv, targ_arg);
#endif
    ends[2] = ir_END();

    ir_MERGE_N(3, ends);
    return ir_PHI_N(IR_ADDR, 3, vals);
}

ir_ref
jit_sv_emit_reftype(const JitSvEmit *e, ir_ref sv, ir_ref targ_sv)
{
    ir_ctx *ctx = e->ctx;
    ir_ref thx_ref = e->thx_ref;
    ir_ref sf = ir_LOAD_U32(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_FLAGS));
    ir_ref if_gmg = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVs_GMG)), ir_CONST_U32(0)));
    ir_ref if_rok, rv, targ_arg;
    ir_ref ends[2], vals[2];
#ifndef MULTIPLICITY
    (void)thx_ref;
#endif
    ir_IF_TRUE_cold(if_gmg);
    e->emit_fail(ctx, e->fail_ctx);
    ir_IF_FALSE(if_gmg);

    if_rok = ir_IF(ir_NE(ir_AND_U32(sf, ir_CONST_U32(SVf_ROK)), ir_CONST_U32(0)));
    ir_IF_FALSE(if_rok);
    vals[0] = JIT_SV_PL_ADDR(thx_ref, sv_undef);
    ends[0] = ir_END();

    ir_IF_TRUE(if_rok);
    rv = ir_LOAD_A(ir_ADD_OFFSET(sv, (intptr_t)JIT_OFF_SV_RV));
    targ_arg = (targ_sv != IR_UNUSED) ? targ_sv : ir_CONST_ADDR(NULL);
#ifdef MULTIPLICITY
    vals[1] = ir_CALL_3(IR_ADDR, ir_CONST_ADDR(jit_sv_reftype_str),
                        thx_ref, rv, targ_arg);
#else
    vals[1] = ir_CALL_2(IR_ADDR, ir_CONST_ADDR(jit_sv_reftype_str),
                        rv, targ_arg);
#endif
    ends[1] = ir_END();

    ir_MERGE_2(ends[0], ends[1]);
    return ir_PHI_2(IR_ADDR, vals[0], vals[1]);
}
