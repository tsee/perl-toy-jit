#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_sub_common.h"

bool
jit_sub_padname_is_outer(const PADNAMELIST *pnl, PADOFFSET padix, char sigil)
{
    PADNAME *pn;
    if (padix == 0 || !pnl || padix > (PADOFFSET)PadnamelistMAX(pnl)) {
        return FALSE;
    }
    pn = PadnamelistARRAY(pnl)[padix];
    if (!pn || !PadnamePV(pn) || PadnamePV(pn)[0] != sigil
        || PadnameIsSTATE(pn) || !PadnameOUTER(pn)) {
        return FALSE;
    }
    return TRUE;
}

bool
jit_sub_padname_is_local(const PADNAMELIST *pnl, PADOFFSET padix, char sigil)
{
    PADNAME *pn;
    if (padix == 0 || !pnl || padix > (PADOFFSET)PadnamelistMAX(pnl)) {
        return FALSE;
    }
    pn = PadnamelistARRAY(pnl)[padix];
    if (!pn || !PadnamePV(pn) || PadnamePV(pn)[0] != sigil
        || PadnameIsSTATE(pn) || PadnameOUTER(pn)) {
        return FALSE;
    }
    return TRUE;
}

bool
jit_sub_const_info(pTHX_ const OP *op, JitType *out_t,
                   I64 *out_i, double *out_f, SV **out_sv)
{
    SV *sv;
    PERL_UNUSED_CONTEXT;
    if (!op || op->op_type != OP_CONST) {
        return FALSE;
    }
    sv = cSVOPx_sv((OP *)op);
    if (!sv || SvGMAGICAL(sv) || SvROK(sv)) {
        return FALSE;
    }
    if (out_sv) *out_sv = sv;
    if (SvIsBOOL(sv)) {
        if (out_t) *out_t = JT_SV;
        return TRUE;
    }
    if ((SvFLAGS(sv) & JIT_SV_READ_IV_MASK) == JIT_SV_READ_IV_EXPECT
        && !(SvFLAGS(sv) & (SVf_NOK | SVf_POK))) {
        if (out_t) *out_t = JT_I64;
        if (out_i) *out_i = (I64)SvIVX(sv);
        return TRUE;
    }
    if ((SvFLAGS(sv) & JIT_SV_READ_NV_MASK) == JIT_SV_READ_NV_EXPECT
        && !(SvFLAGS(sv) & SVf_POK)) {
        if (out_t) *out_t = JT_F64;
        if (out_f) *out_f = (double)SvNVX(sv);
        return TRUE;
    }
    if (!SvOK(sv) || SvPOK(sv)) {
        if (out_t) *out_t = JT_SV;
        return TRUE;
    }
    return FALSE;
}

bool
jit_sub_decode_multideref(pTHX_ const OP *op, JitSubMderefPlan *plan,
                          IV max_defgv_idx, bool require_void_sassign,
                          bool allow_index_none)
{
    UNOP_AUX_item *items;
    UV actions;

    if (!op || op->op_type != OP_MULTIDEREF || !plan) {
        return FALSE;
    }
    if ((op->op_flags & OPf_WANT) != OPf_WANT_SCALAR
        && !((op->op_flags & OPf_MOD) && !(op->op_private & OPpLVAL_DEFER))) {
        return FALSE;
    }
    if (op->op_private & (OPpLVAL_INTRO | OPpMULTIDEREF_DELETE)) {
        return FALSE;
    }
    if ((op->op_flags & OPf_MOD) && !(op->op_private & OPpLVAL_DEFER)) {
        if (!op->op_next || op->op_next->op_type != OP_SASSIGN
            || (op->op_next->op_private & OPpASSIGN_BACKWARDS)) {
            return FALSE;
        }
        if (require_void_sassign
            && (op->op_next->op_flags & OPf_WANT) != OPf_WANT_VOID) {
            return FALSE;
        }
    }

    items = cUNOP_AUXx((OP *)op)->op_aux;
    if (!items) return FALSE;
    actions = items->uv;
    memset(plan, 0, sizeof(*plan));
    plan->op        = (OP *)op;
    plan->is_defer  = (op->op_private & OPpLVAL_DEFER) ? TRUE : FALSE;
    plan->is_mod    = (op->op_flags & OPf_MOD) ? TRUE : FALSE;
    plan->is_exists = (op->op_private & OPpMULTIDEREF_EXISTS) ? TRUE : FALSE;
    if (plan->is_exists && (plan->is_mod || plan->is_defer)) {
        return FALSE;
    }

    while (1) {
        UV act = actions & MDEREF_ACTION_MASK;
        UV idx_kind = actions & MDEREF_INDEX_MASK;
        JitSubMdStep *st;
        bool is_hv = FALSE;

        if (act == MDEREF_reload) {
            actions = (++items)->uv;
            continue;
        }
        if (plan->num_steps >= JIT_SUB_MDEREF_MAX_STEPS) {
            return FALSE;
        }
        st = &plan->steps[plan->num_steps];
        memset(st, 0, sizeof(*st));

        switch (act) {
        case MDEREF_HV_padsv_vivify_rv2hv_helem:
            if (plan->num_steps != 0) return FALSE;
            st->kind = JIT_SMD_RV_HV;
            st->root_padix = (++items)->pad_offset;
            if (st->root_padix == 0) return FALSE;
            is_hv = TRUE;
            break;
        case MDEREF_HV_padhv_helem:
            if (plan->num_steps != 0) return FALSE;
            st->kind = JIT_SMD_PAD_HV;
            st->root_padix = (++items)->pad_offset;
            if (st->root_padix == 0) return FALSE;
            is_hv = TRUE;
            break;
        case MDEREF_HV_vivify_rv2hv_helem:
            if (plan->num_steps == 0) return FALSE;
            st->kind = JIT_SMD_RV_HV;
            is_hv = TRUE;
            break;
        case MDEREF_AV_padsv_vivify_rv2av_aelem:
            if (plan->num_steps != 0) return FALSE;
            st->kind = JIT_SMD_RV_AV;
            st->root_padix = (++items)->pad_offset;
            if (st->root_padix == 0) return FALSE;
            break;
        case MDEREF_AV_padav_aelem:
            if (plan->num_steps != 0) return FALSE;
            st->kind = JIT_SMD_PAD_AV;
            st->root_padix = (++items)->pad_offset;
            if (st->root_padix == 0) return FALSE;
            break;
        case MDEREF_AV_vivify_rv2av_aelem:
            if (plan->num_steps == 0) return FALSE;
            st->kind = JIT_SMD_RV_AV;
            break;
        case MDEREF_AV_gvav_aelem: {
            SV *gsv;
            if (plan->num_steps != 0) return FALSE;
            gsv = UNOP_AUX_item_sv(++items);
            if (gsv != (SV *)PL_defgv) return FALSE;
            st->kind = JIT_SMD_PAD_AV;
            st->root_is_defgv = TRUE;
            break;
        }
        default:
            return FALSE;
        }

        switch (idx_kind) {
        case MDEREF_INDEX_const:
            st->is_const_idx = TRUE;
            if (is_hv) {
                SV *ksv = UNOP_AUX_item_sv(++items);
                if (!ksv || !SvIsCOW_shared_hash(ksv) || SvUTF8(ksv)) {
                    return FALSE;
                }
                st->key_sv = ksv;
            }
            else {
                IV idx = (++items)->iv;
                if (idx < 0) return FALSE;
                if (st->root_is_defgv && idx >= max_defgv_idx) {
                    return FALSE;
                }
                st->av_const_idx = idx;
            }
            break;
        case MDEREF_INDEX_padsv:
            if (st->root_is_defgv) return FALSE;
            st->is_const_idx = FALSE;
            st->idx_padix = (++items)->pad_offset;
            if (st->idx_padix == 0) {
                return FALSE;
            }
            break;
        case MDEREF_INDEX_none:
            if (!allow_index_none || !(actions & MDEREF_FLAG_last)
                || plan->is_mod || plan->is_exists || plan->is_defer
                || st->root_is_defgv) {
                return FALSE;
            }
            plan->end_container_kind = is_hv ? 1 : 2;
            break;
        default:
            return FALSE;
        }

        plan->num_steps++;
        if (actions & MDEREF_FLAG_last) {
            break;
        }
        actions >>= MDEREF_SHIFT;
    }

    if (plan->num_steps == 0) return FALSE;
    if (plan->is_exists) {
        JitSubMdStepKind lk = plan->steps[plan->num_steps - 1].kind;
        if (lk != JIT_SMD_RV_HV && lk != JIT_SMD_PAD_HV) return FALSE;
    }
    if (plan->is_mod && !plan->is_defer) {
        const JitSubMdStep *last = &plan->steps[plan->num_steps - 1];
        if (last->root_is_defgv
            || (last->kind != JIT_SMD_RV_HV && last->kind != JIT_SMD_RV_AV)) {
            return FALSE;
        }
    }
    return TRUE;
}

bool
jit_sub_cfg_verify_dag_rpo(U16 num_blocks,
                           const U8 *num_succs,
                           const U16 (*succs)[2],
                           U16 *rpo_rev_out,
                           U16 *rpo_cnt_out,
                           bool *reachable_out)
{
    U8  color[JIT_SUB_CFG_MAX_BLOCKS];
    U16 dfs_bb[JIT_SUB_CFG_MAX_BLOCKS];
    U8  dfs_si[JIT_SUB_CFG_MAX_BLOCKS];
    U16 sp = 0;
    U16 rpo_cnt = 0;

    if (num_blocks == 0 || num_blocks > JIT_SUB_CFG_MAX_BLOCKS) {
        return FALSE;
    }
    memset(color, 0, sizeof(color));
    if (reachable_out) {
        memset(reachable_out, 0, num_blocks * sizeof(bool));
    }

    dfs_bb[0] = 0;
    dfs_si[0] = 0;
    color[0]  = 1;
    sp        = 1;

    while (sp > 0) {
        U16 b = dfs_bb[sp - 1];
        U8 si = dfs_si[sp - 1];
        if (si < num_succs[b]) {
            U16 nb = succs[b][si];
            dfs_si[sp - 1]++;
            if (nb >= num_blocks) {
                return FALSE;
            }
            if (color[nb] == 1) {
                return FALSE; /* cycle / backedge detected */
            }
            if (color[nb] == 0) {
                color[nb]  = 1;
                dfs_bb[sp] = nb;
                dfs_si[sp] = 0;
                sp++;
            }
        }
        else {
            color[b] = 2;
            if (reachable_out) {
                reachable_out[b] = TRUE;
            }
            if (rpo_rev_out) {
                rpo_rev_out[rpo_cnt] = b;
            }
            rpo_cnt++;
            sp--;
        }
    }
    if (rpo_cnt_out) {
        *rpo_cnt_out = rpo_cnt;
    }
    return rpo_cnt > 0;
}
