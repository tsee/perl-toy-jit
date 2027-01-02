#ifndef PERL_JIT_SUB_COMMON_H
#define PERL_JIT_SUB_COMMON_H

#include "jit_runtime.h"
#include "jit_ir.h"

/*
 * Shared sub-compiler infrastructure used by both stateless sub-JIT
 * (src/jit_sub.c) and stateful sub-JIT (src/jit_stateful_sub.c).
 * Unifies OP_MULTIDEREF decoding, padname inspection, OP_CONST typing,
 * and DAG CFG verification + RPO ordering.
 */

#define JIT_SUB_MDEREF_MAX_STEPS 6
#define JIT_SUB_CFG_MAX_BLOCKS   32

typedef enum {
    JIT_SMD_RV_HV = 1,
    JIT_SMD_PAD_HV,
    JIT_SMD_RV_AV,
    JIT_SMD_PAD_AV
} JitSubMdStepKind;

typedef struct {
    JitSubMdStepKind kind;
    PADOFFSET        root_padix;
    bool             root_is_defgv;
    bool             is_const_idx;
    SV              *key_sv;
    IV               av_const_idx;
    PADOFFSET        idx_padix;
} JitSubMdStep;

typedef struct {
    OP          *op;
    bool         is_defer;
    bool         is_mod;
    bool         is_exists;
    U8           end_container_kind; /* 0=elem, 1=HV (JT_HV), 2=AV (JT_AV) */
    U8           num_steps;
    JitSubMdStep steps[JIT_SUB_MDEREF_MAX_STEPS];
} JitSubMderefPlan;

/* Padname inspection helpers (excluding state variables). */
bool jit_sub_padname_is_outer(const PADNAMELIST *pnl, PADOFFSET padix, char sigil);
bool jit_sub_padname_is_local(const PADNAMELIST *pnl, PADOFFSET padix, char sigil);

/* Classify a clean non-magic, non-ref OP_CONST into JT_I64 / JT_F64 / JT_SV. */
bool jit_sub_const_info(pTHX_ const OP *op, JitType *out_t,
                        I64 *out_i, double *out_f, SV **out_sv);

/* Decode OP_MULTIDEREF (reads, exists, and OPf_MOD writes paired with OP_SASSIGN). */
bool jit_sub_decode_multideref(pTHX_ const OP *op, JitSubMderefPlan *plan,
                               IV max_defgv_idx, bool require_void_sassign,
                               bool allow_index_none);

/* Verify a 2-successor CFG rooted at block 0 is a strict DAG and optionally
 * compute reverse-RPO order and reachability flags. */
bool jit_sub_cfg_verify_dag_rpo(U16 num_blocks,
                                const U8 *num_succs,
                                const U16 (*succs)[2],
                                U16 *rpo_rev_out,
                                U16 *rpo_cnt_out,
                                bool *reachable_out);

#endif /* PERL_JIT_SUB_COMMON_H */
