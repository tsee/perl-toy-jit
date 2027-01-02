#ifndef PERL_JIT_FRONTEND_INTERNAL_H
#define PERL_JIT_FRONTEND_INTERNAL_H

#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"

#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_frontend.h"

#define JIT_FE_MAX_OPS       256
#define JIT_MAX_INLINE_CALLS 16
#define JIT_MAX_PUSH_SITES   16
#define JIT_MAX_COLD_EXITS   16
#define JIT_MAX_MARK_DEPTH   4
#define JIT_MAX_INLINE_ARGS  4
#define JIT_MAX_CALLEE_OPS   32
#define JIT_MAX_CALLEE_LEX   8
#define JIT_MDEREF_MAX_STEPS 8

typedef struct {
    PADOFFSET padix;
    U32       fieldix;
} JitMethField;

typedef struct {
    PADOFFSET callee_padix;
    SV       *sv;
    U16       caller_var_idx;
    U8        flags;
    bool      force_sv;
} JitCalleeLex;

typedef struct {
    U8           argc;
    PADOFFSET    param_padix[JIT_MAX_INLINE_ARGS];
    U16          n_fields;
    JitMethField fields[JIT_MAX_VARS];
    U16          n_lex;
    JitCalleeLex lex[JIT_MAX_CALLEE_LEX];
    OP          *ops[JIT_MAX_CALLEE_OPS];
    U16          num_ops;
    bool         is_branching;
    bool         invert_cond;
    OP          *cond_ops[JIT_MAX_CALLEE_OPS];
    U16          num_cond_ops;
    OP          *then_ops[JIT_MAX_CALLEE_OPS];
    U16          num_then_ops;
    OP          *else_ops[JIT_MAX_CALLEE_OPS];
    U16          num_else_ops;
    bool         wants_f64;
    bool         has_sv_mem_write;
    bool         ret_is_arith;
    I8           ret_param_idx;
    bool         returns_val;
    JitType      ret_type;
} FeCalleePlan;

typedef enum {
    CTOR_VAL_ARG_HASH = 1,
    CTOR_VAL_PARAM,
    CTOR_VAL_CONST
} FeCtorValKind;

typedef struct {
    SV           *out_key;
    FeCtorValKind kind;
    I8            arg_idx;
    OP           *const_op;
    bool          has_dor;
    OP           *dor_rhs_op;
    I8            dor_param_idx;
} FeCtorField;

typedef struct {
    bool        is_ctor;
    bool        bless_with_class;
    U8          nfields;
    FeCtorField fields[JIT_ANON_MAX_ITEMS / 2];
} FeCtorPlan;

typedef struct {
    OP          *pushmark_op;
    OP          *dispatch_op;
    OP          *entersub_op;
    bool         is_method;
    bool         is_class_method;
    bool         is_sub_jit;
    bool         is_perl_call;
    U8           argc;
    CV          *callee_cv;
    HV          *expected_stash;
    U16          guard_idx;
    JitRegion   *sub_reg;
    SV          *perl_dispatch_sv;
    OP          *perl_callee_first_op;
    CV          *perl_callee_cv;
    FeCalleePlan plan;
    FeCtorPlan   ctor;
} FeInlineCall;

typedef struct {
    OP *pushmark_op;
    OP *padav_op;
    OP *rv2av_op;
    OP *push_op;
} FePushSite;

typedef struct {
    I32           snap_id;
    int           stk_base;
    FeInlineCall *ic;
    OP           *push_op;
    OP           *push_rv2av_op;
    OP           *return_op;
    OP           *anon_op;
} FeMarkFrame;

typedef struct {
    I32       val_id;
    JitType   type;
    bool      is_pad_lval;
    bool      is_sv_lval;
    PADOFFSET padix;
} OpStackEntry;

typedef struct {
    OP  *leader_op;
    U16  bb_id;
    bool is_header;
    bool is_continue;
    bool is_exit;
} BlockMapEntry;

typedef enum {
    MSTEP_RV_HV = 1,
    MSTEP_PAD_HV,
    MSTEP_RV_AV,
    MSTEP_PAD_AV
} MderefStepKind;

typedef struct {
    MderefStepKind kind;
    PADOFFSET      root_padix;
    bool           root_is_defgv;
    bool           is_const_idx;
    SV            *key_sv;
    IV             av_const_idx;
    PADOFFSET      idx_padix;
} MderefStep;

typedef struct {
    U16        num_steps;
    bool       is_defer;
    bool       is_mod;
    bool       is_exists;
    bool       is_delete;
    MderefStep steps[JIT_MDEREF_MAX_STEPS];
} MderefPlan;

typedef struct {
#ifdef MULTIPLICITY
    PerlInterpreter *my_perl;
#endif
    JitFunc       *fn;
    JitRejectInfo *rej;
    OP            *entry_op;
    OP            *cond_start;
    OP            *body_start;
    OP            *continue_op;
    OP            *leaveloop;
    OP            *exit_op;
    OP            *iter_op;
    OP            *lo_op;
    OP            *hi_op;
    I32            lo_val;
    I32            hi_val;
    I32            ary_av_val;
    I32            ary_base_val;
    I32            ary_fill_val;
    I32            const_true_val;
    I32            const_false_val;
    I32            iter_elem_var;
    I32            ary_ix_var;
    I32            open_mark_snap;
    I32            loop_local_sv[JIT_MAX_VARS];
    bool           op_wants_f64[JIT_FE_MAX_OPS];

    /* Discovered ops inside loop */
    OP            *ops[JIT_FE_MAX_OPS];
    U16            num_ops;
    FeInlineCall   inline_calls[JIT_MAX_INLINE_CALLS];
    U16            num_inline_calls;
    bool           has_perl_call;
    bool           has_rx_capture;
    FePushSite     push_sites[JIT_MAX_PUSH_SITES];
    U16            num_push_sites;
    OP            *cold_exits[JIT_MAX_COLD_EXITS];
    U16            num_cold_exits;

    /* Leader / block mapping */
    BlockMapEntry  bmap[JIT_MAX_BLOCKS];
    U16            num_bmap;
    U16            preheader_bb;
    U16            header_bb;
    U16            body_bb;
    U16            continue_bb;
    U16            latch_bb;
    U16            exit_bb;
    U16            empty_exit_bb;

    /* Per-block SSA state */
    I32            in_vals[JIT_MAX_BLOCKS][JIT_MAX_VARS];
    I32            out_vals[JIT_MAX_BLOCKS][JIT_MAX_VARS];
    bool           block_done[JIT_MAX_BLOCKS];
    COP           *in_cop[JIT_MAX_BLOCKS];
    U8             in_bdepth[JIT_MAX_BLOCKS];
    bool           has_in_stack_bool[JIT_MAX_BLOCKS];
    I32            in_stack_bool[JIT_MAX_BLOCKS];
    I32            out_stack_bool[JIT_MAX_BLOCKS];
    U8             in_stack_bool_val[JIT_MAX_BLOCKS];
    bool           has_in_stack_val[JIT_MAX_BLOCKS];
    I32            in_stack_val[JIT_MAX_BLOCKS];
    U8             in_stack_val_type[JIT_MAX_BLOCKS];
    I32            out_stack_val[JIT_MAX_BLOCKS];
    U8             out_stack_val_type[JIT_MAX_BLOCKS];

    /* Backedges to header_bb: pred_bb -> out_vals */
    U16            backedge_preds[JIT_MAX_PREDS];
    U16            num_backedges;
    I32            header_phis[JIT_MAX_VARS];

    /* Exits to exit_bb */
    U16            exit_preds[JIT_MAX_PREDS];
    bool           exit_pred_is_last[JIT_MAX_PREDS];
    U16            num_exit_preds;
} FeCtx;

/* jit_fe_cfg.c: loop shape, op discovery, multideref decoding, type inference */
I32         fe_find_or_add_var(FeCtx *fe, PADOFFSET padix, U8 flags);
I32         fe_find_or_add_ext_var(pTHX_ FeCtx *fe, SV *target_sv, U8 flags, bool force_sv);
I32         fe_find_var(const FeCtx *fe, PADOFFSET padix);
I32         fe_add_synthetic_var(FeCtx *fe, U8 flags, JitType type);
I32         fe_add_dyn_key_var(FeCtx *fe, U16 var_idx);
I32         fe_op_index(const FeCtx *fe, const OP *op);
bool        fe_op_wants_f64(const FeCtx *fe, const OP *op);
bool        fe_has_op(const FeCtx *fe, const OP *op);
bool        fe_is_cold_exit(const FeCtx *fe, const OP *op);
bool        fe_const_type(pTHX_ const OP *op, JitType *out_type, I64 *out_iv, double *out_nv);
bool        fe_reject(FeCtx *fe, const char *stage, const char *reason, const OP *op);
bool        fe_recognize_loop_shape(FeCtx *fe, OP *entry_op);
bool        fe_decode_multideref(pTHX_ const OP *op, MderefPlan *plan);
#ifdef ObjectFIELDS
bool        jit_extract_methstart_fields(const OP *ms_op, JitMethField *out, U16 max_out,
                                         U16 *out_count, U32 *out_max_fieldix);
#endif
bool        fe_detect_class_fields(pTHX_ FeCtx *fe);
FePushSite *fe_find_push_site_by_pushmark(FeCtx *fe, const OP *op);
FePushSite *fe_find_push_site_by_padav(FeCtx *fe, const OP *op);
FePushSite *fe_find_push_site_by_rv2av(FeCtx *fe, const OP *op);
FePushSite *fe_find_push_site_by_push(FeCtx *fe, const OP *op);
bool        fe_is_whitelisted_op(pTHX_ FeCtx *fe, OP *op);
int         fe_listop_argc(const OP *op);
OP         *fe_find_mark_consumer(OP *pushmark_op);
bool        fe_is_leaf_select_cond(const FeCtx *fe, const OP *op, OP **out_join);
bool        fe_discover_ops(pTHX_ FeCtx *fe);
bool        fe_init_var_types(pTHX_ FeCtx *fe);
bool        fe_infer_types(pTHX_ FeCtx *fe, const U16 *rpo_rev, U16 rpo_cnt);

/* jit_fe_inline.c: pure-leaf callee validation, recognition, and lowering */
FeInlineCall *fe_find_inline_call_by_pushmark(FeCtx *fe, const OP *op);
FeInlineCall *fe_find_inline_call_by_entersub(FeCtx *fe, const OP *op);
bool          fe_try_recognize_inline_call(pTHX_ FeCtx *fe, OP *pushmark_op, OP *entersub_op);
bool          fe_lower_inline_callee(pTHX_ FeCtx *fe, U16 *io_bb_id, const FeInlineCall *ic,
                                     const OpStackEntry *args, I32 *cur_vals,
                                     I32 cur_call_snap,
                                     OpStackEntry *out_res, bool *out_has_res);

/* jit_frontend.c: CFG leader mapping & shared lowering helpers */
I32  fe_find_bmap(const FeCtx *fe, const OP *op);
I32  fe_ensure_f64(FeCtx *fe, U16 bb_id, I32 val_id, JitType *io_type);
I32  fe_to_bool(FeCtx *fe, U16 bb_id, I32 val_id, JitType type);

#endif /* PERL_JIT_FRONTEND_INTERNAL_H */
