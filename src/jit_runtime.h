#ifndef PERL_JIT_RUNTIME_H
#define PERL_JIT_RUNTIME_H

#include "EXTERN.h"
#include "perl.h"

#define JIT_MAX_ENTRY_DEOPTS         16
#define JIT_MAX_MID_DEOPTS           16
#define JIT_MAX_CONSEC_SSUB_DEOPTS   16
#define JIT_MIN_ADAPTIVE_SSUB_DEOPTS 32
#define JIT_MIN_ADAPTIVE_SSUB_BAIL   16
#define JIT_MAX_LOOP_COLD_EXITS      64
#define JIT_MAX_CALL_GUARDS    16
#define JIT_MAX_CCLASS_SPECS   16
#define JIT_MAX_TOK_RX_SPECS   16
#define JIT_MAX_TRANS_SPECS    16
#define JIT_MAX_SUBST_SPECS    16
#define JIT_MAX_SUB_CALL_SITES  16
#define JIT_MAX_PERL_CALL_SITES 16
#define JIT_PERL_CALL_MAX_ARGS  12
#define JIT_MAX_ANON_SITES      16
#define JIT_ANON_MAX_ITEMS      16

#define JIT_CCLASS_ANCHORED_1 0x01
#define JIT_CCLASS_NON_ASCII  0x02
#define JIT_CCLASS_DEOPT_HIGH 0x04
#define JIT_CCLASS_IS_DYN_QR  0x08

typedef struct {
    U64     lo_mask;
    U64     hi_mask;
    U8      flags;
    PMOP   *pm_op;
    REGEXP *expected_rx;
    REGEXP *priv_rx;
} JitCclassSpec;

#define JIT_TRANS_IS_R        0x01
#define JIT_TRANS_IDENTICAL   0x02
#define JIT_TRANS_DELETE      0x04
#define JIT_TRANS_SQUASH      0x08
#define JIT_TRANS_SIMPLE_LUT  0x10
#define JIT_TRANS_WANT_COUNT  0x20

typedef struct {
    U8     flags;
    U8     fast_lut[256];
    short  map[256];
    SV    *out_sv;
} JitTransSpec;

#define JIT_SUBST_LITERAL          0x01
#define JIT_SUBST_CCLASS           0x02
#define JIT_SUBST_GLOBAL           0x04
#define JIT_SUBST_NONDESTRUCT      0x08
#define JIT_SUBST_PLUS             0x10
#define JIT_SUBST_ANCHOR_START     0x20
#define JIT_SUBST_ANCHOR_END_Z     0x40
#define JIT_SUBST_ANCHOR_END_DOLL  0x80

#define JIT_SUBST_RET_VOID         0
#define JIT_SUBST_RET_BOOL         1
#define JIT_SUBST_RET_SV_COUNT     2
#define JIT_SUBST_RET_SV_R         3

typedef struct {
    U8      flags;
    U8      cclass_flags;
    U8      ret_mode;
    U8      lit_len;
    U8      lit[64];
    U64     lo_mask;
    U64     hi_mask;
    PMOP   *pm_op;
    SV     *out_sv;
    SV     *buf_sv;
} JitSubstSpec;

#define JIT_TOK_MAX_STEPS        12
#define JIT_TOK_LITERAL          1
#define JIT_TOK_CCLASS_1         2
#define JIT_TOK_CCLASS_PLUS      3
#define JIT_TOK_CCLASS_STAR      4
#define JIT_TOK_OPT_LIT_PLUS     5
#define JIT_TOK_CAP_START        6
#define JIT_TOK_CAP_END          7
#define JIT_TOK_LOOKAHEAD_LIT    8
#define JIT_TOK_LOOKAHEAD_CCLASS 9

typedef struct {
    U8  op;
    U8  lit;
    U8  cflags;
    U64 lo;
    U64 hi;
} JitTokRxStep;

typedef struct {
    PMOP        *pm_op;
    REGEXP      *expected_rx;
    REGEXP      *priv_rx;
    OP          *regcomp_op;
    U8           num_steps;
    U8           has_cap;
    U8           is_continue;
    U8           is_dyn_qr;
    JitTokRxStep steps[JIT_TOK_MAX_STEPS];
} JitTokRxSpec;

typedef struct JitRegion JitRegion;
typedef struct JitSubSlot JitSubSlot;

#define JIT_METHOD_PIC_SIZE 2

typedef struct {
    HV              *stash;      /* pinned HV* stash of receiver (NULL = empty) */
    struct mro_meta *mro_meta;   /* HvMROMETA(stash) (guarded by HvARRAY(stash) != NULL) */
    U32              pkg_gen;    /* expected mro_meta->pkg_gen */
    U32              cache_gen;  /* expected mro_meta->cache_gen */
    CV              *callee_cv;  /* resolved CV* (validated via pkg_gen/cache_gen/cv_root) */
    OP              *cv_root;    /* expected CvROOT(callee_cv) */
    JitSubSlot      *sub_slot;   /* owning ref (released in jit_region_release) */
} JitMethodPicEntry;

typedef struct {
    SV               *dispatch_sv;
    COP              *call_cop;
    JitSubSlot       *sub_slot;
    CV               *direct_cv;    /* M18b: target CV* for direct calls (incl. CvCLONED) */
    JitMethodPicEntry pic[JIT_METHOD_PIC_SIZE]; /* M18a: 2-entry inline method PIC */
    U32               site_sub_gen;
    U8                is_method;
    U8                want_val;
    U8                argc;
    U16               iter_arg_mask;
    U8                arg_types[JIT_PERL_CALL_MAX_ARGS];
    PADOFFSET         arg_padix[JIT_PERL_CALL_MAX_ARGS];
} JitPerlCallRuntime;

typedef struct {
    U8        is_hash;
    U8        nitems;
    U8        stash_needs_recheck;
    PADOFFSET targ_padix;
    U8        item_types[JIT_ANON_MAX_ITEMS];
    SV       *const_keys[JIT_ANON_MAX_ITEMS / 2];
    U32       key_hashes[JIT_ANON_MAX_ITEMS / 2];
    SV       *box_svs[JIT_ANON_MAX_ITEMS];
    HV       *bless_stash;
} JitAnonRuntime;

typedef struct {
    HV              *stash;
    struct mro_meta *mro_meta;
    U32              pkg_gen;
    U32              cache_gen;
    U32              sub_gen;
    U8               result;
} JitIsaPicEntry;

typedef struct {
    JitIsaPicEntry entries[2];
    U8             next_evict;
} JitIsaPic;

typedef union {
    IV  iv;
    NV  nv;
    SV *sv;
} JitValue;

#define JIT_STATEFUL_MAX_ARGS 4

typedef struct {
    SV       *sv;                              /* offset 0: 1-SV return value when rc == 1 */
    AV       *push_av;                         /* non-NULL iff caller is list-push (want == 2) */
    CV       *callee_cv;                       /* M18b: live target CV* (shared code for CvCLONED) */
    U8        want;                            /* 0 = G_VOID, 1 = G_SCALAR, 2 = G_LIST (into push_av) */
    U8        argc;                            /* 0..JIT_STATEFUL_MAX_ARGS */
    U8        arg_types[JIT_STATEFUL_MAX_ARGS];/* JT_I64=1, JT_F64=2, JT_BOOL=3, JT_SV=4 */
    U8        did_deopt;                       /* 1 if stateful_fn invoked jit_stateful_sub_deopt */
    JitValue  args[JIT_STATEFUL_MAX_ARGS];
} JitStatefulRet;

typedef I32 (*JitStatefulSubFn)(pTHX_ JitStatefulRet *ret);

typedef enum {
    JIT_SLOT_NONE          = 0,
    JIT_SLOT_LOOP_WRAPPER  = 1,
    JIT_SLOT_STATEFUL_SUB  = 2,
    JIT_SLOT_STATELESS_SUB = 3
} JitSubSlotKind;

typedef struct JitStatefulFrame {
    struct JitStatefulFrame *prev;
    CV                      *cv;
    PAD                     *saved_comppad;
    SV                     **saved_curpad;
    I32                      saved_depth;
    U8                       prologue_block_depth;
    U8                       has_ret;
    U8                       pushed_sub_cx;
    U8                       want;
    U8                       prologue_shifted;
    U16                      num_locals;
    const PADOFFSET         *local_padix;
    const JitStatefulRet    *call_ret;
    SV                      *ret_sv;
} JitStatefulFrame;

typedef struct JitStatefulDeoptArgs {
    CV              *cv;
    OP              *deopt_op;
    COP             *deopt_cop;
    PAD             *saved_comppad;
    SV             **saved_curpad;
    const PADOFFSET *locals;
    const JitValue  *stk_vals;
    const U8        *stk_types;
    const U8        *mark_offs;
    JitStatefulRet  *ret;
    I32              saved_depth;
    U16              num_locals;
    U8               bdepth;
    U8               prologue_shifted;
    U8               n_stk;
    U8               n_marks;
    U8               has_locals;
} JitStatefulDeoptArgs;

typedef struct JitLoopWrapperFinishArgs {
    JitSubSlot       *slot;
    JitRegion        *lreg;
    CV               *cv;
    OP               *next_op;
    PAD              *saved_comppad;
    SV              **saved_curpad;
    OP               *saved_op;
    COP              *saved_cop;
    SSize_t           saved_sp;
    JitStatefulFrame *saved_sf;
} JitLoopWrapperFinishArgs;

typedef union JitSlotScratch {
    JitStatefulRet           sret;
    JitLoopWrapperFinishArgs lw_finish;
} JitSlotScratch;

struct JitSubSlot {
    OP               *first_op;
    CV               *callee_cv;
    OP               *cv_root;
    U32               refcnt;
    U32               sub_gen;
    U32               call_count;
    U8                kind;
    U8                in_table;
    U8                in_call;
    U8                compile_tried;
    U8                owns_region;
    U8                is_cloned;   /* M18b: 1 if shared across CvCLONED closures (callee_cv is NULL) */
    U8                _pad[2];
    JitRegion        *region;      /* non-owning unless owns_region == 1 */
    JitStatefulSubFn  stateful_fn;
    JitStatefulFrame  lw_frame;    /* exclusive to non-reentrant JIT_SLOT_LOOP_WRAPPER */
    JitSubSlot       *next;
};

typedef struct {
    CV              *cv;
    OP              *enterloop_op;
    COP             *cur_cop;
    const PADOFFSET *locals;
    U16              num_locals;
    U8               bdepth;
    U8               prologue_shifted;
    JitRegion       *cached_reg;
} JitStatefulLoopSite;

#define JIT_STATEFUL_RET_SENTINEL ((OP *)(uintptr_t)1)
#define JIT_LOOP_THROW_SENTINEL   ((OP *)(uintptr_t)3)

typedef enum {
    JIT_CGUARD_DIRECT = 1,
    JIT_CGUARD_METHOD = 2
} JitCallGuardKind;

typedef struct {
    JitCallGuardKind kind;
    GV              *gv;
    CV              *cv;
    OP              *cv_root;
    HV              *stash;
    char             pkg_name[128];
    STRLEN           pkg_len;
    U8               pkg_utf8;
    U32              pkg_gen;
    U32              cache_gen;
    U32              sub_gen;
} JitCallGuard;

typedef enum {
    JIT_DEOPT_ARITH_OVF   = 0,
    JIT_DEOPT_SIGNAL      = 1,
    JIT_DEOPT_TYPE_GUARD  = 2,
    JIT_DEOPT_COLD_BRANCH = 3
} JitDeoptReason;

typedef enum {
    DEOPT_DEST_PAD_IV = 0,
    DEOPT_DEST_PAD_NV,
    DEOPT_DEST_PAD_SV,
    DEOPT_DEST_PAD_LOCAL_ALIVE,
    DEOPT_DEST_EXT_IV,
    DEOPT_DEST_EXT_NV,
    DEOPT_DEST_EXT_SV,
    DEOPT_DEST_STACK_IV,
    DEOPT_DEST_STACK_NV,
    DEOPT_DEST_STACK_PAD_SV,
    DEOPT_DEST_STACK_SV
} DeoptDestKind;

typedef struct {
    DeoptDestKind kind;
    U16           val_idx;
    PADOFFSET     padix;
    U8            is_loop_local;
    SV           *ext_sv;
} DeoptSlot;

typedef enum {
    JIT_REBUILD_NONE         = 0,
    JIT_REBUILD_LAZYIV       = 1,
    JIT_REBUILD_PLAIN        = 2,
    JIT_REBUILD_PLAIN_BLOCK  = 3,
    JIT_REBUILD_LAZYIV_BLOCK = 4,
    JIT_REBUILD_ARY          = 5,
    JIT_REBUILD_ARY_BLOCK    = 6,
    JIT_REBUILD_ARY_ITER     = 7,
    JIT_REBUILD_LIST         = 8,
    JIT_REBUILD_LIST_BLOCK   = 9,
    JIT_REBUILD_LIST_ITER    = 10
} JitLoopRebuildKind;

typedef struct {
    OP              *resume_op;
    COP             *resume_cop;
    U16              num_slots;
    const DeoptSlot *slots;
    U8               rebuild_loop_cx;
    U8               block_depth;
    U8               check_signals;
    U8               loop_iter_is_defgv;
    U8               loop_is_reversed;
    PADOFFSET        loop_iter_padix;
    U16              loop_cur_val_idx;
    U16              loop_end_val_idx;
    U16              loop_ary_val_idx;
    U16              loop_elem_val_idx;
    U8               has_saved_curpm;
    U16              saved_curpm_val_idx;
    U8               push_mark_at_base;
    U8               mark_base_slot;
    LOOP            *loop_op;
    JitRegion       *region;
    JitDeoptReason   deopt_reason;
} DeoptSnapshot;

typedef OP *(*JitPpFn)(pTHX);

struct JitRegion {
    OP            *entry_op;
    JitPpFn        orig_ppaddr;
    JitPpFn        code_fn;
    OP            *exit_op;
    U32            deopt_count;
    U32            mid_deopt_count;
    U32            normal_exits;
    U32            cold_exit_count;
    U32            ssub_bailouts;
    DeoptSnapshot *snapshots;
    U16            num_snapshots;
    DeoptSlot     *slots_buf;
    JitCallGuard  *call_guards;
    U16            num_call_guards;
    JitCclassSpec *cclass_specs;
    U16            num_cclass_specs;
    JitTokRxSpec  *tok_rx_specs;
    U16            num_tok_rx_specs;
    JitTransSpec  *trans_specs;
    U16            num_trans_specs;
    JitSubstSpec       *subst_specs;
    U16                 num_subst_specs;
    JitPerlCallRuntime *perl_call_sites;
    U16                 num_perl_call_sites;
    JitAnonRuntime     *anon_sites;
    U16                 num_anon_sites;
    JitIsaPic          *isa_pics;
    U16                 num_isa_pics;
    SV                **pinned_svs;
    U16            num_pinned_svs;
    JitRegion    **pinned_sub_regs;
    U16            num_pinned_sub_regs;
    U32            refcnt;
    U8             sub_alive;
    CV            *sub_cv;
    OP            *sub_cv_root;
    GV            *sub_self_gv;
    U32            sub_gen;
    U8             sub_argc;
    U8             sub_min_argc;
    U16            sub_flags;
    U8             sub_param_types[4];
    U8             sub_ret_type;
    U8             loop_sub_eligible;
    U8             has_perl_calls;
    U8             no_direct_croak;
    U8             ssub_no_arg_alias;
    U16                  num_stateful_locals;
    PADOFFSET           *stateful_locals;
    JitStatefulLoopSite *stateful_loop_sites;
    U16                  num_stateful_loop_sites;
    void                *sub_inner_fn;
};

#define JIT_SUB_VARIADIC       0x01
#define JIT_SUB_HAS_MEM_WRITE  0x02
#define JIT_SUB_HAS_SCRATCH_SV 0x04
#define JIT_SUB_CLONED_OK      0x08
#define JIT_SUB_HAS_OUTER      0x10
#define JIT_SUB_EXACT_ARITY    0x20
#define JIT_SUB_HAS_LOOP       0x40
#define JIT_SUB_IS_STATEFUL    0x80
#define JIT_SUB_HAS_TAIL_RET   0x0100
#define JIT_SUB_SLURP_HV       0x0200

typedef enum {
    JIT_STATE_PROFILING = 0,
    JIT_STATE_COMPILED  = 1,
    JIT_STATE_REJECTED  = 2,
    JIT_STATE_DEOPTED   = 3
} JitEntryState;

typedef struct JitEntry {
    OP              *entry_op;
    JitPpFn          orig_ppaddr;
    U32              hits;
    U8               state;
    JitRegion       *region;
    struct JitEntry *next;
} JitEntry;

typedef struct {
    bool abi_ok;
    bool enabled;
    U32  disabled_threads;
    U32  threshold;
    UV   max_code_bytes;
    UV   rpeep_calls;
    UV   opfree_calls;
    UV   candidates_registered;
    UV   regions_compiled;
    UV   regions_rejected;
    UV   regions_disabled;
    UV   entry_bailouts;
    UV   mid_deopts;
    UV   cold_exits;
    UV   arena_bytes_mapped;
    UV   code_bytes_used;
} JitStats;

/* Lifecycle & XS control */
void jit_runtime_boot(pTHX);
void jit_runtime_clone(void);
void jit_runtime_disable(pTHX);
bool jit_runtime_enable(pTHX);
bool jit_runtime_abi_ok(void);
bool jit_runtime_is_enabled(void);
void jit_runtime_get_stats(JitStats *out);

typedef struct {
    const char *stage;
    const char *reason;
    OPCODE      bad_op;
    U32         op_flags;
    U32         op_private;
    const char *file;
    I32         line;
} JitRejectInfo;

#define JIT_MAX_REJECT_BUCKETS 512
typedef struct {
    const char *stage;
    const char *reason;
    OPCODE      bad_op;
    UV          count;
    char        sample_file[160];
    I32         sample_line;
} JitRejectBucket;

void jit_runtime_record_reject(pTHX_ const JitRejectInfo *rej);
U32  jit_runtime_get_rejects(JitRejectBucket *out, U32 max_out);

/* Hooks called from JIT.xs */
void jit_runtime_on_rpeep(pTHX_ OP *o);
void jit_runtime_on_opfree(pTHX_ OP *o);

#define JIT_TRACE_COMPILE  0x01U
#define JIT_TRACE_REJECT   0x02U
#define JIT_TRACE_DEOPT    0x04U
#define JIT_TRACE_BAILOUT  0x08U
#define JIT_TRACE_IR       0x10U
#define JIT_TRACE_IR_LOW   0x20U
#define JIT_TRACE_ASM      0x40U
#define JIT_TRACE_PERF     0x80U

/* Shared atomic / telemetry accessors for codegen */
U32  jit_runtime_disabled_threads(void);
U32 *jit_runtime_disabled_threads_addr(void);
JitStatefulFrame **jit_runtime_stateful_frame_addr(void);
U8  *jit_runtime_loop_catch_throw_addr(void);
I32 *jit_runtime_pending_jmp_ret_addr(void);
UV   jit_runtime_max_code_bytes(void);
void jit_runtime_record_arena_alloc(size_t mapped_delta, size_t used_delta);
U32  jit_runtime_trace_flags(void);
bool jit_runtime_trace_match(const char *label);

typedef struct {
    HEK *shared_hek;
    U32  hash;
    U32  pad_unused;
} JitDynKey;

/* Runtime helpers called from profiled ops & JIT-compiled machine code */
OP  *jit_profile_trampoline(pTHX);
OP  *jit_entry_bailout(pTHX_ JitRegion *reg);
void jit_runtime_record_mapgrep_deopt(pTHX_ JitRegion *reg);
void jit_enteriter_pop_2_clean_ivs(pTHX);
void jit_enteriter_pop_1_av(pTHX);
void jit_enteriter_pop_2_clean_ivs_def(pTHX);
void jit_enteriter_pop_1_av_def(pTHX);
void jit_av_refcnt_dec(pTHX_ AV *av);
void jit_enteriter_pop_list(pTHX);
void jit_loop_exit_push_want(pTHX_ U8 want_mode, bool is_last);
bool jit_hv_fetch_rval_fallback(pTHX_ HV *hv, SV *keysv, U32 hash, SV **out_sv);
bool jit_preheader_key_info(pTHX_ SV *keysv, JitDynKey *out);
bool jit_check_list_no_alias(pTHX_ SV **list_base, IV list_cnt, SV *sv);
void jit_sv_setiv_safe(pTHX_ SV *sv, IV val);
void jit_sv_setnv_safe(pTHX_ SV *sv, NV val);
bool jit_sv_store_iv_safe(pTHX_ SV *sv, IV val);
bool jit_sv_store_nv_safe(pTHX_ SV *sv, NV val);
bool jit_av_store_iv(pTHX_ AV *av, IV idx, IV val, AV *iter_av);
bool jit_av_store_nv(pTHX_ AV *av, IV idx, NV val, AV *iter_av);
bool jit_av_store_sv(pTHX_ AV *av, IV idx, SV *val, AV *iter_av);
bool jit_hv_store_iv(pTHX_ HV *hv, SV *keysv, U32 hash, IV val);
bool jit_hv_store_nv(pTHX_ HV *hv, SV *keysv, U32 hash, NV val);
bool jit_hv_store_sv(pTHX_ HV *hv, SV *keysv, U32 hash, SV *val);
bool jit_hv_delete_safe(pTHX_ HV *hv, SV *keysv, U32 hash, bool want_val, SV **out_sv);
bool jit_check_direct_cv(pTHX_ JitCallGuard *cg);
bool jit_check_method_gen(pTHX_ JitCallGuard *cg);
bool jit_sv_length(pTHX_ SV *sv, IV *out_len);
bool jit_sv_cmp_str(pTHX_ SV *a, SV *b, IV *out_cmp);
bool jit_sv_ord(pTHX_ SV *sv, IV *out_ord);
bool jit_sv_index(pTHX_ SV *big, SV *little, IV offset, bool has_offset, IV *out_pos);
bool jit_sv_store_sv_safe(pTHX_ SV *dst, SV *src);
bool jit_sv_set_undef_safe(pTHX_ SV *dst);
void jit_sv_clear_padlocal(pTHX_ SV *sv);
bool jit_sv_clear_padlocal_nothrow(pTHX_ SV *sv);
SSize_t jit_get_tmps_ix(pTHX);
void jit_unwind_tmps_above(pTHX_ SSize_t saved_ix, bool allow_destroy);
bool jit_analyze_cclass_rx(pTHX_ REGEXP *rx, U64 *out_lo, U64 *out_hi, U8 *out_flags);
bool jit_sv_match_cclass_record(pTHX_ JitCclassSpec *spec, SV *sv, IV match_pos);
bool jit_sv_match_cclass_scan(pTHX_ SV *sv, JitCclassSpec *spec, IV *out_match);
bool jit_analyze_trans_op(pTHX_ const OP *op, JitTransSpec *spec);
bool jit_sv_trans_ascii(pTHX_ SV *sv, JitTransSpec *spec, IV *out_count);
bool jit_analyze_subst_op(pTHX_ const OP *op, JitSubstSpec *spec);
bool jit_sv_subst_ascii(pTHX_ SV *sv, SV *repl_sv, JitSubstSpec *spec,
                        SV **out_sv_ptr, IV *out_bool_ptr);
bool jit_classify_capture_gv(pTHX_ GV *gv, I32 *out_paren);
bool jit_sv_match_general(pTHX_ SV *target, PMOP *pm, OP *regcomp_op,
                          SV *re_sv, IV *out_matched);
bool jit_analyze_tok_rx(pTHX_ PMOP *pm, REGEXP *rx, JitTokRxSpec *out);
bool jit_tok_rx_same_pattern(SV *rv, const REGEXP *expected);
bool jit_sv_match_tok_rx(pTHX_ SV *target, JitTokRxSpec *spec,
                         SV *re_sv, IV *out_matched);
bool jit_sv_pos_get(pTHX_ SV *sv, SV *targ, SV **out_sv);
bool jit_sv_pos_set(pTHX_ SV *target, SV *val_sv, IV val_iv, bool is_iv);
SV  *jit_rx_capture_get(pTHX_ GV *gv, I32 paren, SV *scratch);
SV  *jit_sv_join(pTHX_ const JitAnonRuntime *rt, const JitValue *vals);
SV  *jit_sv_sprintf(pTHX_ const JitAnonRuntime *rt, const JitValue *vals);
bool jit_sv_append_sv(pTHX_ SV *dst, SV *src);
bool jit_sv_multiconcat_n(pTHX_ SV *dst, const OP *op, const JitValue *args,
                          U32 type_mask, U8 nargs);
bool jit_sv_ref_str(pTHX_ SV *sv, SV *targ, SV **out_sv);
bool jit_sv_case_fold(pTHX_ SV *src, bool is_uc, SV *targ, SV **out_sv);
bool jit_sv_substr(pTHX_ SV *src, IV off, IV len, bool has_len, SV *targ, SV **out_sv);
bool jit_av_pop_shift(pTHX_ AV *av, AV *iter_av, bool is_shift, bool want_val, SV **out_sv);
bool jit_hv_exists_fallback(pTHX_ HV *hv, SV *keysv, U32 hash, IV *out_exists);
bool jit_av_push_iv(pTHX_ AV *av, IV val, AV *iter_av);
bool jit_av_push_nv(pTHX_ AV *av, NV val, AV *iter_av);
bool jit_av_push_sv(pTHX_ AV *av, SV *val, AV *iter_av);
SV  *jit_new_anonhash(pTHX_ const JitAnonRuntime *site, const JitValue *vals);
SV  *jit_new_anonlist(pTHX_ const JitAnonRuntime *site, const JitValue *vals);
SV  *jit_ssub_new_anonhash(pTHX_ const JitValue *vals, const U8 *types, U8 nitems);
SV  *jit_ssub_new_anonlist(pTHX_ const JitValue *vals, const U8 *types, U8 nitems);
SV  *jit_new_rv_inc_mortal(pTHX_ SV *referent);
bool jit_ssub_slurp_hv(pTHX_ SV *hv_sv, const JitStatefulRet *ret, U8 first_idx);
bool jit_sv_bless(pTHX_ SV *rv, SV *class_sv, HV *hint_stash);
bool jit_sub_entry_check(pTHX_ const JitRegion *reg, JitValue *out_args,
                         IV *out_depth_rem, IV *out_argc);
JitRegion *jit_runtime_lookup_sub_region(pTHX_ CV *cv);
OP        *jit_cv_first_op(CV *cv);
JitSubSlot *jit_sub_slot_get_or_create(pTHX_ OP *first_op, CV *cv);
void       jit_sub_slot_release(JitSubSlot *slot);
void       jit_sub_slot_publish(pTHX_ OP *first_op, JitRegion *reg, U8 kind,
                                JitStatefulSubFn stateful_fn);
JitRegion *jit_sub_slot_claim_or_attach_stateful(pTHX_ JitSubSlot *slot,
                                                 JitRegion *new_reg,
                                                 JitStatefulSubFn stateful_fn);
OP        *jit_stateful_top_dispatch(pTHX_ JitRegion *reg);
JitRegion *jit_runtime_lookup_op_region(pTHX_ OP *entry_op);
I32        jit_stateful_sub_deopt(pTHX_ CV *cv, OP *deopt_op, COP *deopt_cop,
                                  PAD *saved_comppad, SV **saved_curpad,
                                  I32 saved_depth, U8 bdepth, U8 prologue_shifted,
                                  const PADOFFSET *locals, U16 num_locals,
                                  const JitValue *stk_vals, const U8 *stk_types, U8 n_stk,
                                  const U8 *mark_offs, U8 n_marks,
                                  JitStatefulRet *ret);
I32        jit_stateful_sub_deopt_args(pTHX_ const JitStatefulDeoptArgs *a);
I32        jit_call_slot_0arg(pTHX_ JitPerlCallRuntime *site, SV **out_sv);
I32        jit_call_slot_0arg_tail(pTHX_ JitPerlCallRuntime *site, JitStatefulRet *ret);
I32        jit_call_slot_narg(pTHX_ JitPerlCallRuntime *site,
                              const JitStatefulRet *call_args, SV **out_sv);
I32        jit_call_slot_narg_tail(pTHX_ JitPerlCallRuntime *site,
                                   JitStatefulRet *ret);
bool       jit_sv_store_ret_arg_safe(pTHX_ SV *dst, const JitStatefulRet *ret, U8 idx);
SV        *jit_stateful_arg_to_sv(pTHX_ const JitStatefulRet *ret, U8 idx);
SV        *jit_sv_newmortal_iv(pTHX_ IV val);
SV        *jit_sv_newmortal_nv(pTHX_ NV val);
bool       jit_sv_isa_check(pTHX_ SV *sv, SV *class_sv, IV *out_bool);
bool       jit_sv_isa_check_pic(pTHX_ SV *sv, SV *class_sv, JitIsaPic *pic, IV *out_bool);
bool       jit_sv_reftype_nonref_ok(pTHX_ const COP *cop);
bool       jit_classify_reftype_const(pTHX_ SV *sv, U32 *out_svtype);
SV        *jit_sv_blessed_str(pTHX_ SV *sv, SV *targ);
SV        *jit_sv_reftype_str(pTHX_ SV *rv, SV *targ);
I32        jit_slot_loop_wrapper_finish_cold(pTHX_ const JitLoopWrapperFinishArgs *a);
void       jit_sv_refcnt_dec_slow(pTHX_ SV *sv);
I32        jit_stateful_run_loop(pTHX_ JitStatefulLoopSite *site,
                                 PAD *saved_comppad, SV **saved_curpad,
                                 I32 saved_depth, JitStatefulRet *ret);
I32        jit_stateful_clear_locals(pTHX_ SV **pad, const PADOFFSET *locals, U16 num_locals);
bool       jit_sv_can_store_sv(pTHX_ SV *dst);
bool       jit_cv_has_active_sub_cx(pTHX_ const CV *cv);
SV        *jit_sv_mortalcopy_nomagic(pTHX_ SV *sv);
SV        *jit_new_empty_hv_mortal(pTHX);
SV        *jit_new_empty_av_mortal(pTHX);
bool       jit_sv_inc_dec_iv(pTHX_ SV *sv, IV delta, bool is_post, IV *out_val);
bool       jit_sv_add_iv_inplace(pTHX_ SV *sv, IV delta);
bool       jit_sv_cmp_iv(pTHX_ SV *a, SV *b, IV *out_cmp);
bool       jit_sv_unbox_iv_opt(pTHX_ SV *sv, IV *out_iv);
bool       jit_stash_allows_direct_deref(pTHX_ HV *stash, bool is_hv);
I32        jit_sv_is_defined(pTHX_ SV *sv);
I32        jit_sv_is_truthy(pTHX_ SV *sv);
SV        *jit_gv_sv_fetch(pTHX_ GV *gv);
void jit_region_retain(JitRegion *reg);
void jit_region_release(pTHX_ JitRegion *reg, bool release_svs);
I32  jit_perl_call(pTHX_ JitPerlCallRuntime *site,
                   const JitValue *args, SV **out_sv, SV **out_mut_iter);
void jit_rethrow_jmpenv(pTHX_ I32 jmp_ret);
void jit_pin_loop_elem(pTHX_ SV *sv);
OP  *jit_deopt_materialize_iter_sv(pTHX_ const DeoptSnapshot *snap,
                                   const JitValue *live_vals, SV *mut_iter_sv);
OP  *jit_sub_return_iv(pTHX_ IV val);
OP  *jit_sub_return_nv(pTHX_ NV val);
OP  *jit_sub_return_sv(pTHX_ SV *val);
OP  *jit_sub_return_bool(pTHX_ IV val);
bool jit_loop_can_return_sub(pTHX);
SV  *jit_sv_mortalcopy_safe(pTHX_ SV *sv);
OP  *jit_loop_return_sub_iv(pTHX_ IV val);
OP  *jit_loop_return_sub_nv(pTHX_ NV val);
OP  *jit_loop_return_sub_sv(pTHX_ SV *val);
OP  *jit_deopt_materialize(pTHX_ const DeoptSnapshot *snap, const JitValue *live_vals);
void jit_helper_croak(pTHX_ const char *msg);

/* Portable COP filename helper (avoids -Werror=address on non-threaded Perls) */
PERL_STATIC_INLINE const char *
jit_cop_file(const COP *cop)
{
    if (!cop) return "?";
#ifdef USE_ITHREADS
    return CopFILE(cop) ? CopFILE(cop) : "?";
#else
    if (!CopFILEGV(cop) || !GvNAME_HEK(CopFILEGV(cop))) return "?";
    return CopFILE(cop);
#endif
}

/* Compiler hooks implemented by jit_codegen_ir.c */
JitRegion *jit_compile_entry(pTHX_ JitEntry *entry);
void       jit_codegen_atexit(void);

#endif /* PERL_JIT_RUNTIME_H */
