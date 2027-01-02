#ifndef PERL_JIT_IR_H
#define PERL_JIT_IR_H

#include "EXTERN.h"
#include "perl.h"
#include "jit_runtime.h"

#define JIT_MAX_VARS       32
#define JIT_MAX_BLOCKS     64
#define JIT_MAX_INSNS      1024
#define JIT_MAX_SNAPS      128
#define JIT_MAX_PREDS      8
#define JIT_MAX_STACK_LIVE 16
#define JIT_MAX_DYN_KEYS   8
#define JIT_VAL_NONE       (-1)

typedef enum {
    JT_VOID = 0,
    JT_I64  = 1,
    JT_F64  = 2,
    JT_BOOL = 3,
    JT_SV   = 4,
    JT_AV   = 5,
    JT_HV   = 6
} JitType;

typedef enum {
    JIT_LOOP_PATTERN_A    = 1,
    JIT_LOOP_PATTERN_C    = 2,
    JIT_LOOP_PATTERN_B    = 3,
    JIT_LOOP_PATTERN_LIST = 4
} JitLoopKind;

typedef enum {
    JCMP_LT = 0,
    JCMP_LE = 1,
    JCMP_GT = 2,
    JCMP_GE = 3,
    JCMP_EQ = 4,
    JCMP_NE = 5
} JitCmpOp;

typedef enum {
    JIR_NOP = 0,
    JIR_CONST_I64,
    JIR_CONST_F64,
    JIR_CONST_BOOL,
    JIR_ENTRY_VAR,
    JIR_BOUND_LO,
    JIR_BOUND_HI,
    JIR_PHI,

    /* Checked IV arithmetic (snap_id >= 0) */
    JIR_ADD_I64_OVF,
    JIR_SUB_I64_OVF,
    JIR_MUL_I64_OVF,
    JIR_NEG_I64_OVF,

    /* Wrapping use integer arithmetic */
    JIR_ADD_I64_WRAP,
    JIR_SUB_I64_WRAP,
    JIR_MUL_I64_WRAP,
    JIR_NEG_I64_WRAP,

    /* Guarded integer div/mod (snap_id >= 0) */
    JIR_DIV_I64_GUARDED,
    JIR_MOD_I64_GUARDED,

    /* Numeric bitwise & shift ops (imm_u8: 1 = OPpUSEINT, 0 = guarded non-negative) */
    JIR_BIT_AND_I64,
    JIR_BIT_OR_I64,
    JIR_BIT_XOR_I64,
    JIR_SHL_I64,
    JIR_SHR_I64,
    JIR_BIT_NOT_I64,

    /* Floating-point NV arithmetic */
    JIR_ADD_F64,
    JIR_SUB_F64,
    JIR_MUL_F64,
    JIR_DIV_F64_GUARDED,
    JIR_NEG_F64,

    /* Conversions, comparisons & boolean logic */
    JIR_I64_TO_F64,
    JIR_CMP_I64,
    JIR_CMP_F64,
    JIR_NOT_BOOL,

    /* Top-of-loop safe signal check (snap_id >= 0) */
    JIR_CHECK_SIG,

    /* M2 Pattern B & container/object operations */
    JIR_ARY_AV,
    JIR_ARY_BASE,
    JIR_ARY_FILL,
    JIR_LOAD_ITER_ELEM,
    JIR_RV_TO_HV,
    JIR_RV_TO_AV,
    JIR_HV_FETCH_CONST,
    JIR_HV_FETCH_DYN,
    JIR_AV_FETCH,
    JIR_UNBOX_IV,
    JIR_UNBOX_NV,
    JIR_SV_TRUTHY,
    JIR_SV_DEFINED,

    /* M2.5 container & lvalue scalar stores */
    JIR_SV_STORE_IV,
    JIR_SV_STORE_NV,
    JIR_AV_STORE_IV,
    JIR_AV_STORE_NV,
    JIR_HV_STORE_CONST_IV,
    JIR_HV_STORE_CONST_NV,
    JIR_HV_STORE_DYN_IV,
    JIR_HV_STORE_DYN_NV,

    /* M3 pure-leaf call & method inlining */
    JIR_GUARD_OBJ_STASH,
    JIR_OBJ_FIELD,

    /* M3.5 string & SV fast paths */
    JIR_CONST_SV,
    JIR_SV_LENGTH,
    JIR_CMP_STR,
    JIR_SV_ORD,
    JIR_SV_INDEX,
    JIR_SV_STORE_SV,
    JIR_SV_APPEND_SV,
    JIR_SV_MULTICONCAT,

    /* M4 list-loop ops */
    JIR_LIST_BASE,
    JIR_LIST_COUNT,
    JIR_LOAD_LIST_ELEM,

    /* M5 array, hash-exists, and ref builtins */
    JIR_AV_LEN,
    JIR_AV_FILL,
    JIR_HV_EXISTS_CONST,
    JIR_HV_EXISTS_DYN,
    JIR_SV_IS_REF,
    JIR_AV_PUSH_IV,
    JIR_AV_PUSH_NV,
    JIR_AV_PUSH_SV,

    /* M6 SV container stores & hash delete */
    JIR_AV_STORE_SV,
    JIR_HV_STORE_CONST_SV,
    JIR_HV_STORE_DYN_SV,
    JIR_HV_DELETE_CONST,
    JIR_HV_DELETE_DYN,

    /* M6 string ref & defined-or */
    JIR_SV_REF_STR,
    JIR_SV_SELECT_DEFINED,
    JIR_SELECT_DEFINED_IV,
    JIR_SELECT_DEFINED_NV,

    /* M7 string & array builtins */
    JIR_SV_UC,
    JIR_SV_LC,
    JIR_SV_SUBSTR,
    JIR_AV_POP,
    JIR_AV_SHIFT,

    /* M8 undef, ASCII char-class regex, and cold-path exits */
    JIR_SV_SET_UNDEF,
    JIR_SV_MATCH_CCLASS,
    JIR_CURPM_PUSH,
    JIR_CURPM_POP,

    /* M10 ASCII tr/// and s/// fast paths */
    JIR_SV_TRANS,
    JIR_SV_SUBST,

    /* M11 direct loop-to-sub-JIT calls */
    JIR_CALL_SUB_JIT,

    /* M12 general Perl call-outs and post-call unboxed variable reloads */
    JIR_CALL_PERL,
    JIR_RELOAD_IV,
    JIR_RELOAD_NV,

    /* M13a Perl floored modulo, leaf select, anon containers, and bless */
    JIR_MOD_PERL_I64,
    JIR_SELECT_I64,
    JIR_SELECT_F64,
    JIR_SELECT_SV,
    JIR_ANONHASH,
    JIR_ANONLIST,
    JIR_BLESS,

    /* M18c + M22 Perl 5.44 isa, blessed, and reftype intrinsics */
    JIR_SV_ISA,
    JIR_SV_IS_BLESSED,
    JIR_SV_REFTYPE_EQ,
    JIR_SV_BLESSED,
    JIR_SV_REFTYPE,

    /* M21 tokenizer & regex-loop compilation: general match, pos, captures, join/sprintf */
    JIR_SV_MATCH_GENERAL,
    JIR_SV_MATCH_TOK,
    JIR_SV_POS_GET,
    JIR_SV_POS_SET,
    JIR_RX_CAPTURE,
    JIR_SV_JOIN,
    JIR_SV_SPRINTF,

    /* Terminators */
    JIR_JMP,
    JIR_BR,
    JIR_RET_EXIT,
    JIR_RET_SUB,
    JIR_DEOPT_COLD
} JitIrOp;

#define JIT_VAR_READ         0x01
#define JIT_VAR_WRITTEN      0x02
#define JIT_VAR_LOOP_ITER    0x04
#define JIT_VAR_LOOP_LOCAL   0x08
#define JIT_VAR_OBJECT_FIELD 0x10
#define JIT_VAR_INVARIANT_SV 0x20
#define JIT_VAR_EXTERNAL_SV  0x40

typedef struct {
    PADOFFSET padix;
    U8        flags;
    JitType   entry_type;
    JitType   loop_type;
    U32       obj_field_ix;
    SV       *ext_sv;
} JitVarInfo;

typedef struct {
    OP           *resume_op;
    COP          *resume_cop;
    U8             rebuild_loop_cx;
    U8             block_depth;
    U8             check_signals;
    U8             loop_iter_is_defgv;
    U8             loop_is_reversed;
    U8             push_mark_at_base;
    U8             mark_base_slot;
    JitDeoptReason deopt_reason;
    U16           num_pad_slots;
    U16           pad_var_idx[JIT_MAX_VARS];
    I32           pad_val_id[JIT_MAX_VARS];
    U16           num_alive_locals;
    PADOFFSET     alive_local_padix[JIT_MAX_VARS];
    U16           num_stack_slots;
    DeoptDestKind stack_kind[JIT_MAX_STACK_LIVE];
    PADOFFSET     stack_padix[JIT_MAX_STACK_LIVE];
    I32           stack_val_id[JIT_MAX_STACK_LIVE];
    I32           loop_cur_val_id;
    I32           loop_end_val_id;
    I32           loop_ary_val_id;
    I32           loop_elem_val_id;
} JitSnapSpec;

typedef struct {
    U16 pred_bb;
    I32 val_id;
} JitPhiArg;

typedef struct {
    U16      id;
    U16      bb_id;
    JitIrOp  op;
    JitType  type;
    JitCmpOp cmp_op;
    I32      op1;
    I32      op2;
    I32      op3;
    I64      imm_i64;
    double   imm_f64;
    void    *imm_ptr;
    U32      imm_u32;
    U8       imm_u8;
    I32      snap_id;
    U32      phi_start;
    U16      phi_count;
    I32      next_in_block;
} JitIns;

typedef struct {
    U16 id;
    U8  is_loop_header;
    U16 num_preds;
    U16 preds[JIT_MAX_PREDS];
    U8  num_succs;
    U16 succ[2];
    I32 first_ins;
    I32 last_ins;
} JitBlock;

#define JIT_MC_MAX_ARGS  6
#define JIT_MAX_MC_SITES 16

typedef struct {
    I32       arg_vals[JIT_MC_MAX_ARGS];
    U8        arg_types[JIT_MC_MAX_ARGS];
    U8        nargs;
    U8        is_padtmp;
    PADOFFSET targ_padix;
} JitMcSite;

#define JIT_MAX_RET_SITES 8

typedef struct {
    I32 var_vals[JIT_MAX_VARS];
} JitRetSite;

#define JIT_SUB_CALL_MAX_ARGS 4

typedef struct {
    JitRegion *callee_reg;
    I32        arg_vals[JIT_SUB_CALL_MAX_ARGS];
    U8         arg_types[JIT_SUB_CALL_MAX_ARGS];
    U8         actual_argc;
    U8         want_val;
    U8         need_ret_copy;
    SV        *box_svs[JIT_SUB_CALL_MAX_ARGS];
    SV        *ret_copy_sv;
} JitSubCallSite;

typedef struct {
    SV        *dispatch_sv;
    OP        *callee_first_op;
    CV        *callee_cv;
    COP       *call_cop;
    U8         is_method;
    U8         want_val;
    U8         argc;
    U16        iter_arg_mask;
    I32        arg_vals[JIT_PERL_CALL_MAX_ARGS];
    U8         arg_types[JIT_PERL_CALL_MAX_ARGS];
    PADOFFSET  arg_padix[JIT_PERL_CALL_MAX_ARGS];
    U16        spill_vars[JIT_MAX_VARS];
    I32        spill_vals[JIT_MAX_VARS];
    U16        num_spills;
} JitPerlCallSpec;

typedef struct {
    U8        is_hash;
    U8        nitems;
    PADOFFSET targ_padix;
    I32       item_vals[JIT_ANON_MAX_ITEMS];
    U8        item_types[JIT_ANON_MAX_ITEMS];
    SV       *const_keys[JIT_ANON_MAX_ITEMS / 2];
    HV       *bless_stash;
} JitAnonSite;

typedef struct {
    JitLoopKind  kind;
    LOOP        *loop_op;
    OP          *exit_op;
    PADOFFSET    iter_padix;
    PADOFFSET    ary_padix;
    U8           want_mode;
    bool         is_reversed;
    bool         iter_is_defgv;
    OP          *methstart_op;
    PADOFFSET    self_padix;
    U32          max_obj_fieldix;
    U16          num_dyn_keys;
    U16          dyn_key_var[JIT_MAX_DYN_KEYS];
    U16          num_vars;
    JitVarInfo   vars[JIT_MAX_VARS];
    U16          num_blocks;
    JitBlock     blocks[JIT_MAX_BLOCKS];
    U16          entry_bb;
    U16          header_bb;
    U16          exit_bb;
    I32          exit_vals[JIT_MAX_VARS];
    JitIns      *insns;
    U32          num_insns;
    U32          cap_insns;
    JitPhiArg   *phi_args;
    U32          num_phi_args;
    U32          cap_phi_args;
    JitSnapSpec *snaps;
    U16          num_snaps;
    U16          cap_snaps;
    U16          num_call_guards;
    JitCallGuard call_guards[JIT_MAX_CALL_GUARDS];
    U16           num_mc_sites;
    JitMcSite     mc_sites[JIT_MAX_MC_SITES];
    bool          has_regex_match;
    U16           num_cclass_specs;
    JitCclassSpec cclass_specs[JIT_MAX_CCLASS_SPECS];
    U16           num_tok_rx_specs;
    JitTokRxSpec  tok_rx_specs[JIT_MAX_TOK_RX_SPECS];
    U16           num_trans_specs;
    JitTransSpec  trans_specs[JIT_MAX_TRANS_SPECS];
    U16            num_subst_specs;
    JitSubstSpec   subst_specs[JIT_MAX_SUBST_SPECS];
    U16             num_sub_call_sites;
    JitSubCallSite  sub_call_sites[JIT_MAX_SUB_CALL_SITES];
    U16             num_perl_call_sites;
    JitPerlCallSpec perl_call_sites[JIT_MAX_PERL_CALL_SITES];
    U16             num_anon_sites;
    JitAnonSite     anon_sites[JIT_MAX_ANON_SITES];
    U16             num_ret_sites;
    JitRetSite    ret_sites[JIT_MAX_RET_SITES];
} JitFunc;

#define JIT_DYN_KEY_RUNTIME ((U32)0xFFFFFFFFu)

#define JIT_EFF_NONE             0x00u
#define JIT_EFF_MAY_CROAK        0x01u
#define JIT_EFF_MAY_MUTATE_SV    0x02u
#define JIT_EFF_MAY_MUTATE_CONT  0x04u
#define JIT_EFF_MAY_REENTER      0x08u
#define JIT_EFF_PRODUCE_ALIAS_SV 0x10u

U8   jit_ir_op_effects(JitIrOp op);

void jit_ir_init(JitFunc *fn);
void jit_ir_free(JitFunc *fn);

I32  jit_ir_new_block(JitFunc *fn, bool is_loop_header);
bool jit_ir_add_pred(JitFunc *fn, U16 bb_id, U16 pred_bb);

I32  jit_ir_emit(JitFunc *fn, U16 bb_id, JitIrOp op, JitType type, I32 op1, I32 op2);
I32  jit_ir_emit_const_i64(JitFunc *fn, U16 bb_id, I64 val);
I32  jit_ir_emit_const_f64(JitFunc *fn, U16 bb_id, double val);
I32  jit_ir_emit_const_bool(JitFunc *fn, U16 bb_id, bool val);
I32  jit_ir_emit_cmp(JitFunc *fn, U16 bb_id, JitIrOp op, JitCmpOp cmp, I32 op1, I32 op2);
I32  jit_ir_emit_phi(JitFunc *fn, U16 bb_id, JitType type, U16 num_preds);
bool jit_ir_phi_set_arg(JitFunc *fn, I32 phi_id, U16 arg_idx, U16 pred_bb, I32 val_id);

bool jit_ir_emit_jmp(JitFunc *fn, U16 bb_id, U16 target_bb);
bool jit_ir_emit_br(JitFunc *fn, U16 bb_id, I32 cond_id, U16 true_bb, U16 false_bb);
bool jit_ir_emit_ret_exit(JitFunc *fn, U16 bb_id);
bool jit_ir_emit_ret_sub(JitFunc *fn, U16 bb_id, JitType type, I32 val_id, U16 site_idx);
bool jit_ir_emit_deopt_cold(JitFunc *fn, U16 bb_id, I32 snap_id);

I32  jit_ir_add_snap(JitFunc *fn, const JitSnapSpec *spec);

void jit_ir_gvn(JitFunc *fn);
bool jit_ir_verify(const JitFunc *fn);
void jit_ir_dump(const JitFunc *fn, char *buf, size_t buf_len);

#endif /* PERL_JIT_IR_H */
