#define PERL_NO_GET_CONTEXT
#include "EXTERN.h"
#include "perl.h"
#include "XSUB.h"

#include <string.h>

#include "jit_perl_offsets.h"
#include "jit_runtime.h"

static void
jit_cclass_set_bit(U64 *lo, U64 *hi, U8 c)
{
    if (c < 64) {
        *lo |= ((U64)1 << c);
    }
    else if (c < 128) {
        *hi |= ((U64)1 << (c - 64));
    }
}

static void
jit_cclass_set_range(U64 *lo, U64 *hi, U8 a, U8 b)
{
    U32 c;
    for (c = a; c <= b && c < 128; c++) {
        jit_cclass_set_bit(lo, hi, (U8)c);
    }
}

static int
jit_hex_val(U8 c)
{
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'f') return (int)(c - 'a' + 10);
    if (c >= 'A' && c <= 'F') return (int)(c - 'A' + 10);
    return -1;
}

static bool
jit_cclass_parse_atom(const char **pp, const char *end, U8 *out_ch)
{
    const char *p = *pp;
    U8 c;
    if (p >= end) {
        return FALSE;
    }
    c = (U8)*p++;
    if (c == '\\') {
        U8 esc;
        if (p >= end) {
            return FALSE;
        }
        esc = (U8)*p++;
        switch (esc) {
        case 't': *out_ch = '\t'; *pp = p; return TRUE;
        case 'n': *out_ch = '\n'; *pp = p; return TRUE;
        case 'r': *out_ch = '\r'; *pp = p; return TRUE;
        case 'f': *out_ch = '\f'; *pp = p; return TRUE;
        case 'a': *out_ch = '\a'; *pp = p; return TRUE;
        case 'e': *out_ch = 0x1B; *pp = p; return TRUE;
        case '0':
            if (p < end && *p >= '0' && *p <= '7') {
                return FALSE;
            }
            *out_ch = 0;
            *pp = p;
            return TRUE;
        case 'x': {
            int h1, h2, val;
            if (p + 2 > end) {
                return FALSE;
            }
            h1 = jit_hex_val((U8)p[0]);
            h2 = jit_hex_val((U8)p[1]);
            if (h1 < 0 || h2 < 0) {
                return FALSE;
            }
            val = (h1 << 4) | h2;
            if (val > 0x7F) {
                return FALSE;
            }
            *out_ch = (U8)val;
            *pp = p + 2;
            return TRUE;
        }
        case '\\': case '-': case ']': case '[': case '^': case '/':
        case '.': case '+': case '*': case '?': case '(': case ')':
        case '{': case '}': case '|': case '$': case '"': case '\'':
            *out_ch = esc;
            *pp = p;
            return TRUE;
        default:
            /* Inside [...], backslash + any non-alphanumeric ASCII byte is literal */
            if (esc < 0x80
                && !(esc >= '0' && esc <= '9')
                && !(esc >= 'A' && esc <= 'Z')
                && !(esc >= 'a' && esc <= 'z')) {
                *out_ch = esc;
                *pp = p;
                return TRUE;
            }
            return FALSE;
        }
    }
    if (c >= 0x80 || c == '[' || c == ']') {
        return FALSE;
    }
    *out_ch = c;
    *pp = p;
    return TRUE;
}

static bool
jit_parse_cclass_expr(const char *p, const char *end,
                      U64 *out_lo, U64 *out_hi, U8 *out_flags)
{
    U64 lo = 0, hi = 0;
    U8 flags = 0;
    bool negated = FALSE;

    if (!p || p >= end) {
        return FALSE;
    }

    /* Single-shorthand character class: \d, \s, \w, \D, \S, \W */
    if (end - p == 2 && p[0] == '\\') {
        switch (p[1]) {
        case 'd':
            jit_cclass_set_range(&lo, &hi, '0', '9');
            break;
        case 's':
            jit_cclass_set_bit(&lo, &hi, ' ');
            jit_cclass_set_bit(&lo, &hi, '\t');
            jit_cclass_set_bit(&lo, &hi, '\n');
            jit_cclass_set_bit(&lo, &hi, '\r');
            jit_cclass_set_bit(&lo, &hi, '\f');
            jit_cclass_set_bit(&lo, &hi, '\v');
            flags |= JIT_CCLASS_DEOPT_HIGH;
            break;
        case 'w':
            jit_cclass_set_range(&lo, &hi, '0', '9');
            jit_cclass_set_range(&lo, &hi, 'A', 'Z');
            jit_cclass_set_range(&lo, &hi, 'a', 'z');
            jit_cclass_set_bit(&lo, &hi, '_');
            flags |= JIT_CCLASS_DEOPT_HIGH;
            break;
        case 'D':
            jit_cclass_set_range(&lo, &hi, '0', '9');
            lo = ~lo;
            hi = ~hi;
            flags |= JIT_CCLASS_NON_ASCII;
            break;
        case 'S':
            jit_cclass_set_bit(&lo, &hi, ' ');
            jit_cclass_set_bit(&lo, &hi, '\t');
            jit_cclass_set_bit(&lo, &hi, '\n');
            jit_cclass_set_bit(&lo, &hi, '\r');
            jit_cclass_set_bit(&lo, &hi, '\f');
            jit_cclass_set_bit(&lo, &hi, '\v');
            lo = ~lo;
            hi = ~hi;
            flags |= JIT_CCLASS_DEOPT_HIGH;
            break;
        case 'W':
            jit_cclass_set_range(&lo, &hi, '0', '9');
            jit_cclass_set_range(&lo, &hi, 'A', 'Z');
            jit_cclass_set_range(&lo, &hi, 'a', 'z');
            jit_cclass_set_bit(&lo, &hi, '_');
            lo = ~lo;
            hi = ~hi;
            flags |= JIT_CCLASS_DEOPT_HIGH;
            break;
        default:
            return FALSE;
        }
        *out_lo = lo;
        *out_hi = hi;
        *out_flags = flags;
        return TRUE;
    }

    /* Bracketed character class: [...] */
    if (end - p < 3 || p[0] != '[' || end[-1] != ']') {
        return FALSE;
    }
    p++;
    end--;
    if (p < end && *p == '^') {
        negated = TRUE;
        p++;
        if (p >= end) {
            return FALSE;
        }
    }

    while (p < end) {
        /* POSIX class [:...:] */
        if (end - p >= 4 && p[0] == '[' && p[1] == ':') {
            const char *q = p + 2;
            STRLEN plen;
            while (q + 1 < end && !(q[0] == ':' && q[1] == ']')) {
                q++;
            }
            if (q + 1 >= end || q[0] != ':' || q[1] != ']') {
                return FALSE;
            }
            plen = (STRLEN)(q - (p + 2));
            if (plen == 6 && memcmp(p + 2, "^ascii", 6) == 0) {
                if (negated) {
                    return FALSE;
                }
                flags |= JIT_CCLASS_NON_ASCII;
            }
            else if (plen == 5 && memcmp(p + 2, "ascii", 5) == 0) {
                lo = ~(U64)0;
                hi = ~(U64)0;
            }
            else if (plen == 5 && memcmp(p + 2, "digit", 5) == 0) {
                jit_cclass_set_range(&lo, &hi, '0', '9');
            }
            else if (plen == 6 && memcmp(p + 2, "xdigit", 6) == 0) {
                jit_cclass_set_range(&lo, &hi, '0', '9');
                jit_cclass_set_range(&lo, &hi, 'A', 'F');
                jit_cclass_set_range(&lo, &hi, 'a', 'f');
            }
            else if (plen == 5 && memcmp(p + 2, "cntrl", 5) == 0) {
                jit_cclass_set_range(&lo, &hi, 0x00, 0x1F);
                jit_cclass_set_bit(&lo, &hi, 0x7F);
                flags |= JIT_CCLASS_DEOPT_HIGH;
            }
            else if (plen == 5 && memcmp(p + 2, "space", 5) == 0) {
                jit_cclass_set_bit(&lo, &hi, ' ');
                jit_cclass_set_bit(&lo, &hi, '\t');
                jit_cclass_set_bit(&lo, &hi, '\n');
                jit_cclass_set_bit(&lo, &hi, '\r');
                jit_cclass_set_bit(&lo, &hi, '\f');
                jit_cclass_set_bit(&lo, &hi, '\v');
                flags |= JIT_CCLASS_DEOPT_HIGH;
            }
            else {
                return FALSE;
            }
            p = q + 2;
            continue;
        }
        /* Escaped class shorthand inside [...] */
        if (end - p >= 2 && p[0] == '\\'
            && (p[1] == 'd' || p[1] == 's' || p[1] == 'w')) {
            if (p[1] == 'd') {
                jit_cclass_set_range(&lo, &hi, '0', '9');
            }
            else if (p[1] == 's') {
                jit_cclass_set_bit(&lo, &hi, ' ');
                jit_cclass_set_bit(&lo, &hi, '\t');
                jit_cclass_set_bit(&lo, &hi, '\n');
                jit_cclass_set_bit(&lo, &hi, '\r');
                jit_cclass_set_bit(&lo, &hi, '\f');
                jit_cclass_set_bit(&lo, &hi, '\v');
                flags |= JIT_CCLASS_DEOPT_HIGH;
            }
            else {
                jit_cclass_set_range(&lo, &hi, '0', '9');
                jit_cclass_set_range(&lo, &hi, 'A', 'Z');
                jit_cclass_set_range(&lo, &hi, 'a', 'z');
                jit_cclass_set_bit(&lo, &hi, '_');
                flags |= JIT_CCLASS_DEOPT_HIGH;
            }
            p += 2;
            continue;
        }
        /* Single character or range a-b */
        {
            U8 c1 = 0;
            if (!jit_cclass_parse_atom(&p, end, &c1)) {
                return FALSE;
            }
            if (p + 1 < end && *p == '-') {
                U8 c2 = 0;
                p++;
                if (!jit_cclass_parse_atom(&p, end, &c2) || c2 < c1) {
                    return FALSE;
                }
                jit_cclass_set_range(&lo, &hi, c1, c2);
            }
            else {
                jit_cclass_set_bit(&lo, &hi, c1);
            }
        }
    }

    if (negated) {
        lo = ~lo;
        hi = ~hi;
        flags |= JIT_CCLASS_DEOPT_HIGH;
    }

    *out_lo = lo;
    *out_hi = hi;
    *out_flags = flags;
    return TRUE;
}

bool
jit_analyze_cclass_rx(pTHX_ REGEXP *rx, U64 *out_lo, U64 *out_hi, U8 *out_flags)
{
    const char *p, *end;
    STRLEN len;
    U32 ext;
    U64 lo = 0, hi = 0;
    U8 flags = 0;
    bool anchored_start = FALSE;
    bool anchored_end = FALSE;

    if (!rx || !out_lo || !out_hi || !out_flags) {
        return FALSE;
    }
    if (RX_NPARENS(rx) != 0 || SvUTF8((SV *)rx)) {
        return FALSE;
    }
    ext = RX_EXTFLAGS(rx);
    if ((ext & (RXf_PMf_FOLD | RXf_PMf_EXTENDED | RXf_PMf_EXTENDED_MORE
                | RXf_PMf_KEEPCOPY | RXf_EVAL_SEEN | RXf_TAINTED))
        || get_regex_charset(ext) == REGEX_LOCALE_CHARSET) {
        return FALSE;
    }
    p = RX_PRECOMP_const(rx);
    len = RX_PRELEN(rx);
    if (!p || len == 0) {
        return FALSE;
    }
    end = p + len;

    /* Unwrap qr// (?^flags:...) wrapper if present */
    if (len >= 5 && p[0] == '(' && p[1] == '?' && p[2] == '^' && end[-1] == ')') {
        const char *q = p + 3;
        while (q < end - 1 && *q != ':') {
            if (*q != 'u' && *q != 'a' && *q != 'd') {
                return FALSE;
            }
            q++;
        }
        if (q >= end - 1 || *q != ':') {
            return FALSE;
        }
        p = q + 1;
        end = end - 1;
        if (p >= end) {
            return FALSE;
        }
    }

    /* Optional exact start/end anchors (\A...\z) */
    if (end - p >= 2 && p[0] == '\\' && p[1] == 'A') {
        anchored_start = TRUE;
        p += 2;
    }
    if (end - p >= 2 && end[-2] == '\\' && end[-1] == 'z') {
        anchored_end = TRUE;
        end -= 2;
    }
    if (anchored_start != anchored_end || p >= end) {
        return FALSE;
    }
    if (!jit_parse_cclass_expr(p, end, &lo, &hi, &flags)) {
        return FALSE;
    }
    if (anchored_start) {
        flags |= JIT_CCLASS_ANCHORED_1;
    }
    *out_lo = lo;
    *out_hi = hi;
    *out_flags = flags;
    return TRUE;
}

bool
jit_sv_match_cclass_record(pTHX_ JitCclassSpec *spec, SV *sv, IV match_pos)
{
    PMOP *pm;
    REGEXP *rx;
    SV *copy;
    if (!spec || !spec->pm_op || !sv || !SvPOK(sv) || SvUTF8(sv)) {
        return FALSE;
    }
    pm = spec->pm_op;
    if (spec->flags & JIT_CCLASS_IS_DYN_QR) {
        REGEXP *cur_re;
        if (!spec->expected_rx) {
            return FALSE;
        }
        /* Keep a private REGEXP copy for pm so we never mutate shared $re (P1-1). */
        if (!spec->priv_rx || SvREFCNT(spec->priv_rx) > 2) {
            REGEXP *fresh = Perl_reg_temp_copy(aTHX_ NULL, spec->expected_rx);
            if (!fresh) {
                return FALSE;
            }
            if (spec->priv_rx) {
                ReREFCNT_dec(spec->priv_rx);
            }
            spec->priv_rx = fresh;
        }
        cur_re = PM_GETRE(pm);
        if (cur_re != spec->priv_rx) {
            PM_SETRE(pm, ReREFCNT_inc(spec->priv_rx));
            if (cur_re) {
                ReREFCNT_dec(cur_re);
            }
        }
        rx = spec->priv_rx;
    }
    else {
        rx = PM_GETRE(pm);
        if (!rx) {
            return FALSE;
        }
        if (SvREFCNT(rx) > 1) {
            REGEXP *fresh = Perl_reg_temp_copy(aTHX_ NULL, rx);
            if (!fresh) {
                return FALSE;
            }
            PM_SETRE(pm, fresh);
            ReREFCNT_dec(rx);
            rx = fresh;
        }
    }
    if (RX_MATCH_COPIED(rx)) {
        Safefree(RX_SUBBEG(rx));
        RX_MATCH_COPIED_off(rx);
    }
    copy = RX_SAVED_COPY(rx);
    if (copy && SvREFCNT(copy) == 1 && !SvREADONLY(copy) && !SvMAGICAL(copy)) {
        sv_setpvn(copy, SvPVX_const(sv), SvCUR(sv));
        SvUTF8_off(copy);
    }
    else {
        if (copy) {
            SvREFCNT_dec(copy);
        }
        copy = newSVpvn(SvPVX_const(sv), SvCUR(sv));
        RX_SAVED_COPY(rx) = copy;
    }
    RX_EXTFLAGS(rx)      &= ~RXf_MATCH_UTF8;
    RX_SUBBEG(rx)         = SvPVX(copy);
    RX_SUBLEN(rx)         = (SSize_t)SvCUR(copy);
    RX_SUBOFFSET(rx)      = 0;
    RX_SUBCOFFSET(rx)     = 0;
    if (RX_OFFSp(rx)) {
        RX_OFFS_START(rx, 0) = (SSize_t)match_pos;
        RX_OFFS_END(rx, 0)   = (SSize_t)(match_pos + 1);
    }
    RX_LASTPAREN(rx)      = 0;
    RX_LASTCLOSEPAREN(rx) = 0;
    PL_curpm              = pm;
    return TRUE;
}

bool
jit_sv_match_cclass_scan(pTHX_ SV *sv, JitCclassSpec *spec, IV *out_match)
{
    const U8 *pv;
    STRLEN len, i;
    bool non_ascii, deopt_high;
    if (!sv || !spec || !out_match
        || (SvFLAGS(sv) & JIT_SV_READ_PV_MASK) != JIT_SV_READ_PV_EXPECT) {
        return FALSE;
    }
    pv         = (const U8 *)SvPVX_const(sv);
    len        = SvCUR(sv);
    non_ascii  = (spec->flags & JIT_CCLASS_NON_ASCII) ? TRUE : FALSE;
    deopt_high = (spec->flags & JIT_CCLASS_DEOPT_HIGH) ? TRUE : FALSE;
    if ((spec->flags & JIT_CCLASS_ANCHORED_1) && len != 1) {
        *out_match = 0;
        return TRUE;
    }
    for (i = 0; i < len; i++) {
        U8 c = pv[i];
        bool hit;
        if (c >= 128) {
            if (deopt_high) {
                return FALSE;
            }
            hit = non_ascii;
        }
        else if (c < 64) {
            hit = ((spec->lo_mask >> c) & (U64)1) != 0;
        }
        else {
            hit = ((spec->hi_mask >> (c - 64)) & (U64)1) != 0;
        }
        if (hit) {
            if (!jit_sv_match_cclass_record(aTHX_ spec, sv, (IV)i)) {
                return FALSE;
            }
            *out_match = 1;
            return TRUE;
        }
    }
    *out_match = 0;
    return TRUE;
}

bool
jit_analyze_trans_op(pTHX_ const OP *op, JitTransSpec *spec)
{
    U8 priv;
    const OPtrans_map *tbl;
    U32 c;
    PERL_UNUSED_CONTEXT;

    if (!op || !spec || (op->op_type != OP_TRANS && op->op_type != OP_TRANSR)) {
        return FALSE;
    }
    priv = op->op_private;
    if ((priv & OPpTRANS_USE_SVOP)
        || (priv & OPpTRANS_MASK) == OPpTRANS_CAN_FORCE_UTF8
        || (priv & OPpTRANS_MASK) == OPpTRANS_GROWS) {
        return FALSE;
    }
    tbl = (const OPtrans_map *)cPVOPx(op)->op_pv;
    if (!tbl) {
        return FALSE;
    }

    memset(spec, 0, sizeof(*spec));
    for (c = 0; c < 256; c++) {
        short ch = (c < tbl->size) ? tbl->map[c] : tbl->map[tbl->size];
        if (ch < -3 || ch > 255) {
            return FALSE;
        }
        spec->map[c]      = ch;
        spec->fast_lut[c] = (ch >= 0) ? (U8)ch : (U8)c;
    }

    if (op->op_type == OP_TRANSR) {
        spec->flags |= JIT_TRANS_IS_R;
    }
    if (priv & OPpTRANS_IDENTICAL) {
        spec->flags |= JIT_TRANS_IDENTICAL;
    }
    if (priv & OPpTRANS_DELETE) {
        spec->flags |= JIT_TRANS_DELETE;
    }
    if (priv & OPpTRANS_SQUASH) {
        spec->flags |= JIT_TRANS_SQUASH;
    }
    if (!(priv & (OPpTRANS_DELETE | OPpTRANS_SQUASH))) {
        spec->flags |= JIT_TRANS_SIMPLE_LUT;
    }
    if (op->op_type == OP_TRANS && (op->op_flags & OPf_WANT) != OPf_WANT_VOID) {
        spec->flags |= JIT_TRANS_WANT_COUNT;
    }
    return TRUE;
}

bool
jit_sv_trans_ascii(pTHX_ SV *sv, JitTransSpec *spec, IV *out_count)
{
    U8 flags;
    const U8 *src;
    STRLEN len;

    if (!sv || !spec
        || (SvFLAGS(sv) & JIT_SV_READ_PV_MASK) != JIT_SV_READ_PV_EXPECT) {
        return FALSE;
    }
    flags = spec->flags;
    len   = SvCUR(sv);

    /* Case 1: Non-destructive copy into spec->out_sv (OP_TRANSR or sub-JIT lexical OP_TRANS) */
    if (flags & JIT_TRANS_IS_R) {
        SV *dst = spec->out_sv;
        U8 *dp;
        STRLEN i;
        if (!dst) {
            return FALSE;
        }
        src = (const U8 *)SvPVX_const(sv);
        SvPOK_only(dst);
        SvUTF8_off(dst);
        dp = (U8 *)SvGROW(dst, len + 1);
        if (flags & JIT_TRANS_SIMPLE_LUT) {
            if (!out_count) {
                const U8 *lut = spec->fast_lut;
                for (i = 0; i < len; i++) {
                    dp[i] = lut[src[i]];
                }
            }
            else {
                const short *map = spec->map;
                STRLEN matches = 0;
                for (i = 0; i < len; i++) {
                    U8 c = src[i];
                    short ch = map[c];
                    if (ch >= 0) {
                        dp[i] = (U8)ch;
                        matches++;
                    }
                    else {
                        dp[i] = c;
                        if (ch == -3) {
                            matches++;
                        }
                    }
                }
                *out_count = (IV)matches;
            }
            dp[len] = '\0';
            SvCUR_set(dst, len);
        }
        else {
            const short *map = spec->map;
            bool squash = (flags & JIT_TRANS_SQUASH) ? TRUE : FALSE;
            STRLEN w = 0, matches = 0;
            int last_ch = -1;
            for (i = 0; i < len; i++) {
                U8 c = src[i];
                short ch = map[c];
                if (ch == -1) {
                    dp[w++] = c;
                    last_ch = -1;
                }
                else if (ch == -2) {
                    matches++;
                }
                else {
                    U8 outc = (ch == -3) ? c : (U8)ch;
                    matches++;
                    if (!squash || (int)outc != last_ch) {
                        dp[w++] = outc;
                        last_ch = (int)outc;
                    }
                }
            }
            dp[w] = '\0';
            SvCUR_set(dst, w);
            if (out_count) {
                *out_count = (IV)matches;
            }
        }
        return TRUE;
    }

    /* Case 2: Count-only OP_TRANS (OPpTRANS_IDENTICAL with no /d or /s) */
    if ((flags & JIT_TRANS_IDENTICAL) && (flags & JIT_TRANS_SIMPLE_LUT)) {
        if (out_count) {
            const short *map = spec->map;
            STRLEN i, matches = 0;
            src = (const U8 *)SvPVX_const(sv);
            for (i = 0; i < len; i++) {
                if (map[src[i]] != -1) {
                    matches++;
                }
            }
            *out_count = (IV)matches;
        }
        return TRUE;
    }

    /* Case 3: In-place mutating OP_TRANS */
    if (sv == &PL_sv_undef || SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT)
        || SvMAGICAL(sv) || SvTYPE(sv) > SVt_PVMG) {
        return FALSE;
    }
    if (SvIsCOW(sv)) {
        sv_force_normal_flags(sv, 0);
    }
    if (SvOOK(sv)) {
        sv_backoff(sv);
    }
    SvPOK_only(sv);
    SvUTF8_off(sv);

    {
        U8 *p = (U8 *)SvPVX(sv);
        STRLEN i;
        if (flags & JIT_TRANS_SIMPLE_LUT) {
            if (!out_count) {
                const U8 *lut = spec->fast_lut;
                for (i = 0; i < len; i++) {
                    p[i] = lut[p[i]];
                }
            }
            else {
                const short *map = spec->map;
                STRLEN matches = 0;
                for (i = 0; i < len; i++) {
                    short ch = map[p[i]];
                    if (ch >= 0) {
                        p[i] = (U8)ch;
                        matches++;
                    }
                    else if (ch == -3) {
                        matches++;
                    }
                }
                *out_count = (IV)matches;
            }
        }
        else {
            const short *map = spec->map;
            bool squash = (flags & JIT_TRANS_SQUASH) ? TRUE : FALSE;
            STRLEN w = 0, matches = 0;
            int last_ch = -1;
            for (i = 0; i < len; i++) {
                U8 c = p[i];
                short ch = map[c];
                if (ch == -1) {
                    p[w++] = c;
                    last_ch = -1;
                }
                else if (ch == -2) {
                    matches++;
                }
                else {
                    U8 outc = (ch == -3) ? c : (U8)ch;
                    matches++;
                    if (!squash || (int)outc != last_ch) {
                        p[w++] = outc;
                        last_ch = (int)outc;
                    }
                }
            }
            p[w] = '\0';
            SvCUR_set(sv, w);
            if (out_count) {
                *out_count = (IV)matches;
            }
        }
    }
    return TRUE;
}

static bool
jit_subst_parse_literal(const char *p, const char *end, U8 *out_buf, U8 *out_len)
{
    U8 len = 0;
    while (p < end) {
        U8 c = (U8)*p++;
        if (c >= 0x80) {
            return FALSE;
        }
        if (c == '\\') {
            U8 esc;
            if (p >= end) return FALSE;
            esc = (U8)*p++;
            switch (esc) {
            case 't': c = '\t'; break;
            case 'n': c = '\n'; break;
            case 'r': c = '\r'; break;
            case 'f': c = '\f'; break;
            case 'a': c = '\a'; break;
            case 'e': c = 0x1B; break;
            default:
                if (esc < 0x80
                    && !(esc >= '0' && esc <= '9')
                    && !(esc >= 'A' && esc <= 'Z')
                    && !(esc >= 'a' && esc <= 'z')
                    && esc != '_') {
                    c = esc;
                }
                else {
                    return FALSE;
                }
                break;
            }
        }
        else if (c == '^' || c == '$' || c == '.' || c == '*' || c == '+'
                 || c == '?' || c == '(' || c == ')' || c == '[' || c == ']'
                 || c == '{' || c == '}' || c == '|') {
            return FALSE;
        }
        if (len >= 64) {
            return FALSE;
        }
        out_buf[len++] = c;
    }
    if (len == 0) {
        return FALSE;
    }
    *out_len = len;
    return TRUE;
}

bool
jit_analyze_subst_op(pTHX_ const OP *op, JitSubstSpec *spec)
{
    const PMOP *pm;
    REGEXP *rx;
    const char *p, *end;
    STRLEN len;
    U32 ext;
    U8 want;
    U8 flags = 0;

    if (!op || !spec || op->op_type != OP_SUBST || (op->op_flags & OPf_MOD)) {
        return FALSE;
    }
    pm = cPMOPx(op);
    if (!(pm->op_pmflags & PMf_CONST)
        || (pm->op_pmflags & (PMf_EVAL | PMf_ONCE | PMf_KEEP | PMf_CONTINUE
                              | RXf_PMf_KEEPCOPY))
        || pm->op_pmreplrootu.op_pmreplroot != NULL) {
        return FALSE;
    }
    if (op->op_flags & OPf_KIDS) {
        OP *kid;
        for (kid = cPMOPx(op)->op_first; kid; kid = OpSIBLING(kid)) {
            if (kid->op_type == OP_REGCOMP) {
                return FALSE;
            }
        }
    }
    want = (op->op_flags & OPf_WANT);
    if (want != OPf_WANT_VOID && want != OPf_WANT_SCALAR) {
        return FALSE;
    }
    rx = PM_GETRE(pm);
    if (!rx || RX_NPARENS(rx) != 0 || SvUTF8((SV *)rx)) {
        return FALSE;
    }
    ext = RX_EXTFLAGS(rx);
    if ((ext & (RXf_PMf_FOLD | RXf_PMf_EXTENDED | RXf_PMf_EXTENDED_MORE
                | RXf_PMf_KEEPCOPY | RXf_PMf_MULTILINE
                | RXf_EVAL_SEEN | RXf_TAINTED))
        || get_regex_charset(ext) == REGEX_LOCALE_CHARSET) {
        return FALSE;
    }
    p   = RX_PRECOMP_const(rx);
    len = RX_PRELEN(rx);
    if (!p || len == 0) {
        return FALSE;
    }
    end = p + len;

    /* Unwrap (?^flags:...) if present */
    if (len >= 5 && p[0] == '(' && p[1] == '?' && p[2] == '^' && end[-1] == ')') {
        const char *q = p + 3;
        while (q < end - 1 && *q != ':') {
            if (*q != 'u' && *q != 'a' && *q != 'd') {
                return FALSE;
            }
            q++;
        }
        if (q >= end - 1 || *q != ':') {
            return FALSE;
        }
        p   = q + 1;
        end = end - 1;
        if (p >= end) {
            return FALSE;
        }
    }

    memset(spec, 0, sizeof(*spec));
    if (pm->op_pmflags & PMf_GLOBAL) {
        flags |= JIT_SUBST_GLOBAL;
    }
    if (pm->op_pmflags & PMf_NONDESTRUCT) {
        flags |= JIT_SUBST_NONDESTRUCT;
    }

    /* 1. Try plain ASCII literal (optionally anchored? unanchored first) */
    if (jit_subst_parse_literal(p, end, spec->lit, &spec->lit_len)) {
        flags |= JIT_SUBST_LITERAL;
    }
    else {
        /* 2. Try optional anchor + ASCII char-class + optional '+' */
        U64 lo = 0, hi = 0;
        U8 cflags = 0;
        if (end - p >= 2 && p[0] == '\\' && p[1] == 'A') {
            flags |= JIT_SUBST_ANCHOR_START;
            p += 2;
        }
        else if (p < end && p[0] == '^') {
            flags |= JIT_SUBST_ANCHOR_START;
            p += 1;
        }
        if (end - p >= 2 && end[-2] == '\\' && end[-1] == 'z') {
            flags |= JIT_SUBST_ANCHOR_END_Z;
            end -= 2;
        }
        else if (p < end && end[-1] == '$'
                 && !(end - p >= 2 && end[-2] == '\\')) {
            flags |= JIT_SUBST_ANCHOR_END_DOLL;
            end -= 1;
        }
        if ((flags & JIT_SUBST_ANCHOR_START)
            && (flags & (JIT_SUBST_ANCHOR_END_Z | JIT_SUBST_ANCHOR_END_DOLL))) {
            return FALSE;
        }
        if (p < end && end[-1] == '+'
            && !(end - p >= 2 && end[-2] == '\\')) {
            flags |= JIT_SUBST_PLUS;
            end -= 1;
        }
        if (p >= end || !jit_parse_cclass_expr(p, end, &lo, &hi, &cflags)) {
            return FALSE;
        }
        flags             |= JIT_SUBST_CCLASS;
        spec->lo_mask      = lo;
        spec->hi_mask      = hi;
        spec->cclass_flags = cflags;
    }

    spec->flags = flags;
    spec->pm_op = (PMOP *)pm;
    if (flags & JIT_SUBST_NONDESTRUCT) {
        if (want != OPf_WANT_SCALAR) {
            return FALSE;
        }
        spec->ret_mode = JIT_SUBST_RET_SV_R;
    }
    else if (want == OPf_WANT_VOID) {
        spec->ret_mode = JIT_SUBST_RET_VOID;
    }
    else if (op->op_private & OPpTRUEBOOL) {
        spec->ret_mode = JIT_SUBST_RET_BOOL;
    }
    else {
        spec->ret_mode = JIT_SUBST_RET_SV_COUNT;
    }
    return TRUE;
}

static bool
jit_sv_subst_record(pTHX_ PMOP *pm, const char *orig_pv, STRLEN orig_len,
                    SSize_t mstart, SSize_t mend)
{
    REGEXP *rx;
    SV *copy;
    if (!pm) {
        return TRUE;
    }
    rx = PM_GETRE(pm);
    if (!rx) {
        return FALSE;
    }
    if (SvREFCNT(rx) > 1) {
        REGEXP *fresh = Perl_reg_temp_copy(aTHX_ NULL, rx);
        if (!fresh) {
            return FALSE;
        }
        PM_SETRE(pm, fresh);
        ReREFCNT_dec(rx);
        rx = fresh;
    }
    if (RX_MATCH_COPIED(rx)) {
        Safefree(RX_SUBBEG(rx));
        RX_MATCH_COPIED_off(rx);
    }
    copy = RX_SAVED_COPY(rx);
    if (copy && SvREFCNT(copy) == 1 && !SvREADONLY(copy) && !SvMAGICAL(copy)) {
        sv_setpvn(copy, orig_pv, orig_len);
        SvUTF8_off(copy);
    }
    else {
        if (copy) {
            SvREFCNT_dec(copy);
        }
        copy = newSVpvn(orig_pv, orig_len);
        RX_SAVED_COPY(rx) = copy;
    }
    RX_EXTFLAGS(rx)      &= ~RXf_MATCH_UTF8;
    RX_SUBBEG(rx)         = SvPVX(copy);
    RX_SUBLEN(rx)         = (SSize_t)SvCUR(copy);
    RX_SUBOFFSET(rx)      = 0;
    RX_SUBCOFFSET(rx)     = 0;
    if (RX_OFFSp(rx)) {
        RX_OFFS_START(rx, 0) = mstart;
        RX_OFFS_END(rx, 0)   = mend;
    }
    RX_LASTPAREN(rx)      = 0;
    RX_LASTCLOSEPAREN(rx) = 0;
    PL_curpm              = pm;
    return TRUE;
}

static inline int
jit_cclass_test_byte(U8 c, U64 lo, U64 hi, bool non_ascii, bool deopt_high)
{
    if (c >= 128) {
        if (deopt_high) return -1;
        return non_ascii ? 1 : 0;
    }
    if (c < 64) {
        return ((lo >> c) & (U64)1) ? 1 : 0;
    }
    return ((hi >> (c - 64)) & (U64)1) ? 1 : 0;
}

static void
jit_sv_buf_append(pTHX_ SV *buf, const char *data, STRLEN dlen)
{
    STRLEN cur;
    char *p;
    if (dlen == 0) return;
    cur = SvCUR(buf);
    p = SvGROW(buf, cur + dlen + 1);
    memcpy(p + cur, data, dlen);
    cur += dlen;
    SvCUR_set(buf, cur);
    p[cur] = '\0';
}

bool
jit_sv_subst_ascii(pTHX_ SV *sv, SV *repl_sv, JitSubstSpec *spec,
                   SV **out_sv_ptr, IV *out_bool_ptr)
{
    U8 flags;
    const U8 *src;
    STRLEN len;
    const char *repl;
    STRLEN rlen;
    bool is_r, is_global;
    STRLEN first_start = 0, first_end = 0;
    bool found = FALSE;

    if (!sv || !repl_sv || !spec
        || (SvFLAGS(sv) & JIT_SV_READ_PV_MASK) != JIT_SV_READ_PV_EXPECT
        || (SvFLAGS(repl_sv) & JIT_SV_READ_PV_MASK) != JIT_SV_READ_PV_EXPECT) {
        return FALSE;
    }
    flags     = spec->flags;
    is_r      = (flags & JIT_SUBST_NONDESTRUCT) ? TRUE : FALSE;
    is_global = (flags & JIT_SUBST_GLOBAL) ? TRUE : FALSE;

    /* For in-place s///, Perl checks writability before matching. */
    if (!is_r) {
        if (sv == &PL_sv_undef || SvREADONLY(sv) || (SvFLAGS(sv) & SVf_PROTECT)
            || SvMAGICAL(sv) || SvTYPE(sv) > SVt_PVMG) {
            return FALSE;
        }
    }

    src  = (const U8 *)SvPVX_const(sv);
    len  = SvCUR(sv);
    repl = SvPVX_const(repl_sv);
    rlen = SvCUR(repl_sv);

    /* Phase 1: Find first match (and check for high-byte / $-newline deopts BEFORE any mutation). */
    if (flags & JIT_SUBST_LITERAL) {
        U8 l0   = spec->lit[0];
        U8 llen = spec->lit_len;
        if (len >= (STRLEN)llen) {
            const U8 *cur = src;
            const U8 *end = src + len - llen + 1;
            while (cur < end) {
                const U8 *hit = (const U8 *)memchr(cur, l0, (size_t)(end - cur));
                if (!hit) break;
                if (llen == 1 || memcmp(hit, spec->lit, llen) == 0) {
                    first_start = (STRLEN)(hit - src);
                    first_end   = first_start + llen;
                    found       = TRUE;
                    break;
                }
                cur = hit + 1;
            }
        }
    }
    else {
        U64 lo = spec->lo_mask, hi = spec->hi_mask;
        bool non_ascii  = (spec->cclass_flags & JIT_CCLASS_NON_ASCII) ? TRUE : FALSE;
        bool deopt_high = (spec->cclass_flags & JIT_CCLASS_DEOPT_HIGH) ? TRUE : FALSE;
        bool is_plus    = (flags & JIT_SUBST_PLUS) ? TRUE : FALSE;

        /* Pre-scan for high bytes if DEOPT_HIGH so we never partially mutate before deopting. */
        if (deopt_high) {
            STRLEN i;
            for (i = 0; i < len; i++) {
                if (src[i] >= 128) {
                    return FALSE;
                }
            }
        }

        if (flags & JIT_SUBST_ANCHOR_START) {
            if (len > 0 && jit_cclass_test_byte(src[0], lo, hi, non_ascii, FALSE) == 1) {
                STRLEN e = 1;
                if (is_plus) {
                    while (e < len && jit_cclass_test_byte(src[e], lo, hi, non_ascii, FALSE) == 1) {
                        e++;
                    }
                }
                first_start = 0;
                first_end   = e;
                found       = TRUE;
            }
        }
        else if (flags & (JIT_SUBST_ANCHOR_END_Z | JIT_SUBST_ANCHOR_END_DOLL)) {
            if (len > 0) {
                if ((flags & JIT_SUBST_ANCHOR_END_DOLL) && src[len - 1] == '\n') {
                    bool nl_in = ((lo >> '\n') & (U64)1) ? TRUE : FALSE;
                    if (!is_plus || !nl_in) {
                        return FALSE;
                    }
                }
                if (jit_cclass_test_byte(src[len - 1], lo, hi, non_ascii, FALSE) == 1) {
                    STRLEN s = len - 1;
                    if (is_plus) {
                        while (s > 0 && jit_cclass_test_byte(src[s - 1], lo, hi, non_ascii, FALSE) == 1) {
                            s--;
                        }
                    }
                    first_start = s;
                    first_end   = len;
                    found       = TRUE;
                }
            }
        }
        else {
            STRLEN i;
            for (i = 0; i < len; i++) {
                if (jit_cclass_test_byte(src[i], lo, hi, non_ascii, FALSE) == 1) {
                    STRLEN e = i + 1;
                    if (is_plus) {
                        while (e < len && jit_cclass_test_byte(src[e], lo, hi, non_ascii, FALSE) == 1) {
                            e++;
                        }
                    }
                    first_start = i;
                    first_end   = e;
                    found       = TRUE;
                    break;
                }
            }
        }
    }

    /* No-match fast path: zero mutation for in-place s///, simple copy for /r. */
    if (!found) {
        if (is_r) {
            SV *dst = spec->out_sv;
            char *dp;
            if (!dst) return FALSE;
            SvPOK_only(dst);
            SvUTF8_off(dst);
            dp = SvGROW(dst, len + 1);
            if (len > 0) memcpy(dp, src, len);
            dp[len] = '\0';
            SvCUR_set(dst, len);
            if (out_sv_ptr) *out_sv_ptr = dst;
        }
        if (spec->ret_mode == JIT_SUBST_RET_BOOL) {
            if (out_bool_ptr) *out_bool_ptr = 0;
        }
        else if (spec->ret_mode == JIT_SUBST_RET_SV_COUNT) {
            if (out_sv_ptr) *out_sv_ptr = &PL_sv_no;
        }
        return TRUE;
    }

    /* Phase 2: Build substituted string into target/work buffer and track last match span. */
    {
        SV *buf = is_r ? spec->out_sv : spec->buf_sv;
        STRLEN last_start = first_start;
        STRLEN last_end   = first_end;
        IV matches = 1;

        if (!buf) {
            return FALSE;
        }

        /* Single-match fast path (non-global OR anchored start/end) */
        if (!is_global
            || (flags & (JIT_SUBST_ANCHOR_START | JIT_SUBST_ANCHOR_END_Z | JIT_SUBST_ANCHOR_END_DOLL))) {
            STRLEN tail_len = len - first_end;
            STRLEN new_len  = first_start + rlen + tail_len;

            if (spec->pm_op) {
                if (!jit_sv_subst_record(aTHX_ spec->pm_op, (const char *)src, len,
                                         (SSize_t)last_start, (SSize_t)last_end)) {
                    return FALSE;
                }
            }

            if (is_r) {
                char *dp;
                SvPOK_only(buf);
                SvUTF8_off(buf);
                dp = SvGROW(buf, new_len + 1);
                if (first_start > 0) memcpy(dp, src, first_start);
                if (rlen > 0)        memcpy(dp + first_start, repl, rlen);
                if (tail_len > 0)    memcpy(dp + first_start + rlen, src + first_end, tail_len);
                dp[new_len] = '\0';
                SvCUR_set(buf, new_len);
                if (out_sv_ptr) *out_sv_ptr = buf;
            }
            else if (sv != repl_sv && !SvIsCOW(sv) && !SvOOK(sv) && new_len < SvLEN(sv)) {
                /* Ultra-fast in-place single-match update (zero allocs!) */
                char *dp = SvPVX(sv);
                SvPOK_only(sv);
                SvUTF8_off(sv);
                if (tail_len > 0 && first_start + rlen != first_end) {
                    memmove(dp + first_start + rlen, dp + first_end, tail_len);
                }
                if (rlen > 0) memcpy(dp + first_start, repl, rlen);
                dp[new_len] = '\0';
                SvCUR_set(sv, new_len);
            }
            else {
                char *dp;
                SvPOK_only(buf);
                SvUTF8_off(buf);
                dp = SvGROW(buf, new_len + 1);
                if (first_start > 0) memcpy(dp, src, first_start);
                if (rlen > 0)        memcpy(dp + first_start, repl, rlen);
                if (tail_len > 0)    memcpy(dp + first_start + rlen, src + first_end, tail_len);
                dp[new_len] = '\0';
                SvCUR_set(buf, new_len);
                sv_setpvn(sv, dp, new_len);
                SvUTF8_off(sv);
            }
        }
        else {
            /* Global /g match loop */
            STRLEN pos = first_end;
            SvPOK_only(buf);
            SvUTF8_off(buf);
            SvCUR_set(buf, 0);
            (void)SvGROW(buf, len + rlen + 1);
            jit_sv_buf_append(aTHX_ buf, (const char *)src, first_start);
            jit_sv_buf_append(aTHX_ buf, repl, rlen);

            if (flags & JIT_SUBST_LITERAL) {
                U8 l0   = spec->lit[0];
                U8 llen = spec->lit_len;
                while (pos + (STRLEN)llen <= len) {
                    const U8 *hit = (const U8 *)memchr(src + pos, l0,
                                                       (size_t)(len - pos - llen + 1));
                    STRLEN hs;
                    if (!hit) break;
                    hs = (STRLEN)(hit - src);
                    if (llen == 1 || memcmp(hit, spec->lit, llen) == 0) {
                        jit_sv_buf_append(aTHX_ buf, (const char *)(src + pos), hs - pos);
                        jit_sv_buf_append(aTHX_ buf, repl, rlen);
                        last_start = hs;
                        last_end   = hs + llen;
                        pos        = last_end;
                        matches++;
                    }
                    else {
                        jit_sv_buf_append(aTHX_ buf, (const char *)(src + pos), hs + 1 - pos);
                        pos = hs + 1;
                    }
                }
            }
            else {
                U64 lo = spec->lo_mask, hi = spec->hi_mask;
                bool non_ascii = (spec->cclass_flags & JIT_CCLASS_NON_ASCII) ? TRUE : FALSE;
                bool is_plus   = (flags & JIT_SUBST_PLUS) ? TRUE : FALSE;
                STRLEN i = pos;
                while (i < len) {
                    if (jit_cclass_test_byte(src[i], lo, hi, non_ascii, FALSE) == 1) {
                        STRLEN e = i + 1;
                        if (is_plus) {
                            while (e < len && jit_cclass_test_byte(src[e], lo, hi, non_ascii, FALSE) == 1) {
                                e++;
                            }
                        }
                        jit_sv_buf_append(aTHX_ buf, (const char *)(src + pos), i - pos);
                        jit_sv_buf_append(aTHX_ buf, repl, rlen);
                        last_start = i;
                        last_end   = e;
                        pos        = e;
                        i          = e;
                        matches++;
                    }
                    else {
                        i++;
                    }
                }
            }

            if (pos < len) {
                jit_sv_buf_append(aTHX_ buf, (const char *)(src + pos), len - pos);
            }
            else if (SvCUR(buf) == 0) {
                SvPVX(buf)[0] = '\0';
            }

            if (spec->pm_op) {
                if (!jit_sv_subst_record(aTHX_ spec->pm_op, (const char *)src, len,
                                         (SSize_t)last_start, (SSize_t)last_end)) {
                    return FALSE;
                }
            }

            if (is_r) {
                if (out_sv_ptr) *out_sv_ptr = buf;
            }
            else {
                sv_setpvn(sv, SvPVX_const(buf), SvCUR(buf));
                SvUTF8_off(sv);
            }
        }

        if (spec->ret_mode == JIT_SUBST_RET_BOOL) {
            if (out_bool_ptr) *out_bool_ptr = 1;
        }
        else if (spec->ret_mode == JIT_SUBST_RET_SV_COUNT) {
            if (!spec->out_sv) return FALSE;
            sv_setiv(spec->out_sv, matches);
            if (out_sv_ptr) *out_sv_ptr = spec->out_sv;
        }
    }
    return TRUE;
}

/* =========================================================================
 * M21: General OP_MATCH, OP_POS, $1/$2/$& capture reads, OP_JOIN, OP_SPRINTF
 * ========================================================================= */

bool
jit_classify_capture_gv(pTHX_ GV *gv, I32 *out_paren)
{
    const char *name;
    STRLEN len;
    if (!gv || !isGV_with_GP(gv) || !GvGP(gv) || GvSTASH(gv) != PL_defstash) {
        return FALSE;
    }
    name = GvNAME(gv);
    len  = GvNAMELEN(gv);
    if (!name || len == 0) {
        return FALSE;
    }
    if (len == 1) {
        if (name[0] == '&') { if (out_paren) *out_paren = 0;  return TRUE; }
        if (name[0] == '`') { if (out_paren) *out_paren = -2; return TRUE; }
        if (name[0] == '\'') { if (out_paren) *out_paren = -1; return TRUE; }
        if (name[0] == '+') { if (out_paren) *out_paren = -3; return TRUE; }
        if (name[0] >= '1' && name[0] <= '9') {
            if (out_paren) *out_paren = (I32)(name[0] - '0');
            return TRUE;
        }
        return FALSE;
    }
    if (len == 2 && name[0] >= '1' && name[0] <= '9'
        && name[1] >= '0' && name[1] <= '9') {
        if (out_paren) *out_paren = (I32)((name[0] - '0') * 10 + (name[1] - '0'));
        return TRUE;
    }
    return FALSE;
}

static bool
jit_tok_bit_match(const JitTokRxStep *st, U8 c, bool *need_fallback)
{
    if (c < 64) {
        return ((st->lo >> c) & (U64)1) != 0;
    }
    if (c < 128) {
        return ((st->hi >> (c - 64)) & (U64)1) != 0;
    }
    if (st->cflags & JIT_CCLASS_DEOPT_HIGH) {
        *need_fallback = TRUE;
        return FALSE;
    }
    return (st->cflags & JIT_CCLASS_NON_ASCII) ? TRUE : FALSE;
}

static void
jit_tok_skip_x(const char **pp, const char *end, bool is_ext)
{
    const char *p = *pp;
    if (!is_ext) return;
    while (p < end) {
        U8 c = (U8)*p;
        if (c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\f') {
            p++;
            continue;
        }
        if (c == '#') {
            p++;
            while (p < end && *p != '\n') p++;
            if (p < end && *p == '\n') p++;
            continue;
        }
        break;
    }
    *pp = p;
}

static bool
jit_tok_parse_lit_byte(const char **pp, const char *end, U8 *out_ch)
{
    const char *p = *pp;
    U8 c;
    if (p >= end) return FALSE;
    c = (U8)*p;
    if (c == '\\') {
        U8 esc;
        if (p + 2 > end) return FALSE;
        esc = (U8)p[1];
        switch (esc) {
        case 't': *out_ch = '\t'; *pp = p + 2; return TRUE;
        case 'n': *out_ch = '\n'; *pp = p + 2; return TRUE;
        case 'r': *out_ch = '\r'; *pp = p + 2; return TRUE;
        case 'f': *out_ch = '\f'; *pp = p + 2; return TRUE;
        case 'x': {
            int h1, h2, val;
            if (p + 4 > end) return FALSE;
            h1 = jit_hex_val((U8)p[2]);
            h2 = jit_hex_val((U8)p[3]);
            if (h1 < 0 || h2 < 0) return FALSE;
            val = (h1 << 4) | h2;
            if (val > 0x7F) return FALSE;
            *out_ch = (U8)val;
            *pp = p + 4;
            return TRUE;
        }
        case '\\': case '.': case '-': case '/': case '"': case '\'':
        case '[': case ']': case '(': case ')': case '{': case '}':
        case '+': case '*': case '?': case '|': case '^': case '$':
        case ' ': case '#':
            *out_ch = esc;
            *pp = p + 2;
            return TRUE;
        default:
            return FALSE;
        }
    }
    if (c >= 0x80 || c == '^' || c == '$' || c == '.' || c == '*'
        || c == '+' || c == '?' || c == '(' || c == ')' || c == '['
        || c == ']' || c == '{' || c == '}' || c == '|') {
        return FALSE;
    }
    *out_ch = c;
    *pp = p + 1;
    return TRUE;
}

static bool
jit_tok_scan_cclass(const char **pp, const char *end,
                    U64 *out_lo, U64 *out_hi, U8 *out_cflags)
{
    const char *p = *pp;
    if (p >= end) return FALSE;
    if (p[0] == '\\' && p + 2 <= end
        && (p[1] == 'd' || p[1] == 's' || p[1] == 'w'
            || p[1] == 'D' || p[1] == 'S' || p[1] == 'W')) {
        if (!jit_parse_cclass_expr(p, p + 2, out_lo, out_hi, out_cflags)) {
            return FALSE;
        }
        *pp = p + 2;
        return TRUE;
    }
    if (p[0] == '[') {
        const char *q = p + 1;
        if (q < end && *q == '^') q++;
        if (q < end && *q == ']') q++;
        while (q < end) {
            if (*q == '\\' && q + 1 < end) {
                q += 2;
                continue;
            }
            if (*q == '[' && q + 1 < end && q[1] == ':') {
                q += 2;
                while (q + 1 < end && !(q[0] == ':' && q[1] == ']')) q++;
                if (q + 1 >= end) return FALSE;
                q += 2;
                continue;
            }
            if (*q == ']') {
                if (!jit_parse_cclass_expr(p, q + 1, out_lo, out_hi, out_cflags)) {
                    return FALSE;
                }
                *pp = q + 1;
                return TRUE;
            }
            q++;
        }
    }
    return FALSE;
}

bool
jit_analyze_tok_rx(pTHX_ PMOP *pm, REGEXP *rx, JitTokRxSpec *out)
{
    U32 ext;
    U8 want;
    const char *p, *end;
    STRLEN len;
    bool is_ext;
    bool in_cap = FALSE;
    bool seen_cap = FALSE;
    bool grp_prev_ext[8];
    bool grp_is_cap[8];
    U8 grp_sp = 0;
    U8 i;

    if (!pm || !rx || !out) return FALSE;
    if (!(pm->op_pmflags & PMf_GLOBAL) || (pm->op_pmflags & PMf_ONCE)) {
        return FALSE;
    }
    want = (U8)(pm->op_flags & OPf_WANT);
    if (want != OPf_WANT_SCALAR && want != OPf_WANT_VOID) {
        return FALSE;
    }
    if (SvUTF8((SV *)rx) || RX_NPARENS(rx) > 1) {
        return FALSE;
    }
    ext = RX_EXTFLAGS(rx);
    if ((ext & (RXf_PMf_FOLD | RXf_PMf_EXTENDED_MORE | RXf_EVAL_SEEN | RXf_TAINTED))
        || get_regex_charset(ext) == REGEX_LOCALE_CHARSET) {
        return FALSE;
    }
    is_ext = (ext & RXf_PMf_EXTENDED) ? TRUE : FALSE;
    p   = RX_PRECOMP_const(rx);
    len = RX_PRELEN(rx);
    if (!p || len < 3) return FALSE;
    end = p + len;

    /* Unwrap outer (?^flags:...) wrapper if present */
    if (len >= 5 && p[0] == '(' && p[1] == '?' && p[2] == '^' && end[-1] == ')') {
        const char *q = p + 3;
        bool wrap_ext = FALSE;
        while (q < end - 1 && *q != ':') {
            if (*q == 'x') {
                wrap_ext = TRUE;
            }
            else if (*q != 'u' && *q != 'a' && *q != 'd' && *q != 'm') {
                return FALSE;
            }
            q++;
        }
        if (q >= end - 1 || *q != ':') return FALSE;
        if (wrap_ext) is_ext = TRUE;
        p   = q + 1;
        end = end - 1;
    }

    jit_tok_skip_x(&p, end, is_ext);
    if (end - p < 3 || p[0] != '\\' || p[1] != 'G') {
        return FALSE;
    }
    p += 2;

    memset(out, 0, sizeof(*out));
    out->pm_op       = pm;
    out->is_continue = (pm->op_pmflags & PMf_CONTINUE) ? 1 : 0;

    while (p < end) {
        JitTokRxStep *st;
        jit_tok_skip_x(&p, end, is_ext);
        if (p >= end) break;
        if (out->num_steps >= JIT_TOK_MAX_STEPS) return FALSE;
        st = &out->steps[out->num_steps];
        memset(st, 0, sizeof(*st));

        if (p[0] == '(') {
            if (p + 2 < end && p[1] == '?' && p[2] == '=') {
                /* Positive single-atom lookahead: (?= <lit-or-cclass> ) */
                const char *q = p + 3;
                jit_tok_skip_x(&q, end, is_ext);
                if (q < end && (q[0] == '['
                    || (q[0] == '\\' && q + 2 <= end
                        && (q[1] == 'd' || q[1] == 's' || q[1] == 'w'
                            || q[1] == 'D' || q[1] == 'S' || q[1] == 'W')))) {
                    U64 lo = 0, hi = 0;
                    U8 cf = 0;
                    if (!jit_tok_scan_cclass(&q, end, &lo, &hi, &cf)) return FALSE;
                    jit_tok_skip_x(&q, end, is_ext);
                    if (q >= end || *q != ')') return FALSE;
                    st->op     = JIT_TOK_LOOKAHEAD_CCLASS;
                    st->lo     = lo;
                    st->hi     = hi;
                    st->cflags = cf;
                    out->num_steps++;
                    p = q + 1;
                    continue;
                }
                else {
                    U8 lit = 0;
                    if (!jit_tok_parse_lit_byte(&q, end, &lit)) return FALSE;
                    jit_tok_skip_x(&q, end, is_ext);
                    if (q >= end || *q != ')') return FALSE;
                    st->op  = JIT_TOK_LOOKAHEAD_LIT;
                    st->lit = lit;
                    out->num_steps++;
                    p = q + 1;
                    continue;
                }
            }
            if (p + 2 < end && p[1] == '?' && (p[2] == ':' || p[2] == '^')) {
                const char *q = p + 3;
                bool sub_ext = (p[2] == '^') ? FALSE : is_ext;
                if (p[2] == '^') {
                    while (q < end && *q != ':') {
                        if (*q == 'x') {
                            sub_ext = TRUE;
                        }
                        else if (*q != 'u' && *q != 'a' && *q != 'd' && *q != 'm') {
                            return FALSE;
                        }
                        q++;
                    }
                    if (q >= end || *q != ':') return FALSE;
                    q++;
                }
                /* Try single-cclass group (?^:[\x20\x09])+ / * / 1 (interpolated qr//) */
                {
                    const char *cq = q;
                    U64 lo = 0, hi = 0;
                    U8 cf = 0;
                    jit_tok_skip_x(&cq, end, sub_ext);
                    if (cq < end && (cq[0] == '['
                        || (cq[0] == '\\' && cq + 2 <= end
                            && (cq[1] == 'd' || cq[1] == 's' || cq[1] == 'w'
                                || cq[1] == 'D' || cq[1] == 'S' || cq[1] == 'W')))
                        && jit_tok_scan_cclass(&cq, end, &lo, &hi, &cf)) {
                        jit_tok_skip_x(&cq, end, sub_ext);
                        if (cq < end && *cq == ')') {
                            cq++;
                            jit_tok_skip_x(&cq, end, is_ext);
                            st->lo     = lo;
                            st->hi     = hi;
                            st->cflags = cf;
                            if (cq < end && *cq == '+') {
                                st->op = JIT_TOK_CCLASS_PLUS;
                                cq++;
                            }
                            else if (cq < end && *cq == '*') {
                                st->op = JIT_TOK_CCLASS_STAR;
                                cq++;
                            }
                            else if (cq < end && (*cq == '?' || *cq == '{')) {
                                return FALSE;
                            }
                            else {
                                st->op = JIT_TOK_CCLASS_1;
                            }
                            if (cq < end && (*cq == '?' || *cq == '+')) {
                                return FALSE;
                            }
                            out->num_steps++;
                            p = cq;
                            continue;
                        }
                    }
                }
                /* Try optional (?:<lit><cclass>+)? */
                {
                    const char *oq = q;
                    U8 lit = 0;
                    U64 lo = 0, hi = 0;
                    U8 cf = 0;
                    jit_tok_skip_x(&oq, end, sub_ext);
                    if (jit_tok_parse_lit_byte(&oq, end, &lit)) {
                        jit_tok_skip_x(&oq, end, sub_ext);
                        if (jit_tok_scan_cclass(&oq, end, &lo, &hi, &cf)) {
                            jit_tok_skip_x(&oq, end, sub_ext);
                            if (oq < end && *oq == '+') {
                                oq++;
                                jit_tok_skip_x(&oq, end, sub_ext);
                                if (oq < end && *oq == ')') {
                                    oq++;
                                    jit_tok_skip_x(&oq, end, is_ext);
                                    if (oq < end && *oq == '?') {
                                        st->op     = JIT_TOK_OPT_LIT_PLUS;
                                        st->lit    = lit;
                                        st->lo     = lo;
                                        st->hi     = hi;
                                        st->cflags = cf;
                                        out->num_steps++;
                                        p = oq + 1;
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                }
                /* Inline non-capturing group (must not be followed by quantifier) */
                if (grp_sp >= 8) return FALSE;
                grp_prev_ext[grp_sp] = is_ext;
                grp_is_cap[grp_sp]   = FALSE;
                grp_sp++;
                is_ext = sub_ext;
                p = q;
                continue;
            }
            if (in_cap || seen_cap || (p + 1 < end && p[1] == '?') || grp_sp >= 8) {
                return FALSE;
            }
            st->op = JIT_TOK_CAP_START;
            out->num_steps++;
            grp_prev_ext[grp_sp] = is_ext;
            grp_is_cap[grp_sp]   = TRUE;
            grp_sp++;
            in_cap   = TRUE;
            seen_cap = TRUE;
            p++;
            continue;
        }
        if (p[0] == ')') {
            bool was_cap;
            if (grp_sp == 0) return FALSE;
            grp_sp--;
            is_ext  = grp_prev_ext[grp_sp];
            was_cap = grp_is_cap[grp_sp];
            if (was_cap) {
                if (!in_cap) return FALSE;
                st->op = JIT_TOK_CAP_END;
                out->num_steps++;
                in_cap = FALSE;
            }
            p++;
            /* Reject any quantifier on a closing group/capture */
            {
                const char *pq = p;
                jit_tok_skip_x(&pq, end, is_ext);
                if (pq < end && (*pq == '*' || *pq == '+' || *pq == '?' || *pq == '{')) {
                    return FALSE;
                }
            }
            continue;
        }
        if (p[0] == '['
            || (p[0] == '\\' && p + 2 <= end
                && (p[1] == 'd' || p[1] == 's' || p[1] == 'w'
                    || p[1] == 'D' || p[1] == 'S' || p[1] == 'W'))) {
            U64 lo = 0, hi = 0;
            U8 cf = 0;
            if (!jit_tok_scan_cclass(&p, end, &lo, &hi, &cf)) return FALSE;
            jit_tok_skip_x(&p, end, is_ext);
            st->lo     = lo;
            st->hi     = hi;
            st->cflags = cf;
            if (p < end && *p == '+') {
                st->op = JIT_TOK_CCLASS_PLUS;
                p++;
            }
            else if (p < end && *p == '*') {
                st->op = JIT_TOK_CCLASS_STAR;
                p++;
            }
            else if (p < end && (*p == '?' || *p == '{')) {
                return FALSE;
            }
            else {
                st->op = JIT_TOK_CCLASS_1;
            }
            /* Reject non-greedy/possessive modifier after + or * */
            if (p < end && (*p == '?' || *p == '+')) {
                return FALSE;
            }
            out->num_steps++;
            continue;
        }
        {
            U8 lit = 0;
            if (!jit_tok_parse_lit_byte(&p, end, &lit)) return FALSE;
            jit_tok_skip_x(&p, end, is_ext);
            if (p < end && (*p == '*' || *p == '+' || *p == '?' || *p == '{')) {
                return FALSE;
            }
            st->op  = JIT_TOK_LITERAL;
            st->lit = lit;
            out->num_steps++;
        }
    }

    if (in_cap || grp_sp != 0 || out->num_steps == 0) return FALSE;
    out->has_cap = seen_cap ? 1 : 0;
    if ((U32)out->has_cap != RX_NPARENS(rx)) return FALSE;

    /* Strict determinism verification: every '+' or '*' greedy step must be disjoint
     * from the leading byte/cclass of any following consuming or lookahead step so
     * greedy scanning matches Perl's NFA without backtracking. */
    for (i = 0; i < out->num_steps; i++) {
        const JitTokRxStep *si = &out->steps[i];
        U8 j;
        if (si->op != JIT_TOK_CCLASS_PLUS && si->op != JIT_TOK_CCLASS_STAR
            && si->op != JIT_TOK_OPT_LIT_PLUS) {
            continue;
        }
        for (j = (U8)(i + 1); j < out->num_steps; j++) {
            const JitTokRxStep *sj = &out->steps[j];
            if (sj->op == JIT_TOK_CAP_START || sj->op == JIT_TOK_CAP_END) {
                continue;
            }
            if (sj->op == JIT_TOK_LITERAL || sj->op == JIT_TOK_OPT_LIT_PLUS
                || sj->op == JIT_TOK_LOOKAHEAD_LIT) {
                bool fb = FALSE;
                if (jit_tok_bit_match(si, sj->lit, &fb) || fb) {
                    return FALSE;
                }
            }
            else if (sj->op == JIT_TOK_CCLASS_1 || sj->op == JIT_TOK_CCLASS_PLUS
                     || sj->op == JIT_TOK_CCLASS_STAR
                     || sj->op == JIT_TOK_LOOKAHEAD_CCLASS) {
                if ((si->lo & sj->lo) != 0 || (si->hi & sj->hi) != 0) {
                    return FALSE;
                }
                if ((si->cflags & (JIT_CCLASS_NON_ASCII | JIT_CCLASS_DEOPT_HIGH))
                    && (sj->cflags & (JIT_CCLASS_NON_ASCII | JIT_CCLASS_DEOPT_HIGH))) {
                    return FALSE;
                }
            }
            if (sj->op != JIT_TOK_LOOKAHEAD_LIT && sj->op != JIT_TOK_LOOKAHEAD_CCLASS) {
                break;
            }
        }
    }
    return TRUE;
}

bool
jit_tok_rx_same_pattern(SV *rv, const REGEXP *expected)
{
    const REGEXP *rx;
    if (!rv || !expected || SvTYPE(rv) != SVt_REGEXP) {
        return FALSE;
    }
    rx = (const REGEXP *)rv;
    if ((bool)SvUTF8((const SV *)rx) != (bool)SvUTF8((const SV *)expected)
        || RX_NPARENS(rx) != RX_NPARENS(expected)
        || (RX_EXTFLAGS(rx) & ~RXf_MATCH_UTF8) != (RX_EXTFLAGS(expected) & ~RXf_MATCH_UTF8)
        || RX_PRELEN(rx) != RX_PRELEN(expected)) {
        return FALSE;
    }
    {
        const char *pa, *pb;
        if (!SvPVX_const(rx) || !SvPVX_const(expected)) {
            return FALSE;
        }
        pa = RX_PRECOMP_const(rx);
        pb = RX_PRECOMP_const(expected);
        if (pa == pb) {
            return TRUE;
        }
        return memcmp(pa, pb, (size_t)RX_PRELEN(expected)) == 0;
    }
}

bool
jit_sv_match_tok_rx(pTHX_ SV *target, JitTokRxSpec *spec,
                    SV *re_sv, IV *out_matched)
{
    const U8 *pv;
    STRLEN len;
    MAGIC *mg;
    SSize_t start_pos, p, cap_s = -1, cap_e = -1;
    U8 i;
    bool need_fallback = FALSE;
    PMOP *pm;
    REGEXP *rx;
    SV *copy;

    if (!target || !spec || !spec->pm_op) {
        return FALSE;
    }
    pm = spec->pm_op;
    if (UNLIKELY(SvGMAGICAL(target) || SvAMAGIC(target)
                 || !SvPOK(target) || SvUTF8(target))) {
        return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
    }

    pv  = (const U8 *)SvPVX_const(target);
    len = SvCUR(target);
    mg  = SvMAGICAL(target) ? mg_find(target, PERL_MAGIC_regex_global) : NULL;
    start_pos = (mg && mg->mg_len >= 0) ? mg->mg_len : 0;
    if (start_pos > (SSize_t)len) {
        if (!spec->is_continue && mg) {
            mg->mg_len    = -1;
            mg->mg_flags &= ~(MGf_MINMATCH | MGf_BYTES);
        }
        if (out_matched) *out_matched = 0;
        return TRUE;
    }

    p = start_pos;
    for (i = 0; i < spec->num_steps; i++) {
        const JitTokRxStep *st = &spec->steps[i];
        switch (st->op) {
        case JIT_TOK_LITERAL:
            if (p >= (SSize_t)len || pv[p] != st->lit) {
                goto no_match;
            }
            p++;
            break;
        case JIT_TOK_CCLASS_1:
            if (p >= (SSize_t)len || !jit_tok_bit_match(st, pv[p], &need_fallback)) {
                if (UNLIKELY(need_fallback)) {
                    return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
                }
                goto no_match;
            }
            p++;
            break;
        case JIT_TOK_CCLASS_PLUS:
            if (p >= (SSize_t)len || !jit_tok_bit_match(st, pv[p], &need_fallback)) {
                if (UNLIKELY(need_fallback)) {
                    return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
                }
                goto no_match;
            }
            p++;
            while (p < (SSize_t)len && jit_tok_bit_match(st, pv[p], &need_fallback)) {
                p++;
            }
            if (UNLIKELY(need_fallback)) {
                return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
            }
            break;
        case JIT_TOK_CCLASS_STAR:
            while (p < (SSize_t)len && jit_tok_bit_match(st, pv[p], &need_fallback)) {
                p++;
            }
            if (UNLIKELY(need_fallback)) {
                return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
            }
            break;
        case JIT_TOK_OPT_LIT_PLUS:
            if (p + 1 < (SSize_t)len && pv[p] == st->lit) {
                bool ok1 = jit_tok_bit_match(st, pv[p + 1], &need_fallback);
                if (UNLIKELY(need_fallback)) {
                    return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
                }
                if (ok1) {
                    p += 2;
                    while (p < (SSize_t)len && jit_tok_bit_match(st, pv[p], &need_fallback)) {
                        p++;
                    }
                    if (UNLIKELY(need_fallback)) {
                        return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
                    }
                }
            }
            break;
        case JIT_TOK_LOOKAHEAD_LIT:
            if (p >= (SSize_t)len || pv[p] != st->lit) {
                goto no_match;
            }
            break;
        case JIT_TOK_LOOKAHEAD_CCLASS:
            if (p >= (SSize_t)len || !jit_tok_bit_match(st, pv[p], &need_fallback)) {
                if (UNLIKELY(need_fallback)) {
                    return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
                }
                goto no_match;
            }
            break;
        case JIT_TOK_CAP_START:
            cap_s = p;
            break;
        case JIT_TOK_CAP_END:
            cap_e = p;
            break;
        default:
            return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
        }
    }

    /* Fall back on zero-width matches so MGf_MINMATCH /g rules stay exact */
    if (UNLIKELY(p == start_pos)) {
        return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
    }

    /* Update pos($target) */
    if (UNLIKELY(!mg)) {
        sv_magic(target, NULL, PERL_MAGIC_regex_global, NULL, 0);
        mg = mg_find(target, PERL_MAGIC_regex_global);
        if (!mg) {
            return jit_sv_match_general(aTHX_ target, pm, spec->regcomp_op, re_sv, out_matched);
        }
    }
    mg->mg_len    = p;
    mg->mg_flags &= ~(MGf_MINMATCH | MGf_BYTES);

    /* Update PL_curpm and rx capture spans (with zero-copy COW fast path) */
    if (spec->is_dyn_qr) {
        REGEXP *cur_re;
        if (!spec->expected_rx) {
            return FALSE;
        }
        if (!spec->priv_rx || SvREFCNT(spec->priv_rx) > 2) {
            REGEXP *fresh = Perl_reg_temp_copy(aTHX_ NULL, spec->expected_rx);
            if (!fresh) return FALSE;
            if (spec->priv_rx) ReREFCNT_dec(spec->priv_rx);
            spec->priv_rx = fresh;
        }
        cur_re = PM_GETRE(pm);
        if (cur_re != spec->priv_rx) {
            PM_SETRE(pm, ReREFCNT_inc(spec->priv_rx));
            if (cur_re) ReREFCNT_dec(cur_re);
        }
        rx = spec->priv_rx;
    }
    else {
        rx = PM_GETRE(pm);
        if (UNLIKELY(!rx)) {
            return FALSE;
        }
        if (UNLIKELY(SvREFCNT(rx) > 1)) {
            REGEXP *fresh = Perl_reg_temp_copy(aTHX_ NULL, rx);
            if (!fresh) return FALSE;
            PM_SETRE(pm, fresh);
            ReREFCNT_dec(rx);
            rx = fresh;
        }
    }
    if (UNLIKELY(RX_MATCH_COPIED(rx))) {
        Safefree(RX_SUBBEG(rx));
        RX_MATCH_COPIED_off(rx);
    }
    copy = RX_SAVED_COPY(rx);
    if (UNLIKELY(!(copy && SvIsCOW(copy) && SvIsCOW(target) && !SvUTF8(copy)
                   && SvPVX_const(copy) == (const char *)pv && SvCUR(copy) == len))) {
        if (!copy || SvREFCNT(copy) > 1 || SvREADONLY(copy) || SvMAGICAL(copy)) {
            if (copy) SvREFCNT_dec(copy);
            copy = newSV(0);
            RX_SAVED_COPY(rx) = copy;
        }
        sv_setsv_flags(copy, target, SV_NOSTEAL);
        SvUTF8_off(copy);
    }
    RX_EXTFLAGS(rx)  &= ~RXf_MATCH_UTF8;
    RX_SUBBEG(rx)     = SvPVX(copy);
    RX_SUBLEN(rx)     = (SSize_t)SvCUR(copy);
    RX_SUBOFFSET(rx)  = 0;
    RX_SUBCOFFSET(rx) = 0;
    if (LIKELY(RX_OFFSp(rx) != NULL)) {
        RX_OFFS_START(rx, 0) = start_pos;
        RX_OFFS_END(rx, 0)   = p;
        if (spec->has_cap && RX_NPARENS(rx) >= 1) {
            RX_OFFS_START(rx, 1)  = cap_s;
            RX_OFFS_END(rx, 1)    = cap_e;
            RX_LASTPAREN(rx)      = 1;
            RX_LASTCLOSEPAREN(rx) = 1;
        }
        else {
            RX_LASTPAREN(rx)      = 0;
            RX_LASTCLOSEPAREN(rx) = 0;
        }
    }
    PL_curpm = pm;
    if (out_matched) *out_matched = 1;
    return TRUE;

no_match:
    if (!spec->is_continue && mg) {
        mg->mg_len    = -1;
        mg->mg_flags &= ~(MGf_MINMATCH | MGf_BYTES);
    }
    if (out_matched) *out_matched = 0;
    return TRUE;
}

bool
jit_sv_match_general(pTHX_ SV *target, PMOP *pm, OP *regcomp_op,
                     SV *re_sv, IV *out_matched)
{
    REGEXP *rx;
    U8 want;
    OP *saved_op;
    bool is_stacked;

    if (!target || !pm || SvGMAGICAL(target) || SvAMAGIC(target)) {
        return FALSE;
    }
    if (!SvOK(target) && ckWARN(WARN_UNINITIALIZED)) {
        return FALSE;
    }
    want = (U8)(pm->op_flags & OPf_WANT);
    if (want != OPf_WANT_SCALAR && want != OPf_WANT_VOID) {
        return FALSE;
    }
    if (pm->op_pmflags & PMf_ONCE) {
        return FALSE;
    }
    if (regcomp_op) {
        if (!re_sv || !SvROK(re_sv) || SvGMAGICAL(re_sv)) {
            return FALSE;
        }
        rx = SvRX(re_sv);
        if (!rx || (SV *)rx != SvRV(re_sv)) {
            return FALSE;
        }
    }
    else {
        rx = PM_GETRE(pm);
        if (!rx) {
            return FALSE;
        }
    }
    if (RX_EXTFLAGS(rx) & RXf_EVAL_SEEN) {
        return FALSE;
    }

    is_stacked = (pm->op_flags & OPf_STACKED) ? TRUE : FALSE;
    {
        SV **swap_slot = NULL;
        SV *saved_slot_sv = NULL;
        if (!is_stacked) {
            if (pm->op_targ == 0) {
                if (GvSV(PL_defgv) != target) {
                    swap_slot     = &GvSV(PL_defgv);
                    saved_slot_sv = *swap_slot;
                    *swap_slot    = target;
                }
            }
            else if (!PL_curpad) {
                return FALSE;
            }
            else if (PL_curpad[pm->op_targ] != target) {
                swap_slot     = &PL_curpad[pm->op_targ];
                saved_slot_sv = *swap_slot;
                *swap_slot    = target;
            }
        }

        saved_op = PL_op;
        {
            SSize_t old_tmps = PL_tmps_ix;
            if (is_stacked) {
                rpp_extend(regcomp_op ? 2 : 1);
                rpp_push_1(target);
            }
            if (regcomp_op) {
                rpp_extend(1);
                rpp_push_1(re_sv);
                PL_op = regcomp_op;
                PL_op = PL_op->op_ppaddr(aTHX);
                if (UNLIKELY(PL_op != (OP *)pm)) {
                    if (is_stacked) {
                        rpp_popfree_1();
                    }
                    if (swap_slot) {
                        *swap_slot = saved_slot_sv;
                    }
                    PL_op = saved_op;
                    if (UNLIKELY(PL_tmps_ix > old_tmps)) {
                        jit_unwind_tmps_above(aTHX_ old_tmps, FALSE);
                    }
                    return FALSE;
                }
            }
            else {
                PL_op = (OP *)pm;
            }

            (void)PL_op->op_ppaddr(aTHX);
            if (swap_slot) {
                *swap_slot = saved_slot_sv;
            }
            if (want == OPf_WANT_SCALAR) {
                SV *res = *PL_stack_sp;
                if (out_matched) {
                    *out_matched = (res && SvTRUE_NN(res)) ? 1 : 0;
                }
                rpp_popfree_1();
            }
            else if (out_matched) {
                *out_matched = 0;
            }
            PL_op = saved_op;
            if (UNLIKELY(PL_tmps_ix > old_tmps)) {
                jit_unwind_tmps_above(aTHX_ old_tmps, FALSE);
            }
        }
    }
    return TRUE;
}

bool
jit_sv_pos_get(pTHX_ SV *sv, SV *targ, SV **out_sv)
{
    MAGIC *mg;
    SSize_t off;
    if (!sv || !out_sv || SvGMAGICAL(sv) || SvROK(sv)) {
        return FALSE;
    }
    mg = SvMAGICAL(sv) ? mg_find(sv, PERL_MAGIC_regex_global) : NULL;
    if (!mg || mg->mg_len < 0) {
        *out_sv = &PL_sv_undef;
        return TRUE;
    }
    off = mg->mg_len;
    if (SvUTF8(sv) && (mg->mg_flags & MGf_BYTES)) {
        off = (SSize_t)sv_pos_b2u_flags(sv, (STRLEN)off, 0);
    }
    if (LIKELY(targ != NULL && !SvREADONLY(targ) && !SvMAGICAL(targ))) {
        sv_setiv(targ, (IV)off);
        *out_sv = targ;
    }
    else {
        *out_sv = sv_2mortal(newSViv((IV)off));
    }
    return TRUE;
}

bool
jit_sv_pos_set(pTHX_ SV *target, SV *val_sv, IV val_iv, bool is_iv)
{
    MAGIC *mg;
    STRLEN blen = 0;
    SSize_t pos_val;
    bool is_undef = FALSE;

    if (!target || SvREADONLY(target) || (SvFLAGS(target) & SVf_PROTECT)
        || SvGMAGICAL(target) || SvROK(target) || SvTYPE(target) > SVt_PVMG) {
        return FALSE;
    }
    if (!is_iv) {
        if (!val_sv || SvGMAGICAL(val_sv) || SvAMAGIC(val_sv)) {
            return FALSE;
        }
        if (!SvOK(val_sv)) {
            is_undef = TRUE;
        }
        else {
            if (SvROK(val_sv)) return FALSE;
            if (!SvIOK(val_sv) && !SvNOK(val_sv) && ckWARN(WARN_NUMERIC)) {
                return FALSE;
            }
            val_iv = SvIV_nomg(val_sv);
        }
    }

    if (is_undef) {
        mg = SvMAGICAL(target) ? mg_find(target, PERL_MAGIC_regex_global) : NULL;
        if (mg) {
            mg->mg_len = -1;
        }
        return TRUE;
    }

    if (!SvOK(target)) {
        if (ckWARN(WARN_UNINITIALIZED)) {
            return FALSE;
        }
        blen = 0;
    }
    else {
        (void)SvPV_nomg_const(target, blen);
    }

    if (SvUTF8(target)) {
        STRLEN ulen = sv_len_utf8_nomg(target);
        if (val_iv < 0) {
            val_iv += (IV)ulen;
            if (val_iv < 0) val_iv = 0;
        }
        else if ((UV)val_iv > (UV)ulen) {
            val_iv = (IV)ulen;
        }
        pos_val = (SSize_t)val_iv;
    }
    else {
        if (val_iv < 0) {
            val_iv += (IV)blen;
            if (val_iv < 0) val_iv = 0;
        }
        else if ((UV)val_iv > (UV)blen) {
            val_iv = (IV)blen;
        }
        pos_val = (SSize_t)val_iv;
    }

    mg = SvMAGICAL(target) ? mg_find(target, PERL_MAGIC_regex_global) : NULL;
    if (!mg) {
        sv_magic(target, NULL, PERL_MAGIC_regex_global, NULL, 0);
        mg = mg_find(target, PERL_MAGIC_regex_global);
        if (!mg) {
            return FALSE;
        }
    }
    mg->mg_len    = pos_val;
    mg->mg_flags &= ~MGf_BYTES;
    return TRUE;
}

SV *
jit_rx_capture_get(pTHX_ GV *gv, I32 paren, SV *scratch)
{
    if (paren >= 0) {
        PMOP *pm = PL_curpm;
        REGEXP *rx = pm ? PM_GETRE(pm) : NULL;
        if (!rx) {
            return &PL_sv_undef;
        }
        if ((U32)paren > RX_NPARENS(rx)) {
            return &PL_sv_undef;
        }
        if (RX_SUBBEG(rx) != NULL && RX_SUBOFFSET(rx) == 0
            && !(RX_EXTFLAGS(rx) & RXf_EVAL_SEEN)) {
            SSize_t s = RX_OFFSp(rx)[paren].start;
            SSize_t e = RX_OFFSp(rx)[paren].end;
            SV *res;
            if (s < 0 || e < s) {
                return &PL_sv_undef;
            }
            if (LIKELY(scratch != NULL)) {
                sv_setpvn(scratch, RX_SUBBEG(rx) + s, (STRLEN)(e - s));
                if (RX_MATCH_UTF8(rx)) {
                    SvUTF8_on(scratch);
                }
                else {
                    SvUTF8_off(scratch);
                }
                return scratch;
            }
            res = sv_2mortal(newSVpvn(RX_SUBBEG(rx) + s, (STRLEN)(e - s)));
            if (RX_MATCH_UTF8(rx)) {
                SvUTF8_on(res);
            }
            return res;
        }
    }
    if (gv && isGV_with_GP(gv)) {
        SV *sv = GvSV(gv);
        if (!sv) {
            return &PL_sv_undef;
        }
        mg_get(sv);
        if (!SvOK(sv)) {
            return &PL_sv_undef;
        }
        if (scratch != NULL) {
            sv_setsv_nomg(scratch, sv);
            return scratch;
        }
        return sv_mortalcopy(sv);
    }
    return &PL_sv_undef;
}

static bool
jit_join_append_scalar(pTHX_ SV *res, SV *sep_sv, bool *first_p,
                       U8 type, JitValue val)
{
    if (!*first_p) {
        sv_catsv_nomg(res, sep_sv);
    }
    else {
        *first_p = FALSE;
    }
    if (type == 1) { /* JT_I64 */
        char buf[32];
        int n = snprintf(buf, sizeof(buf), "%" IVdf, val.iv);
        if (n > 0) {
            sv_catpvn(res, buf, (STRLEN)n);
        }
    }
    else if (type == 2) { /* JT_F64 */
        SV *tmp = sv_2mortal(newSVnv(val.nv));
        sv_catsv_nomg(res, tmp);
    }
    else if (type == 3) { /* JT_BOOL */
        if (val.iv) {
            sv_catpvs(res, "1");
        }
    }
    else { /* JT_SV */
        SV *sv = val.sv;
        if (sv && SvOK(sv)) {
            sv_catsv_nomg(res, sv);
        }
    }
    return TRUE;
}

SV *
jit_sv_join(pTHX_ const JitAnonRuntime *rt, const JitValue *vals)
{
    U8 i;
    SV *sep_sv;
    SV *res;
    bool first = TRUE;
    bool warn_uninit = ckWARN(WARN_UNINITIALIZED) ? TRUE : FALSE;

    if (!rt || !vals || rt->nitems < 1 || rt->nitems > JIT_ANON_MAX_ITEMS) {
        return NULL;
    }
    /* Pre-validate separator and all elements before allocating so deopt is clean */
    for (i = 0; i < rt->nitems; i++) {
        U8 ty = rt->item_types[i];
        if (ty == 4) { /* JT_SV */
            SV *sv = vals[i].sv;
            if (!sv || SvGMAGICAL(sv) || SvAMAGIC(sv)) {
                return NULL;
            }
            if (!SvOK(sv) && warn_uninit) {
                return NULL;
            }
        }
        else if (ty == 5) { /* JT_AV */
            AV *av = (AV *)vals[i].sv;
            SSize_t k, fill;
            if (i == 0 || !av
                || (SvFLAGS(av) & JIT_AV_PLAIN_MASK) != JIT_AV_PLAIN_EXPECT) {
                return NULL;
            }
            fill = AvFILLp(av);
            for (k = 0; k <= fill; k++) {
                SV *el = AvARRAY(av)[k];
                if (!el || el == &PL_sv_undef) {
                    if (warn_uninit) return NULL;
                    continue;
                }
                if (SvGMAGICAL(el) || SvAMAGIC(el)) {
                    return NULL;
                }
                if (!SvOK(el) && warn_uninit) {
                    return NULL;
                }
            }
        }
        else if (ty != 1 && ty != 2 && ty != 3) {
            return NULL;
        }
    }

    if (rt->item_types[0] == 4) {
        sep_sv = vals[0].sv;
    }
    else if (rt->item_types[0] == 1) {
        sep_sv = rt->box_svs[0] ? rt->box_svs[0] : sv_2mortal(newSViv(vals[0].iv));
        if (rt->box_svs[0]) sv_setiv(sep_sv, vals[0].iv);
    }
    else if (rt->item_types[0] == 2) {
        sep_sv = rt->box_svs[0] ? rt->box_svs[0] : sv_2mortal(newSVnv(vals[0].nv));
        if (rt->box_svs[0]) sv_setnv(sep_sv, vals[0].nv);
    }
    else {
        sep_sv = vals[0].iv ? &PL_sv_yes : &PL_sv_no;
    }

    if (LIKELY(rt->targ_padix != 0 && PL_curpad != NULL)) {
        SV *t = PL_curpad[rt->targ_padix];
        if (LIKELY(t != NULL && !SvREADONLY(t) && !SvMAGICAL(t))) {
            sv_setpvs(t, "");
            res = t;
        }
        else {
            res = sv_2mortal(newSVpvs(""));
        }
    }
    else {
        res = sv_2mortal(newSVpvs(""));
    }
    for (i = 1; i < rt->nitems; i++) {
        U8 ty = rt->item_types[i];
        if (ty == 5) { /* JT_AV */
            AV *av = (AV *)vals[i].sv;
            SSize_t k, fill = AvFILLp(av);
            for (k = 0; k <= fill; k++) {
                JitValue ev;
                ev.sv = AvARRAY(av)[k] ? AvARRAY(av)[k] : &PL_sv_undef;
                (void)jit_join_append_scalar(aTHX_ res, sep_sv, &first, 4, ev);
            }
        }
        else if (ty == 2 && rt->box_svs[i]) {
            JitValue ev;
            sv_setnv(rt->box_svs[i], vals[i].nv);
            ev.sv = rt->box_svs[i];
            (void)jit_join_append_scalar(aTHX_ res, sep_sv, &first, 4, ev);
        }
        else {
            (void)jit_join_append_scalar(aTHX_ res, sep_sv, &first, ty, vals[i]);
        }
    }
    return res;
}

/* Verify that a sprintf format string uses only standard non-warning conversions
 * matching the exact argument count, so do_sprintf cannot warn or croak. */
static bool
jit_sprintf_fmt_safe(const char *p, STRLEN len, U8 n_fmt_args, U8 *out_is_num)
{
    const char *end = p + len;
    U8 needed = 0;
    while (p < end) {
        bool has_num_flag = FALSE;
        int wdigits = 0, pdigits = 0;
        char conv;
        if (*p++ != '%') {
            continue;
        }
        if (p >= end) {
            return FALSE;
        }
        if (*p == '%') {
            p++;
            continue;
        }
        /* Flags */
        while (p < end && (*p == ' ' || *p == '+' || *p == '-' || *p == '#' || *p == '0')) {
            if (*p != '-') {
                has_num_flag = TRUE;
            }
            p++;
        }
        /* Optional numeric width (cap at 4 digits to avoid huge allocs/OOM) */
        while (p < end && *p >= '0' && *p <= '9') {
            if (++wdigits > 4) return FALSE;
            p++;
        }
        /* Optional precision */
        if (p < end && *p == '.') {
            p++;
            while (p < end && *p >= '0' && *p <= '9') {
                if (++pdigits > 4) return FALSE;
                p++;
            }
        }
        if (p >= end || needed >= n_fmt_args) {
            return FALSE;
        }
        conv = *p++;
        switch (conv) {
        case 's':
            if (has_num_flag) return FALSE;
            out_is_num[needed] = 0;
            needed++;
            break;
        case 'd': case 'i': case 'u': case 'x': case 'X':
        case 'o': case 'b': case 'B': case 'f': case 'F': case 'e':
        case 'E': case 'g': case 'G':
            out_is_num[needed] = 1;
            needed++;
            break;
        case 'c':
            out_is_num[needed] = 2;
            needed++;
            break;
        default:
            return FALSE;
        }
    }
    return (needed == n_fmt_args) ? TRUE : FALSE;
}

SV *
jit_sv_sprintf(pTHX_ const JitAnonRuntime *rt, const JitValue *vals)
{
    SV *sargs[JIT_ANON_MAX_ITEMS];
    U8 is_num[JIT_ANON_MAX_ITEMS];
    U8 i;
    SV *fmt_sv, *res;
    const char *fpv;
    STRLEN flen = 0;
    bool warn_uninit = ckWARN(WARN_UNINITIALIZED) ? TRUE : FALSE;
    bool warn_num    = ckWARN(WARN_NUMERIC) ? TRUE : FALSE;

    if (!rt || !vals || rt->nitems < 1 || rt->nitems > JIT_ANON_MAX_ITEMS) {
        return NULL;
    }
    for (i = 0; i < rt->nitems; i++) {
        U8 ty = rt->item_types[i];
        if (ty == 4) { /* JT_SV */
            SV *sv = vals[i].sv;
            if (!sv || SvGMAGICAL(sv) || SvAMAGIC(sv)) {
                return NULL;
            }
            if (!SvOK(sv) && warn_uninit) {
                return NULL;
            }
            if (i == 0 && SvROK(sv)) {
                return NULL;
            }
        }
        else if (ty != 1 && ty != 2 && ty != 3) {
            return NULL;
        }
    }

    if (rt->item_types[0] == 4) {
        fmt_sv = vals[0].sv;
    }
    else if (rt->item_types[0] == 1) {
        fmt_sv = rt->box_svs[0] ? rt->box_svs[0] : sv_2mortal(newSViv(vals[0].iv));
        if (rt->box_svs[0]) sv_setiv(fmt_sv, vals[0].iv);
    }
    else if (rt->item_types[0] == 2) {
        fmt_sv = rt->box_svs[0] ? rt->box_svs[0] : sv_2mortal(newSVnv(vals[0].nv));
        if (rt->box_svs[0]) sv_setnv(fmt_sv, vals[0].nv);
    }
    else {
        fmt_sv = vals[0].iv ? &PL_sv_yes : &PL_sv_no;
    }

    fpv = SvOK(fmt_sv) ? SvPV_nomg_const(fmt_sv, flen) : "";

    /* Fast path for simple ASCII formats containing only literals + %s/%d/%u/%% */
    if (LIKELY(!SvUTF8(fmt_sv))) {
        bool fast_ok = TRUE;
        STRLEN est = flen;
        U8 ai = 1;
        STRLEN k;
        for (k = 0; k < flen; k++) {
            if (fpv[k] != '%') continue;
            if (k + 1 >= flen) { fast_ok = FALSE; break; }
            k++;
            if (fpv[k] == '%') continue;
            if (ai >= rt->nitems) { fast_ok = FALSE; break; }
            if (fpv[k] == 's') {
                U8 ty = rt->item_types[ai];
                if (ty == 4) {
                    SV *sv = vals[ai].sv;
                    if (!sv || SvROK(sv) || !SvPOK(sv) || SvUTF8(sv)) {
                        fast_ok = FALSE;
                        break;
                    }
                    est += SvCUR(sv);
                }
                else if (ty == 1) {
                    est += 24;
                }
                else {
                    fast_ok = FALSE;
                    break;
                }
                ai++;
            }
            else if (fpv[k] == 'd') {
                U8 ty = rt->item_types[ai];
                if (ty == 1) {
                    est += 24;
                }
                else if (ty == 4 && vals[ai].sv && !SvROK(vals[ai].sv)
                         && SvIOK(vals[ai].sv) && !SvIsUV(vals[ai].sv)) {
                    est += 24;
                }
                else {
                    fast_ok = FALSE;
                    break;
                }
                ai++;
            }
            else if (fpv[k] == 'u') {
                U8 ty = rt->item_types[ai];
                if (ty == 1 && vals[ai].iv >= 0) {
                    est += 24;
                }
                else {
                    fast_ok = FALSE;
                    break;
                }
                ai++;
            }
            else {
                fast_ok = FALSE;
                break;
            }
        }
        if (LIKELY(fast_ok && ai == rt->nitems)) {
            char *out_buf, *op;
            if (LIKELY(rt->targ_padix != 0 && PL_curpad != NULL)) {
                SV *t = PL_curpad[rt->targ_padix];
                res = LIKELY(t != NULL && !SvREADONLY(t) && !SvMAGICAL(t))
                    ? t : sv_2mortal(newSV(0));
            }
            else {
                res = sv_2mortal(newSV(0));
            }
            if (UNLIKELY(SvROK(res))) {
                sv_setpvn(res, "", 0);
            }
            if (UNLIKELY(SvTYPE(res) < SVt_PV)) {
                SvUPGRADE(res, SVt_PV);
            }
            if (UNLIKELY(SvIsCOW(res))) {
                sv_force_normal_flags(res, 0);
            }
            out_buf = SvGROW(res, est + 1);
            op      = out_buf;
            ai      = 1;
            for (k = 0; k < flen; k++) {
                if (fpv[k] != '%') {
                    *op++ = fpv[k];
                    continue;
                }
                k++;
                if (fpv[k] == '%') {
                    *op++ = '%';
                    continue;
                }
                if (fpv[k] == 's') {
                    if (rt->item_types[ai] == 4) {
                        SV *sv = vals[ai].sv;
                        STRLEN sl = SvCUR(sv);
                        if (sl > 0) {
                            memcpy(op, SvPVX_const(sv), sl);
                            op += sl;
                        }
                    }
                    else {
                        IV v = vals[ai].iv;
                        UV u;
                        char tmp[24];
                        int tn = 0;
                        if (v < 0) {
                            *op++ = '-';
                            u = (UV)(-(v + 1)) + 1;
                        }
                        else {
                            u = (UV)v;
                        }
                        do {
                            tmp[tn++] = (char)('0' + (u % 10));
                            u /= 10;
                        } while (u > 0);
                        while (tn > 0) *op++ = tmp[--tn];
                    }
                    ai++;
                }
                else {
                    IV v = (rt->item_types[ai] == 1) ? vals[ai].iv : SvIVX(vals[ai].sv);
                    UV u;
                    char tmp[24];
                    int tn = 0;
                    if (fpv[k] == 'd' && v < 0) {
                        *op++ = '-';
                        u = (UV)(-(v + 1)) + 1;
                    }
                    else {
                        u = (UV)v;
                    }
                    do {
                        tmp[tn++] = (char)('0' + (u % 10));
                        u /= 10;
                    } while (u > 0);
                    while (tn > 0) *op++ = tmp[--tn];
                    ai++;
                }
            }
            *op = '\0';
            SvCUR_set(res, (STRLEN)(op - out_buf));
            SvPOK_only(res);
            SvUTF8_off(res);
            return res;
        }
    }

    if (!jit_sprintf_fmt_safe(fpv, flen, (U8)(rt->nitems - 1), is_num)) {
        return NULL;
    }

    /* Guard numeric/char format args against numeric/utf8 warnings */
    for (i = 1; i < rt->nitems; i++) {
        U8 kind = is_num[i - 1];
        if (kind == 0) continue;
        if (rt->item_types[i] == 4) {
            SV *sv = vals[i].sv;
            if (SvROK(sv)) return NULL;
            if (!SvIOK(sv) && !SvNOK(sv)
                && (!looks_like_number(sv) || kind == 2)
                && (warn_num || kind == 2)) {
                return NULL;
            }
            if (kind == 2) {
                IV cv = SvIV_nomg(sv);
                if (cv < 0 || cv > 0x10FFFF) return NULL;
            }
        }
        else if (kind == 2) {
            if (rt->item_types[i] == 2) return NULL;
            if (rt->item_types[i] == 1 && (vals[i].iv < 0 || vals[i].iv > 0x10FFFF)) {
                return NULL;
            }
        }
    }

    sargs[0] = fmt_sv;
    for (i = 1; i < rt->nitems; i++) {
        U8 ty = rt->item_types[i];
        if (ty == 4) {
            sargs[i] = vals[i].sv;
        }
        else if (ty == 1) {
            if (LIKELY(rt->box_svs[i] != NULL)) {
                sv_setiv(rt->box_svs[i], vals[i].iv);
                sargs[i] = rt->box_svs[i];
            }
            else {
                sargs[i] = sv_2mortal(newSViv(vals[i].iv));
            }
        }
        else if (ty == 2) {
            if (LIKELY(rt->box_svs[i] != NULL)) {
                sv_setnv(rt->box_svs[i], vals[i].nv);
                sargs[i] = rt->box_svs[i];
            }
            else {
                sargs[i] = sv_2mortal(newSVnv(vals[i].nv));
            }
        }
        else {
            sargs[i] = vals[i].iv ? &PL_sv_yes : &PL_sv_no;
        }
    }

    if (LIKELY(rt->targ_padix != 0 && PL_curpad != NULL)) {
        SV *t = PL_curpad[rt->targ_padix];
        if (LIKELY(t != NULL && !SvREADONLY(t) && !SvMAGICAL(t))) {
            res = t;
        }
        else {
            res = sv_2mortal(newSV(0));
        }
    }
    else {
        res = sv_2mortal(newSV(0));
    }

    do_sprintf(res, (SSize_t)rt->nitems, sargs);
    return res;
}

