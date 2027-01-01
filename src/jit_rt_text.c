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

