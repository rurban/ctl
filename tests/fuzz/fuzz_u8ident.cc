/* libFuzzer harness: u8id (ctl/u8ident.h) as specified in docs/u8ident.md.
   The verdict of libu8ident has no independent oracle. Asserted are:
   - a partial model: strict well-formedness (Unicode Table 3-7, no NUL), the
     ASCII identifiers [A-Za-z_][A-Za-z0-9_]* with single medials between, a
     shadow std::string per object, the set of contexts and the profile;
   - properties: valid <=> not empty <=> error >= 0, stored in NFC,
     re-checking a stored identifier is U8ID_EOK, a rejected modifier changes
     nothing, comparison by bytes, check and init agree.
   NFC is asked from libunistring, if u8string uses it.
   Deviations of libu8ident from the spec are skipped at the KNOWN_ macros.
   SPDX-License-Identifier: MIT */
#include "fuzz.h"
#include <map>
#include <set>
#include <string.h>
#include <string>
#include <string_view>

#include <ctl/u8ident.h>

#define NOBJ 3
#define MAX_BYTES 64   // no growth by append beyond
#define MAX_BIG 3000   // libu8ident's default maxlength is 1024
#define MAX_OPS 64

// --- KNOWN: deviations of libu8ident 0.6 from docs/u8ident.md. With 0 the
// harness asserts the spec there, and fails with tests/fuzz/regress/u8ident-<n>.

// KNOWN: u8ident-1. Contexts are a stack, not a set: u8ident_set_ctx (i) and
// u8ident_free_ctx (i) forget all contexts above i, u8id_set_ctx to one of
// them is false then. And u8ident_new_ctx reuses their ids without clearing
// the remembered scripts: the new context is not fresh.
// Likewise u8ident_init, so u8id_set_profile, only clears the default
// context: the others keep their scripts for the next u8ident_new_ctx.
// Skipped by freeing the contexts above i first, from the top.
#ifndef KNOWN_CTX_STACK
#define KNOWN_CTX_STACK 1
#endif
// KNOWN: u8ident-2. With 5 or more contexts they are on the heap, and leak:
// u8ident_free (u8ident_init, so u8id_set_profile) does not free them, and
// the next 5th u8ident_new_ctx after falling below 5 allocates anew.
// Skipped by never creating a context with an id above 4.
#ifndef KNOWN_CTX_HEAP
#define KNOWN_CTX_HEAP 1
#endif
// KNOWN: u8ident-3. More than 4 nonspacing marks in the whole identifier
// are U8ID_ERR_COMBINE, not only more than 4 in a row (TR39 5.4): seq_mn is
// not reset by a base character. "e" U+0301 is valid, 5 times "e" U+0301 is
// rejected, 5 times U+00E9 is valid.
#ifndef KNOWN_MARKS_TOTAL
#define KNOWN_MARKS_TOTAL 1
#endif
// u8ident-5: the medials at the start and in a row. u8ident rejects them itself.
// KNOWN: u8ident-8, u8ident-9, u8ident-12. The characters and marks are
// checked before the normalization, so the stored identifier need not be
// valid itself, and canonically equivalent strings are not judged alike:
// "y" U+0307 is U8ID_EOK_NORM and stored as U+1E8F, which is not Allowed:
// U8ID_ERR_XID. "e" U+0301 U+0307 U+0301 is stored as U+00E9 U+0307 U+0301,
// an acute on a base which has one: U8ID_ERR_COMBINE.
// "a" U+0E48 U+030A is U8ID_ERR_COMBINE, its NFC form U+00E5 U+0E48 and
// "a" U+030A U+0E48 are valid.
#ifndef KNOWN_CHECK_BEFORE_NFC
#define KNOWN_CHECK_BEFORE_NFC 1
#endif
// KNOWN: u8ident-10. The allowed mixes of scripts depend on the order: Han
// is accepted behind Latin and one other script. "a" U+0622 U+4E2D, Latin
// Arabic Han, is U8ID_EOK, U+0622 U+4E2D "a" is U8ID_ERR_SCRIPTS. So after
// "a" the Arabic and Han U+0622 U+4E2D is accepted in that context, but
// not in a fresh one.
// libu8ident_c, u8ident-13: Latin behind Greek is accepted, Greek behind
// Latin is U8ID_ERR_CONFUS. After U+03BF and "a" the mixed "a" U+03BF is
// accepted in that context, alone it is U8ID_ERR_CONFUS.
// Skipped for the identifiers which were not accepted in a fresh context.
#ifndef KNOWN_SCRIPTS_ORDER
#define KNOWN_SCRIPTS_ORDER 1
#endif
// KNOWN: u8ident-11. A combining mark with a script of its own is accepted
// as first character by the full library: the Thai U+0E48 and U+0E34, the
// Devanagari U+093F and U+094D alone are U8ID_EOK. The marks of the script
// Inherited, as U+0301, are U8ID_ERR_COMBINE there.
#ifndef KNOWN_MARK_START
#define KNOWN_MARK_START 1
#endif
// KNOWN: u8ident-7, u8ident-14. The scripts of a rejected identifier are
// remembered too, up to the character which is rejected: after the Greek
// and Latin U+03BF U+00FC (U8ID_ERR_SCRIPTS), or after U+0430 " "
// (U8ID_ERR_XID), "a" is U8ID_ERR_SCRIPTS in that context.
// Skipped by expecting nothing of ASCII identifiers after that.
#ifndef KNOWN_REJECTED_REMEMBERED
#define KNOWN_REJECTED_REMEMBERED 1
#endif
// libu8ident_c has the others only: u8ident-1, 2, 13 and 14
#ifdef CTL_U8ID_LIBU8IDENT_C
#undef KNOWN_MARKS_TOTAL
#undef KNOWN_CHECK_BEFORE_NFC
#undef KNOWN_MARK_START
#define KNOWN_MARKS_TOTAL 0
#define KNOWN_CHECK_BEFORE_NFC 0
#define KNOWN_MARK_START 0
#endif

// a failure of the backend or of the header: with the string involved
#define U8ID_ASSERT(cond, str)                                                                                         \
    do                                                                                                                 \
    {                                                                                                                  \
        if (!(cond))                                                                                                   \
        {                                                                                                              \
            const std::string_view sv_ = str;                                                                          \
            fprintf(stderr, "%s:%d: mismatch: %s\n  backend %s, profile %d, context %u\n  %zu bytes:", __FILE__,       \
                    __LINE__, #cond, CTL_U8ID_BACKEND, profile, (unsigned)cur, sv_.size());                            \
            for (size_t i_ = 0; i_ < sv_.size(); i_++)                                                                   \
                fprintf(stderr, " %02X", (unsigned)(unsigned char)sv_[i_]);                                            \
            fprintf(stderr, "\n");                                                                                     \
            abort();                                                                                                   \
        }                                                                                                              \
    } while (0)

// --- the model

// Well-Formed UTF-8 Byte Sequences, Unicode Table 3-7. Without U+0000.
struct row
{
    unsigned char lo, hi;   // first byte
    unsigned char lo2, hi2; // second byte
    unsigned char tail;     // number of trailing bytes
};
static const row table37[] = {
    {0x01, 0x7F, 0, 0, 0},       {0xC2, 0xDF, 0x80, 0xBF, 1}, {0xE0, 0xE0, 0xA0, 0xBF, 2},
    {0xE1, 0xEC, 0x80, 0xBF, 2}, {0xED, 0xED, 0x80, 0x9F, 2}, {0xEE, 0xEF, 0x80, 0xBF, 2},
    {0xF0, 0xF0, 0x90, 0xBF, 3}, {0xF1, 0xF3, 0x80, 0xBF, 3}, {0xF4, 0xF4, 0x80, 0x8F, 3},
};

// Strict decoder: false if ill-formed, the code points up to there.
static bool decode(std::string_view s, std::u32string *out)
{
    for (size_t i = 0; i < s.size();)
    {
        const unsigned char b = (unsigned char)s[i];
        const row *r = nullptr;
        for (const row &t : table37)
            if (b >= t.lo && b <= t.hi)
                r = &t;
        if (!r || i + r->tail >= s.size())
            return false;
        static const unsigned char mask[] = {0x7F, 0x1F, 0x0F, 0x07};
        char32_t cp = b & mask[r->tail];
        for (size_t k = 1; k <= r->tail; k++)
        {
            const unsigned char c = (unsigned char)s[i + k];
            if (k == 1 ? (c < r->lo2 || c > r->hi2) : (c < 0x80 || c > 0xBF))
                return false;
            cp = (cp << 6) | (c & 0x3F);
        }
        out->push_back(cp);
        i += 1 + r->tail;
    }
    return true;
}

static size_t u8len(char32_t c)
{
    return c <= 0x7F ? 1 : c <= 0x7FF ? 2 : c <= 0xFFFF ? 3 : 4;
}

// Also encodes surrogates (ill-formed) and U+0000.
static void enc(std::string &out, char32_t c)
{
    const size_t n = u8len(c);
    static const unsigned char lead[] = {0, 0, 0xC0, 0xE0, 0xF0};
    if (n == 1)
    {
        out.push_back((char)c);
        return;
    }
    out.push_back((char)(lead[n] | (c >> (6 * (n - 1)))));
    for (size_t k = n - 1; k-- > 0;)
        out.push_back((char)(0x80 | ((c >> (6 * k)) & 0x3F)));
}

static bool is_ascii(std::string_view s)
{
    for (char c : s)
        if ((unsigned char)c >= 0x80)
            return false;
    return true;
}

// The medial characters ' - . : and U+00B7 are valid between two others only:
// <Start> <Continue>* (<Medial> <Continue>+)*
static bool is_medial(char32_t c)
{
    return c == '\'' || c == '-' || c == '.' || c == ':' || c == 0xB7;
}
static bool medial_misplaced(const std::u32string &cps)
{
    bool after = true;
    for (const char32_t c : cps)
    {
        if (is_medial(c) && after)
            return true;
        after = is_medial(c);
    }
    return after;
}

// [A-Za-z_][A-Za-z0-9_]*(['.:-][A-Za-z0-9_]+)*
static bool ascii_ident(std::string_view s)
{
    bool after = true;
    for (size_t i = 0; i < s.size(); i++)
    {
        const char c = s[i];
        const bool letter = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c == '_';
        const bool medial = is_medial((unsigned char)c);
        if (medial ? after : !letter && !(i > 0 && c >= '0' && c <= '9'))
            return false;
        after = medial;
    }
    return !after;
}

// the combining marks (Mn, Mc) of interesting[]
static bool is_mark(char32_t c)
{
    static const char32_t marks[] = {0x300, 0x301, 0x306, 0x307, 0x308,  0x30A,  0x323,  0x340,
                                     0x64E, 0x653, 0x93F, 0x94D, 0xE34,  0xE48,  0x3099};
    for (char32_t m : marks)
        if (c == m)
            return true;
    return false;
}

struct shadow
{
    std::string bytes;
    int error;
    int profile; // it was checked with
    bool fresh;  // in a context without remembered scripts
};

static u8id obj[NOBJ];
static shadow sh[NOBJ];
static int profile;
static std::set<u8id_ctx_t> live; // 0 is the default context, always there
static u8id_ctx_t cur;
// contexts which accepted an identifier with other characters than ASCII:
// their scripts may forbid Latin
static std::set<u8id_ctx_t> mixed;
// contexts which remember any script
static std::set<u8id_ctx_t> used;

static bool same_profile(int p)
{
#ifdef CTL_U8ID_LIBU8IDENT_C
    (void)p;
    return true; // 4 and 8 are the same
#else
    return p == profile;
#endif
}

// What the spec alone says about a check of s.
enum expect
{
    ANY,
    ENCODING,     // empty, ill-formed or with NUL: U8ID_ERR_ENCODING
    ASCII_VALID,   // U8ID_EOK
    ASCII_INVALID, // U8ID_ERR_XID
    MARK_FIRST,    // invalid: a combining mark without a base
    MEDIAL         // U8ID_ERR_XID: a medial at the start, the end or after another
};

static expect expected(std::string_view s, bool in_mixed)
{
    std::u32string cps;
    if (s.empty() || !decode(s, &cps))
        return ENCODING;
    if (medial_misplaced(cps))
        return MEDIAL;
    if (!is_ascii(s))
    {
#ifndef CTL_U8ID_LIBU8IDENT_C
        if (profile != 4)
            return ANY;
#if KNOWN_MARK_START
        if (cps[0] >= 0x900 && cps[0] < 0xE80)
            return ANY;
#endif
#endif
        return is_mark(cps[0]) ? MARK_FIRST : ANY;
    }
    if (!ascii_ident(s))
    {
#ifndef CTL_U8ID_LIBU8IDENT_C
        if (profile != 4) // the spec is about profile 4. 1 allows $
            return ANY;
#endif
        return ASCII_INVALID;
    }
    return in_mixed ? ANY : ASCII_VALID;
}

static void agree(std::string_view in, expect e, bool accepted)
{
    if (e == ENCODING || e == ASCII_INVALID || e == MARK_FIRST || e == MEDIAL)
        U8ID_ASSERT(!accepted, in);
    if (e == ASCII_VALID)
        U8ID_ASSERT(accepted, in);
}

// the result of a check
static void agree_error(std::string_view in, expect e, int err, bool in_mixed)
{
    U8ID_ASSERT(err >= U8ID_ERR_CONFUS && err <= U8ID_EOK_NORM, in);
#ifdef CTL_U8ID_LIBU8IDENT_C
    U8ID_ASSERT(err != U8ID_EOK_NORM, in); // does not normalize
#else
    U8ID_ASSERT(err != U8ID_ERR_CONFUS, in);
#endif
    agree(in, e, err >= 0);
    U8ID_ASSERT((e == ENCODING) == (err == U8ID_ERR_ENCODING), in);
    if (e == ASCII_VALID)
        U8ID_ASSERT(err == U8ID_EOK, in);
    if (e == ASCII_INVALID && !in_mixed)
        U8ID_ASSERT(err == U8ID_ERR_XID, in);
    if (e == MEDIAL)
        U8ID_ASSERT(err == U8ID_ERR_XID, in);
    FUZZ_ASSERT(u8id_error_str((enum u8id_errors)err)[0] != 'u'); // not unknown
}

// the current context remembers the scripts of an accepted identifier
static void remember(std::string_view in, bool accepted)
{
#if KNOWN_REJECTED_REMEMBERED
    std::u32string cps;
    accepted = decode(in, &cps);
#endif
    if (!accepted)
        return;
    used.insert(cur);
    if (!is_ascii(in))
        mixed.insert(cur);
}

#ifdef CTL_U8STR_UNISTRING
static std::string nfc(std::string_view s)
{
    u8str x = u8str_init_n(s.data(), s.size());
    u8str n = u8str_normalized(&x, U8STR_NFC);
    const std::string result((const char *)n.vector, n.size);
    u8str_free(&x);
    u8str_free(&n);
    return result;
}
#endif

// the stored bytes of the identifier accepted from in
static void agree_stored(std::string_view in, int err, std::string_view stored)
{
    U8ID_ASSERT(err == U8ID_EOK || err == U8ID_EOK_NORM, in);
    U8ID_ASSERT(!stored.empty(), in);
    U8ID_ASSERT((err == U8ID_EOK) == (stored == in), in);
#ifdef CTL_U8STR_UNISTRING
    U8ID_ASSERT(stored == nfc(in), in);
#endif
}

// --- contexts

static u8id_ctx_t top(void)
{
    return *live.rbegin();
}

static u8id_ctx_t max_ctx(void)
{
#if KNOWN_CTX_HEAP
    return 4;
#else
    return 12;
#endif
}

static void reset_ctxs(void)
{
    live.clear();
    live.insert(0);
    mixed.clear();
    used.clear();
    cur = 0;
}

#if KNOWN_CTX_STACK
static void drop_above(u8id_ctx_t id)
{
    while (top() > id)
    {
        const u8id_ctx_t c = top();
        FUZZ_ASSERT(u8id_free_ctx(c));
        live.erase(c);
        mixed.erase(c);
        used.erase(c);
    }
}
#endif

static u8id_ctx_t new_ctx(void)
{
    const u8id_ctx_t c = u8id_new_ctx();
    FUZZ_ASSERT(!live.count(c));
#if KNOWN_CTX_HEAP
    FUZZ_ASSERT(c <= max_ctx());
#endif
    return c;
}

// a fresh context for one check, the current one stays
static u8id_ctx_t fresh_begin(void)
{
#if KNOWN_CTX_STACK
    drop_above(cur);
#endif
    return new_ctx();
}

static void fresh_end(u8id_ctx_t c)
{
    FUZZ_ASSERT(u8id_free_ctx(c));
    FUZZ_ASSERT(!u8id_set_ctx(c));
    FUZZ_ASSERT(u8id_set_ctx(cur));
}

static enum u8id_errors fresh_check(const char *s)
{
    const u8id_ctx_t c = fresh_begin();
    const enum u8id_errors err = u8id_check(s);
    fresh_end(c);
    return err;
}

// --- checks

static int sign(int x)
{
    return (x > 0) - (x < 0);
}

static std::string bytes(u8id *x)
{
    return std::string(u8id_c_str(x), u8id_size(x));
}

static void check(u8id *x, const shadow &s)
{
    const size_t size = u8id_size(x);
    const int err = u8id_error(x);
    const bool valid = u8id_valid(x);
    const char *c_str = u8id_c_str(x);
    std::u32string cps;

    FUZZ_ASSERT(err == s.error);
    FUZZ_ASSERT(size == s.bytes.size() && memcmp(c_str, s.bytes.data(), size) == 0);
    FUZZ_ASSERT(valid == (err >= 0));
    FUZZ_ASSERT(valid == !u8id_empty(x));
    FUZZ_ASSERT(valid == (size != 0));
    FUZZ_ASSERT(err >= U8ID_ERR_CONFUS && err <= U8ID_EOK_NORM);
    FUZZ_ASSERT(u8id_normalized(x) == (err == U8ID_EOK_NORM));
#ifdef CTL_U8ID_LIBU8IDENT_C
    FUZZ_ASSERT(!u8id_normalized(x));
#endif
    FUZZ_ASSERT(c_str[size] == 0 && strlen(c_str) == size);
    FUZZ_ASSERT((const char *)u8id_data(x) == c_str);
    FUZZ_ASSERT((const char *)u8id_str(x)->vector == c_str && u8id_str(x)->size == size);
    FUZZ_ASSERT(decode(s.bytes, &cps));
    FUZZ_ASSERT(u8id_length(x) == cps.size());

    size_t k = 0, pos = 0;
    u8id_it it = u8id_begin(x);
    for (; !u8str_it_done(&it); u8str_it_next(&it))
    {
        FUZZ_ASSERT(k < cps.size());
        FUZZ_ASSERT(u8str_it_cp(&it) == cps[k]);
        FUZZ_ASSERT(u8str_it_index(&it) == pos);
        FUZZ_ASSERT(u8id_at(x, pos) == cps[k]);
        pos += u8len(cps[k++]);
    }
    FUZZ_ASSERT(k == cps.size() && pos == size);
    it = u8id_end(x);
    FUZZ_ASSERT(u8str_it_done(&it));
    FUZZ_ASSERT(u8str_it_index(&it) == size);
    while (k > 0)
    {
        u8str_it_prev(&it);
        pos -= u8len(cps[--k]);
        FUZZ_ASSERT(!u8str_it_done(&it));
        FUZZ_ASSERT(u8str_it_cp(&it) == cps[k]);
        FUZZ_ASSERT(u8str_it_index(&it) == pos);
    }
    FUZZ_ASSERT(pos == 0);

    u8id c = u8id_copy(x);
    FUZZ_ASSERT(bytes(&c) == s.bytes && u8id_error(&c) == err);
    FUZZ_ASSERT(u8id_c_str(&c) != c_str);
    FUZZ_ASSERT(u8id_equal(x, &c) && u8id_equal(&c, x));
    FUZZ_ASSERT(u8id_key_compare(x, &c) == 0);
    FUZZ_ASSERT(u8id_compare(x, u8id_c_str(&c)) == 0);
    FUZZ_ASSERT(u8id_hash(x) == u8id_hash(&c));
    u8id_free(&c);
    if (!valid)
        return;

    FUZZ_ASSERT(u8id_front(x) == cps.front());
    FUZZ_ASSERT(u8id_back(x) == cps.back());
#ifdef CTL_U8STR_UNISTRING
    u8str n = u8str_init(c_str);
    U8ID_ASSERT(u8str_is_normalized(&n, U8STR_NFC), s.bytes);
    u8str_free(&n);
#endif
    // checking it again changes nothing
    if (same_profile(s.profile))
    {
        const enum u8id_errors again = fresh_check(c_str);
        bool same = again == U8ID_EOK;
#if KNOWN_SCRIPTS_ORDER
        same |= again == U8ID_ERR_SCRIPTS && !s.fresh;
#ifdef CTL_U8ID_LIBU8IDENT_C
        same |= again == U8ID_ERR_CONFUS && !s.fresh;
#endif
#endif
#if KNOWN_CHECK_BEFORE_NFC
        same |= (again == U8ID_ERR_XID || again == U8ID_ERR_COMBINE) && err == U8ID_EOK_NORM;
#endif
        U8ID_ASSERT(same, s.bytes);
    }
    FUZZ_ASSERT(bytes(x) == s.bytes);
}

// --- the fuzz input

static const char32_t interesting[] = {
    'a',    'b',    'e',    'i',    'o',    'p',    'y',    'A',     'Z',     'z',     '0',     '9',    '_',
    ' ',    '$',    0xAA,   0xC5,   0xDF,   0xE9,   0xF1,   0xFC,    0x300,   0x301,   0x307,   0x308,  0x30A,
    0x323,  0x306,  0x340,  0x430,  0x431,  0x435,  0x438,  0x439,   0x440,   0x3B1,   0x3B2,   0x3BF,  0x3C9,
    0x3AC,  0x4E2D, 0x6587, 0x65E5, 0x3042, 0x304B, 0x304C, 0x3099,  0x30AB,  0x30FC,  0x3105,  0xAC00, 0xAC01,
    0xD55C, 0x1100, 0x1161, 0x11A8, 0xE01,  0xE33,  0xE34,  0xE48,   0x627,   0x628,   0x622,   0x64E,  0x653,
    0x5D0,  0x915,  0x93F,  0x94D,  0x561,  0x10D0, 0x200C, 0x200D,  0x212B,  0x2126,  0x1E9B,  0xFFFD, 0x10400,
    0x1D400, 0x20000, 0x1F600,
};

static char32_t codepoint(fuzz_in *in)
{
    const uint8_t h = fuzz_u8(in);
    if (h < 224)
        return interesting[h % (sizeof interesting / sizeof *interesting)];
    const uint32_t v = fuzz_u16(in) | (uint32_t)fuzz_u8(in) << 16;
    return v % 0x110000; // also a surrogate, or 0
}

// Raw bytes, so mostly ill-formed and with NULs, ASCII, or code points.
static std::string text(fuzz_in *in)
{
    static const char ascii[] = "abcxyzAZ_019 $-.:'";
    const uint8_t h = fuzz_u8(in);
    size_t len = (h >> 3) % 13;
    std::string s;
    switch (h & 7)
    {
    case 0:
        while (len--)
            s.push_back((char)fuzz_u8(in));
        break;
    case 1:
    case 2:
        while (len--)
            s.push_back(ascii[fuzz_u8(in) % (sizeof ascii - 1)]);
        break;
    default:
        while (len--)
            enc(s, codepoint(in));
    }
    return s;
}

// up to MAX_BIG bytes
static std::string big(fuzz_in *in)
{
    std::string s(fuzz_u16(in) % 1100, (char)('a' + fuzz_u8(in) % 26));
    const std::string unit = text(in);
    size_t n = fuzz_u16(in) % 600;
    while (n-- && s.size() + unit.size() <= MAX_BIG)
        s += unit;
    return s;
}

// --- operations

// of exactly these bytes: what is behind them is not read (u8ident-6)
static u8id init_n(const std::string &t)
{
    const std::string guarded = t + '\xB0';
    return u8id_init_n(guarded.data(), t.size());
}

// obj[o] was constructed from in
static void constructed(int o, std::string_view in)
{
    u8id *x = &obj[o];
    const int err = u8id_error(x);
    const bool in_mixed = mixed.count(cur);
    const bool fresh = !used.count(cur);
    agree_error(in, expected(in, in_mixed), err, in_mixed);
    FUZZ_ASSERT(u8id_valid(x) == (err >= 0));
    const std::string stored = bytes(x);
    if (err >= 0)
        agree_stored(in, err, stored);
    else
        FUZZ_ASSERT(stored.empty());
    remember(in, err >= 0);
    sh[o] = {stored, err, profile, fresh};
}

// a modifier of obj[o] returned accepted for the whole new value in
static void modified(int o, std::string_view in, bool accepted)
{
    u8id *x = &obj[o];
    const bool fresh = !used.count(cur);
    agree(in, expected(in, mixed.count(cur)), accepted);
    remember(in, accepted);
    if (!accepted) // unchanged, the checks tell
        return;
    const int err = u8id_error(x);
    FUZZ_ASSERT(u8id_valid(x) && err >= 0);
    const std::string stored = bytes(x);
    agree_stored(in, err, stored);
    sh[o] = {stored, err, profile, fresh};
}

static void do_append(int o, const std::string &arg)
{
    const std::string whole = sh[o].bytes + arg;
    if (whole.size() > (sh[o].bytes.size() > MAX_BYTES ? MAX_BIG : MAX_BYTES))
        return;
    const bool accepted = u8id_append(&obj[o], arg.c_str());
    if (arg.empty())
        FUZZ_ASSERT(accepted == (sh[o].error >= 0)); // nothing to check
    else
        modified(o, whole, accepted);
}

// u8id_check and u8id_init of the same string in fresh contexts
static void do_agree(const std::string &s, unsigned times)
{
    const expect e = expected(s, false);
    const enum u8id_errors e1 = fresh_check(s.c_str());
    agree_error(s, e, e1, false);
    U8ID_ASSERT(fresh_check(s.c_str()) == e1, s);

    const u8id_ctx_t c = fresh_begin();
    u8id x = u8id_init(s.c_str());
    fresh_end(c);
    const enum u8id_errors e2 = u8id_error(&x);
    U8ID_ASSERT(u8id_valid(&x) == (e1 >= 0), s);
    // U8ID_EOK_NORM without another form is U8ID_EOK
    U8ID_ASSERT(e2 == e1 || (e1 == U8ID_EOK_NORM && e2 == U8ID_EOK), s);
    if (e2 >= 0)
        agree_stored(s, e2, bytes(&x));
    u8id_free(&x);

    // A valid identifier some times is one: every character and mark of it
    // is as valid as the first time.
    if (e1 >= 0 && times > 1)
    {
        std::string r;
        for (unsigned i = 0; i < times; i++)
            r += s;
        const enum u8id_errors e3 = fresh_check(r.c_str());
#if KNOWN_MARKS_TOTAL
        if (e3 != U8ID_ERR_COMBINE)
#endif
#if KNOWN_SCRIPTS_ORDER
        if (e3 != U8ID_ERR_SCRIPTS) // U+30FC and Cyrillic, but not Cyrillic and U+30FC
#endif
            U8ID_ASSERT(e3 >= 0, r);
    }

#if defined CTL_U8STR_UNISTRING && !KNOWN_CHECK_BEFORE_NFC
    // The NFC form of a string is the same identifier. Only a character
    // which is not allowed may be rejected in one of them.
    if (e != ENCODING)
    {
        const std::string n = nfc(s);
        if (n != s && fresh_check(n.c_str()) >= 0)
            U8ID_ASSERT(e1 >= 0 || e1 == U8ID_ERR_XID, s);
    }
#endif
}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    // all state of libu8ident is global
    FUZZ_ASSERT(u8id_set_profile(4));
    profile = 4;
    reset_ctxs();
    for (int i = 0; i < NOBJ; i++)
    {
        obj[i] = u8id_init("");
        constructed(i, "");
    }

    for (int ops = 0; fuzz_more(&in) && ops < MAX_OPS; ops++)
    {
        const unsigned op = fuzz_op(&in, 26);
        const uint8_t sel = fuzz_u8(&in);
        const int o = sel % NOBJ;
        const int p = (sel / NOBJ) % NOBJ;
        u8id *x = &obj[o];
        switch (op)
        {
        case 0:
        case 1: {
            const std::string t = text(&in);
            u8id_free(x);
            *x = init_n(t);
            constructed(o, t);
            break;
        }
        case 2:
        case 3: {
            const std::string t = text(&in);
            u8id_free(x);
            *x = u8id_init(t.c_str());
            constructed(o, t.c_str());
            break;
        }
        case 4: { // long
            const std::string t = big(&in);
            u8id_free(x);
            *x = init_n(t);
            constructed(o, t);
            break;
        }
        case 5:
        case 6: {
            const std::string t = text(&in);
            const std::string_view s = t.c_str();
            const bool in_mixed = mixed.count(cur);
            const enum u8id_errors err = u8id_check(t.c_str());
            agree_error(s, expected(s, in_mixed), err, in_mixed);
            remember(s, err >= 0);
            break;
        }
        case 7:
        case 8: {
            const std::string t = sel & 64 ? big(&in) : text(&in);
            modified(o, t.c_str(), u8id_assign(x, t.c_str()));
            break;
        }
        case 9: // its own bytes
            modified(o, sh[o].bytes, u8id_assign(x, u8id_c_str(x)));
            break;
        case 10:
        case 11:
        case 12: {
            const std::string t = text(&in);
            do_append(o, t.c_str());
            break;
        }
        case 13: { // its own bytes, also from inside a character
            const size_t from = fuzz_index(&in, sh[o].bytes.size() + 1);
            if (sh[o].bytes.size() * 2 - from > MAX_BYTES)
                break;
            const std::string arg = sh[o].bytes.substr(from);
            const std::string whole = sh[o].bytes + arg;
            const bool accepted = u8id_append(x, u8id_c_str(x) + from);
            if (arg.empty())
                FUZZ_ASSERT(accepted == (sh[o].error >= 0));
            else
                modified(o, whole, accepted);
            break;
        }
        case 14: { // without checking again
            u8id c = u8id_copy(x);
            u8id_free(&obj[p]);
            obj[p] = c;
            sh[p] = sh[o];
            break;
        }
        case 15:
            u8id_swap(x, &obj[p]);
            if (o != p)
                std::swap(sh[o], sh[p]);
            break;
        case 16:
            u8id_clear(x);
            FUZZ_ASSERT(u8id_error(x) == U8ID_ERR_ENCODING);
            sh[o] = {"", U8ID_ERR_ENCODING, profile, true};
            break;
        case 17: {
            if (top() + 1 >= max_ctx()) // one more for the fresh checks
                break;
#if KNOWN_CTX_STACK
            drop_above(cur);
#endif
            cur = new_ctx();
            FUZZ_ASSERT(cur != 0);
            live.insert(cur);
            break;
        }
        case 18: {
            const u8id_ctx_t id = sel % 16;
            const bool known = live.count(id);
#if KNOWN_CTX_STACK
            if (known)
                drop_above(id);
#endif
            FUZZ_ASSERT(u8id_set_ctx(id) == known);
            if (known)
                cur = id;
            else
                FUZZ_ASSERT(u8id_set_ctx(cur));
            break;
        }
        case 19: {
            const u8id_ctx_t id = sel % 16;
            const bool known = live.count(id);
#if KNOWN_CTX_STACK
            if (known)
                drop_above(id);
#endif
            FUZZ_ASSERT(u8id_free_ctx(id) == known);
            if (known)
            {
                mixed.erase(id);
                used.erase(id);
                if (id != 0) // deleting the default context resets it
                    live.erase(id);
                if (!live.count(cur))
                    cur = top();
            }
            FUZZ_ASSERT(u8id_set_ctx(cur));
            break;
        }
        case 20: {
            const int n = sel % 11;
#ifdef CTL_U8ID_LIBU8IDENT_C
            const bool has = n == 4 || n == 8;
#else
            const bool has = n >= 1 && n <= 8;
#endif
            const bool ok = has && !(sel & 128 && n);
#if KNOWN_CTX_STACK
            if (ok)
                drop_above(0);
#endif
            FUZZ_ASSERT(u8id_set_profile(sel & 128 ? -n : n) == ok);
            if (ok)
            {
                profile = n;
                reset_ctxs(); // deleted
                FUZZ_ASSERT(!u8id_set_ctx(1));
            }
            else
                FUZZ_ASSERT(u8id_set_ctx(cur)); // no change
            break;
        }
        case 21: {
            const int kc = u8id_key_compare(x, &obj[p]);
            const int order = sign(sh[o].bytes.compare(sh[p].bytes));
            FUZZ_ASSERT(sign(kc) == order);
            FUZZ_ASSERT(sign(u8id_key_compare(&obj[p], x)) == -order);
            FUZZ_ASSERT(!!u8id_equal(x, &obj[p]) == (order == 0));
            FUZZ_ASSERT(sign(u8id_compare(x, u8id_c_str(&obj[p]))) == order);
            if (order == 0)
                FUZZ_ASSERT(u8id_hash(x) == u8id_hash(&obj[p]));
            break;
        }
        case 22: {
            const std::string t = text(&in);
            FUZZ_ASSERT(sign(u8id_compare(x, t.c_str())) == sign(sh[o].bytes.compare(t.c_str())));
            break;
        }
        case 23:
        case 24:
        case 25: {
            const std::string t = text(&in);
            do_agree(t.c_str(), sel % 8);
            break;
        }
        }
        for (int i = 0; i < NOBJ; i++)
            check(&obj[i], sh[i]);
    }
    for (int i = 0; i < NOBJ; i++)
        u8id_free(&obj[i]);
#if KNOWN_CTX_STACK
    drop_above(0); // u8id_set_profile of the next run does not
#endif
    return 0;
}
