/* libFuzzer harness: u8str (ctl/u8string.h) against a model, as specified in
   docs/u8string.md. The model is a std::u32string of code points, with its
   own UTF-8 encoder, strict decoder (Unicode Table 3-7) and U+FFFD repair of
   maximal subparts. std::u8string is not the reference.
   Normalization has no oracle: the two backends have different Unicode
   versions. So only properties are asserted (idempotence, canonical
   equivalence, well-formedness).
   SPDX-License-Identifier: MIT */
#include "fuzz.h"
#include <algorithm>
#include <string.h>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

#include <ctl/u8string.h>

typedef std::u32string model;

#define MAX_BYTES 96 // no growth beyond

// --- the model

static char32_t scalar(char32_t c)
{
    const bool surrogate = c >= 0xD800 && c <= 0xDFFF;
    return c == 0 || surrogate || c > 0x10FFFF ? 0xFFFD : c;
}

static size_t u8len(char32_t c)
{
    return c <= 0x7F ? 1 : c <= 0x7FF ? 2 : c <= 0xFFFF ? 3 : 4;
}

// Also encodes non-scalars up to 21 bits (ill-formed), above as the byte FF.
static void enc(std::string &out, char32_t c)
{
    if (c > 0x1FFFFF)
    {
        out.push_back((char)0xFF);
        return;
    }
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

static std::string encode(const model &m)
{
    std::string out;
    for (char32_t c : m)
        enc(out, c);
    return out;
}

// the byte offset of the code point with index k
static size_t off(const model &m, size_t k)
{
    size_t pos = 0;
    for (size_t i = 0; i < k; i++)
        pos += u8len(m[i]);
    return pos;
}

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

// Strict decoder. Each maximal subpart of an ill-formed subsequence is one
// U+FFFD, and *wellformed is cleared.
static model decode(std::string_view s, bool *wellformed)
{
    model m;
    *wellformed = true;
    for (size_t i = 0; i < s.size();)
    {
        const unsigned char b = (unsigned char)s[i];
        const row *r = nullptr;
        for (const row &t : table37)
            if (b >= t.lo && b <= t.hi)
                r = &t;
        if (!r)
        {
            m.push_back(0xFFFD);
            *wellformed = false;
            i++;
            continue;
        }
        static const unsigned char mask[] = {0x7F, 0x1F, 0x0F, 0x07};
        char32_t cp = b & mask[r->tail];
        size_t k = 1;
        for (; k <= r->tail && i + k < s.size(); k++)
        {
            const unsigned char c = (unsigned char)s[i + k];
            if (k == 1 ? (c < r->lo2 || c > r->hi2) : (c < 0x80 || c > 0xBF))
                break;
            cp = (cp << 6) | (c & 0x3F);
        }
        if (k <= r->tail)
        {
            cp = 0xFFFD;
            *wellformed = false;
        }
        m.push_back(cp);
        i += k;
    }
    return m;
}

// --- the fuzz input

static const char32_t interesting[] = {
    'a',     'A',     'z',     0x7F,    0x80,    0xB2,     0xC5,     0xE9,     0x7FF,    0x800,    0x300,
    0x301,   0x307,   0x30A,   0x323,   0x327,   0x340,    0x344,    0x345,    0x3A9,    0x3B1,    0x1E0B,
    0x1E0D,  0x1E9B,  0x1F71,  0x2126,  0x212B,  0x958,    0x9CB,    0x9C7,    0x9BE,    0xF73,    0xF71,
    0x1100,  0x1161,  0x11A8,  0xAC00,  0xAC01,  0xD7A3,   0xFB01,   0xFDFA,   0xFFFD,   0xFFFF,   0x10000,
    0x1D15E, 0x1D165, 0x1F600, 0x2FA1D, 0x3099,  0x304B,   0x10FFFF, 0xD800,   0xDFFF,   0x110000, 0,
    0xE000,  0xFEFF,  0x200D,  0x1F1E9, 0x1F1EA, 0x16D68,  0x16121,  0x105C9,  0x1611E,  0x113C2,  0x0CC6,
};

// a code point, also a surrogate, above U+10FFFF, or 0
static char32_t codepoint(fuzz_in *in)
{
    const uint8_t h = fuzz_u8(in);
    if (h < 128)
        return interesting[h % (sizeof interesting / sizeof *interesting)];
    uint32_t v = fuzz_u16(in);
    if (h < 200)
        return v;
    v |= (uint32_t)fuzz_u8(in) << 16;
    if (h < 250)
        return v % 0x110000;
    return v | (uint32_t)fuzz_u8(in) << 24;
}

// Bytes: raw, so mostly ill-formed and with NULs, or encoded code points.
static std::string text(fuzz_in *in)
{
    const uint8_t h = fuzz_u8(in);
    size_t len = (h >> 2) % 17;
    std::string s;
    if (h & 1)
        while (len--)
            s.push_back((char)fuzz_u8(in));
    else
        for (len /= 2; len--;)
            enc(s, codepoint(in));
    return s;
}

// The model of the bytes as C string argument, up to the first NUL. Checks
// the validation of exactly these bytes on the way.
static model cmodel(const std::string &t)
{
    bool wellformed;
    model m = decode(std::string_view(t.c_str()), &wellformed);
    FUZZ_ASSERT(u8str_is_valid_utf8(t.c_str()) == wellformed);
    FUZZ_ASSERT(u8str_utf8_length(t.c_str()) == m.size());
    return m;
}

// --- checks

static bool usable(u8str *s);

static void check(u8str *s, const model &m, bool deep)
{
    const std::string e = encode(m);
    const size_t size = e.size();
    FUZZ_ASSERT(u8str_size(s) == size);
    FUZZ_ASSERT(u8str_empty(s) == e.empty());
    FUZZ_ASSERT(u8str_capacity(s) >= size);
    FUZZ_ASSERT(u8str_length(s) == m.size());
    FUZZ_ASSERT(memcmp(u8str_data(s), e.data(), size) == 0);
    FUZZ_ASSERT(s->vector[size] == 0);
    FUZZ_ASSERT((const char *)u8str_data(s) == u8str_c_str(s));
    FUZZ_ASSERT(strlen(u8str_c_str(s)) == size);
    FUZZ_ASSERT(u8str_is_valid_utf8(u8str_c_str(s)));
    FUZZ_ASSERT(u8str_utf8_length(u8str_c_str(s)) == m.size());

    std::vector<char> boundary(size + 1, 0);
    size_t k = 0, pos = 0;
    u8str_foreach(s, it)
    {
        FUZZ_ASSERT(k < m.size());
        FUZZ_ASSERT(u8str_it_cp(&it) == m[k]);
        FUZZ_ASSERT(u8str_it_index(&it) == pos);
        FUZZ_ASSERT(it.ref == u8str_data(s) + pos);
        FUZZ_ASSERT(u8str_at(s, pos) == m[k]);
        boundary[pos] = 1;
        pos += u8len(m[k++]);
    }
    FUZZ_ASSERT(k == m.size() && pos == size);
    boundary[size] = 1;
    u8str_it it = u8str_end(s);
    FUZZ_ASSERT(u8str_it_done(&it));
    FUZZ_ASSERT(u8str_it_index(&it) == size);
    while (k > 0)
    {
        u8str_it_prev(&it);
        pos -= u8len(m[--k]);
        FUZZ_ASSERT(!u8str_it_done(&it));
        FUZZ_ASSERT(u8str_it_cp(&it) == m[k]);
        FUZZ_ASSERT(u8str_it_index(&it) == pos);
    }
    FUZZ_ASSERT(pos == 0 && it.ref == u8str_data(s));

    size_t floor = 0;
    for (size_t p = 0; p <= size + 3; p++)
    {
        size_t ceil = size;
        if (p <= size)
        {
            if (boundary[p])
                floor = p;
            for (ceil = p; !boundary[ceil]; ceil++)
                ;
        }
        else
            floor = size;
        FUZZ_ASSERT(u8str_is_char_boundary(s, p) == (p <= size && boundary[p]));
        FUZZ_ASSERT(u8str_floor_char_boundary(s, p) == floor);
        FUZZ_ASSERT(u8str_ceil_char_boundary(s, p) == ceil);
    }
    FUZZ_ASSERT(!u8str_is_char_boundary(s, SIZE_MAX));
    FUZZ_ASSERT(u8str_floor_char_boundary(s, SIZE_MAX) == size);
    FUZZ_ASSERT(u8str_ceil_char_boundary(s, SIZE_MAX) == size);
    if (!m.empty())
    {
        FUZZ_ASSERT(u8str_front(s) == m.front());
        FUZZ_ASSERT(u8str_back(s) == m.back());
    }
    if (deep && usable(s)) // the cached NFC form is the one of the current bytes
    {
        u8str c = u8str_copy(s);
        FUZZ_ASSERT(c.size == size && memcmp(c.vector, e.data(), size + 1) == 0);
        FUZZ_ASSERT(u8str_equal_bytes(s, &c) && u8str_compare_bytes(s, &c) == 0);
        FUZZ_ASSERT(u8str_equal(s, &c) && u8str_equal(&c, s));
        FUZZ_ASSERT(u8str_hash(s) == u8str_hash(&c));
        FUZZ_ASSERT(s->size == size && memcmp(s->vector, e.data(), size + 1) == 0);
        u8str_free(&c);
    }
}

static int sign(int x)
{
    return (x > 0) - (x < 0);
}

static size_t expect_pos(const model &m, size_t index)
{
    return index == model::npos ? U8STR_NPOS : off(m, index);
}

// --- normalization properties

static const char *const form_name[] = {"NONE", "NFD", "NFC", "NFKD", "NFKC", "FCD", "FCC"};

static void dump(const char *what, u8str *s)
{
    fprintf(stderr, "  %s (%zu bytes):", what, s->size);
    for (size_t i = 0; i < s->size; i++)
        fprintf(stderr, " %02X", (unsigned)s->vector[i]);
    fprintf(stderr, "\n");
}

// a failure of the backend or of the header: with the strings involved
#define NORM_ASSERT(cond, form, x, r)                                                                                  \
    do                                                                                                                 \
    {                                                                                                                  \
        if (!(cond))                                                                                                   \
        {                                                                                                              \
            fprintf(stderr, "%s:%d: mismatch: %s\n  backend %s, form %s\n", __FILE__, __LINE__, #cond,                 \
                    CTL_U8STR_BACKEND, form_name[form]);                                                               \
            dump("input ", x);                                                                                         \
            dump("result", r);                                                                                         \
            abort();                                                                                                   \
        }                                                                                                              \
    } while (0)

static bool wellformed(u8str *s)
{
    bool ok;
    decode(std::string_view((const char *)s->vector, s->size), &ok);
    return ok && s->vector[s->size] == 0 && strlen((const char *)s->vector) == s->size;
}

// Can the backend normalize it into that form? libu8ident 0.5.2 has two bugs
// in u8idnorm.c. Strings which run into them are kept away from it, exactly:
//
// 1. _decomp_hangul_s writes the 3-byte jamos at the offsets 1 and 2, and
//    returns the number of jamos as number of bytes. So every precomposed
//    Hangul syllable U+AC00..U+D7A3 is corrupted, in all forms. NFC and NFD
//    of U+AC00 (EA B0 80) are E1 A1 80, U+1840. With a 4-byte character
//    behind it dec_utf8 fails with the assertion `shift >= 0'.
//    Composing jamos to syllables is fine.
// 2. u8id_compose_s (NFC, NFKC, FCC) copies its pending code points with
//    memcpy (dest, seq_ptr, cc_pos), the first bytes of the uint32_t array,
//    if there are 2 or more: a starter with 2 marks which are not composed,
//    or with 1 such mark and then the last character of the string.
//    NFC of "q" U+0301 "b" (71 CC 81 62) is 71 01 03 62.
//    Here a starter may have 1 mark, which is composed with it or not
//    followed by exactly one more character.
#ifdef CTL_U8STR_LIBU8IDENT
static model form_of(const model &m, enum u8str_norm form)
{
    const std::string e = encode(m);
    bool ok;
    u8str s = u8str_init_n(e.data(), e.size());
    u8str n = u8str_normalized(&s, form);
    const model result = decode(std::string_view((const char *)n.vector, n.size), &ok);
    u8str_free(&s);
    u8str_free(&n);
    return result;
}

// Has the decomposed c a canonical combining class other than 0? Asked from
// the backend, which reorders two marks with ccc 1 or 240 if so.
static bool is_mark(char32_t c)
{
    static std::unordered_map<char32_t, bool> cache;
    const auto found = cache.find(c);
    if (found != cache.end())
        return found->second;
    const model low = {c, 0x334}, high = {0x345, c};
    return cache[c] = form_of(low, U8STR_NFD) != low || form_of(high, U8STR_NFD) != high;
}

static bool compose_safe(const model &d)
{
    size_t i = 0;
    while (i < d.size() && is_mark(d[i])) // before the first starter
        i++;
    while (i < d.size())
    {
        size_t marks = 0;
        while (i + 1 + marks < d.size() && is_mark(d[i + 1 + marks]))
            marks++;
        if (marks > 1)
            return false;
        if (marks == 1 && i + 3 == d.size() && form_of(d.substr(i, 2), U8STR_NFC).size() != 1)
            return false;
        i += 1 + marks;
    }
    return true;
}
#endif

static bool can(u8str *s, enum u8str_norm form)
{
#ifdef CTL_U8STR_LIBU8IDENT
    bool ok;
    const model m = decode(std::string_view((const char *)s->vector, s->size), &ok);
    if (form == U8STR_NORM_NONE || std::all_of(m.begin(), m.end(), [](char32_t c) { return c < 0x80; }))
        return true;
    for (char32_t c : m)
        if (c >= 0xAC00 && c <= 0xD7A3)
            return false;
    // libu8ident 0.5.2 bug 3: _decomp_compat_s (u8idnorm.c:380) writes the
    // terminating NUL one byte past its buffer when the decomposition just
    // fits (dmax == l): a heap-buffer-overflow in NFKC and NFKD.
    if (form == U8STR_NFKC || form == U8STR_NFKD)
        return false;
    if (form == U8STR_NFC || form == U8STR_FCC)
        return compose_safe(form_of(m, U8STR_NFD));
#else
    (void)s;
    (void)form;
#endif
    return true;
}

// compare, equal, hash
static bool usable(u8str *s)
{
    return can(s, U8STR_NFC);
}

static bool same(u8str *s, const std::string &e)
{
    return s->size == e.size() && memcmp(s->vector, e.data(), e.size() + 1) == 0;
}

static u8str normalized(u8str *x, enum u8str_norm form, const std::string &e)
{
    u8str n = u8str_normalized(x, form);
    NORM_ASSERT(same(x, e), form, x, &n); // the stored bytes do not change
    NORM_ASSERT(wellformed(&n), form, x, &n);
    return n;
}

static void norm_properties(u8str *x, const model &m)
{
    static const enum u8str_norm forms[] = {U8STR_NFC, U8STR_NFD, U8STR_NFKC, U8STR_NFKD,
#ifdef CTL_U8STR_LIBU8IDENT
                                            U8STR_FCD, U8STR_FCC,
#endif
                                            U8STR_NORM_NONE};
    const std::string e = encode(m);
    const bool ascii = std::all_of(m.begin(), m.end(), [](char32_t c) { return c < 0x80; });
    for (enum u8str_norm form : forms)
    {
        if (!can(x, form))
            continue;
        u8str n = normalized(x, form, e);
        const bool is = u8str_is_normalized(x, form);
        NORM_ASSERT(same(x, e), form, x, &n);
        NORM_ASSERT(is == (bool)u8str_equal_bytes(x, &n), form, x, &n);
        if (ascii || form == U8STR_NORM_NONE)
            NORM_ASSERT(is && same(&n, e), form, x, &n);
        if (form >= U8STR_NFD && form <= U8STR_NFKC && can(&n, form))
        {
            const std::string ne((const char *)n.vector, n.size);
            u8str n2 = normalized(&n, form, ne); // idempotent
            NORM_ASSERT(same(&n2, ne), form, &n, &n2);
            NORM_ASSERT(u8str_is_normalized(&n, form), form, &n, &n2);
            NORM_ASSERT(same(&n, ne), form, &n, &n2);
            u8str_free(&n2);
        }
        if ((form == U8STR_NFC || form == U8STR_NFD) && usable(x) && usable(&n)) // canonically equivalent
        {
            NORM_ASSERT(u8str_equal(x, &n) && u8str_equal(&n, x), form, x, &n);
            NORM_ASSERT(u8str_key_compare(x, &n) == 0 && u8str_key_compare(&n, x) == 0, form, x, &n);
            NORM_ASSERT(u8str_hash(x) == u8str_hash(&n), form, x, &n);
            NORM_ASSERT(u8str_compare(x, u8str_c_str(&n)) == 0, form, x, &n);
            NORM_ASSERT(same(x, e), form, x, &n);
        }
        u8str_free(&n);
    }
    // composing the decomposed form is composing
    static const enum u8str_norm pairs[][2] = {
        {U8STR_NFD, U8STR_NFC}, {U8STR_NFC, U8STR_NFD}, {U8STR_NFKD, U8STR_NFKC}, {U8STR_NFKC, U8STR_NFKD}};
    for (const auto &p : pairs)
    {
        if (!can(x, p[0]) || !can(x, p[1]))
            continue;
        u8str first = normalized(x, p[0], e);
        if (can(&first, p[1]))
        {
            const std::string fe((const char *)first.vector, first.size);
            u8str both = normalized(&first, p[1], fe);
            u8str direct = normalized(x, p[1], e);
            NORM_ASSERT(u8str_equal_bytes(&both, &direct), p[1], &first, &both);
            NORM_ASSERT(u8str_equal_bytes(&both, &direct), p[1], x, &direct);
            u8str_free(&both);
            u8str_free(&direct);
        }
        u8str_free(&first);
    }
}

static void compare_properties(u8str *a, const model &ma, u8str *b, const model &mb)
{
    const std::string ea = encode(ma), eb = encode(mb);
    // by the stored bytes: the code point order of the model
    FUZZ_ASSERT((bool)u8str_equal_bytes(a, b) == (ma == mb));
    FUZZ_ASSERT(sign(u8str_compare_bytes(a, b)) == sign(ma.compare(mb)));
    FUZZ_ASSERT(sign(u8str_compare_bytes(b, a)) == -sign(ma.compare(mb)));
    if (!usable(a) || !usable(b))
        return;
    const int ab = u8str_key_compare(a, b), ba = u8str_key_compare(b, a);
    const bool eq = u8str_equal(a, b);
    FUZZ_ASSERT(sign(ab) == -sign(ba)); // antisymmetric
    FUZZ_ASSERT(eq == (ab == 0) && eq == (bool)u8str_equal(b, a));
    FUZZ_ASSERT(u8str_key_compare(a, a) == 0 && u8str_equal(a, a));
    FUZZ_ASSERT((u8str_hash(a) == u8str_hash(b)) || !eq);
    FUZZ_ASSERT(sign(u8str_compare(a, u8str_c_str(b))) == sign(ab));
    FUZZ_ASSERT(sign(u8str_compare(b, u8str_c_str(a))) == sign(ba));
    FUZZ_ASSERT(eq || ma != mb);
    // the order is the byte order of the NFC forms
    u8str na = normalized(a, U8STR_NFC, ea), nb = normalized(b, U8STR_NFC, eb);
    FUZZ_ASSERT(u8str_compare_bytes(&na, &nb) == sign(ab));
    if (usable(&na) && usable(&nb))
    {
        NORM_ASSERT(u8str_hash(&na) == u8str_hash(a), U8STR_NFC, a, &na);
        NORM_ASSERT(u8str_hash(&nb) == u8str_hash(b), U8STR_NFC, b, &nb);
    }
    u8str_free(&na);
    u8str_free(&nb);
    FUZZ_ASSERT(same(a, ea) && same(b, eb));
}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    u8str a = u8str_init(""), b = u8str_init("");
    model ma, mb;
    check(&a, ma, true);
    while (fuzz_more(&in))
    {
        const uint8_t sel = fuzz_u8(&in);
        const bool deep = sel & 0x80, flag = sel & 0x40;
        const bool room = a.size <= MAX_BYTES && b.size <= MAX_BYTES;
        const size_t k = fuzz_index(&in, ma.size() + 1); // a boundary
        const size_t pos = off(ma, k);
        const unsigned op = (sel & 0x3F) % 28;
        switch (op)
        {
        case 0: {
            const std::string t = text(&in);
            u8str_free(&a);
            a = u8str_init(t.c_str());
            ma = cmodel(t);
            break;
        }
        case 1: { // with NUL bytes, each one ill-formed
            const std::string t = text(&in);
            bool ok;
            u8str_free(&a);
            a = u8str_init_n(t.data(), t.size());
            ma = decode(t, &ok);
            break;
        }
        case 2: {
            const std::string t = text(&in);
            u8str_assign(&a, t.c_str());
            ma = cmodel(t);
            break;
        }
        case 3: {
            const std::string t = text(&in);
            if (!room)
                break;
            u8str_append(&a, t.c_str());
            ma += cmodel(t);
            break;
        }
        case 4: {
            const std::string t = text(&in);
            if (!room)
                break;
            u8str_insert_str(&a, pos, t.c_str());
            ma.insert(k, cmodel(t));
            break;
        }
        case 5: {
            const std::string t = text(&in);
            const size_t k2 = k + fuzz_index(&in, ma.size() - k + 1);
            if (!room)
                break;
            // up to a boundary, or clamped to the end
            u8str_replace(&a, pos, flag ? a.size - pos + fuzz_u8(&in) : off(ma, k2) - pos, t.c_str());
            ma.replace(k, flag ? model::npos : k2 - k, cmodel(t));
            break;
        }
        case 6: {
            const std::string t = flag ? text(&in) : encode(ma.substr(k, fuzz_index(&in, 4)));
            const model needle = cmodel(t);
            FUZZ_ASSERT(u8str_find(&a, t.c_str()) == expect_pos(ma, ma.find(needle)));
            FUZZ_ASSERT(u8str_rfind(&a, t.c_str()) == expect_pos(ma, ma.rfind(needle)));
            break;
        }
        case 7: {
            const std::string t = flag ? text(&in) : encode(ma.substr(k, fuzz_index(&in, 4))) + text(&in);
            const model set = cmodel(t);
            FUZZ_ASSERT(u8str_find_first_of(&a, t.c_str()) == expect_pos(ma, ma.find_first_of(set)));
            FUZZ_ASSERT(u8str_find_last_of(&a, t.c_str()) == expect_pos(ma, ma.find_last_of(set)));
            FUZZ_ASSERT(u8str_find_first_not_of(&a, t.c_str()) == expect_pos(ma, ma.find_first_not_of(set)));
            FUZZ_ASSERT(u8str_find_last_not_of(&a, t.c_str()) == expect_pos(ma, ma.find_last_not_of(set)));
            break;
        }
        case 8: {
            const char32_t cp = codepoint(&in);
            if (!room)
                break;
            u8str_push_back(&a, cp);
            ma.push_back(scalar(cp));
            break;
        }
        case 9: {
            const char32_t cp = codepoint(&in);
            if (!room)
                break;
            u8str_insert(&a, pos, cp);
            ma.insert(k, 1, scalar(cp));
            break;
        }
        case 10: {
            const char32_t cp = flag && k < ma.size() ? ma[k] : codepoint(&in);
            FUZZ_ASSERT(u8str_find_cp(&a, cp) == expect_pos(ma, ma.find(scalar(cp))));
            FUZZ_ASSERT(u8str_count(&a, cp) == (size_t)std::count(ma.begin(), ma.end(), scalar(cp)));
            break;
        }
        case 11:
            if (k == ma.size())
                break;
            u8str_erase(&a, pos);
            ma.erase(k, 1);
            break;
        case 12: {
            const size_t k2 = k + fuzz_index(&in, ma.size() - k + 1);
            u8str_erase_n(&a, pos, flag ? (fuzz_u8(&in) ? a.size - pos + fuzz_u8(&in) : U8STR_NPOS) : off(ma, k2) - pos);
            ma.erase(k, flag ? model::npos : k2 - k);
            break;
        }
        case 13: {
            const size_t k2 = k + fuzz_index(&in, ma.size() - k + 1);
            u8str sub =
                u8str_substr(&a, pos, flag ? (fuzz_u8(&in) ? a.size - pos + fuzz_u8(&in) : U8STR_NPOS) : off(ma, k2) - pos);
            u8str_free(&b);
            b = sub;
            mb = ma.substr(k, flag ? model::npos : k2 - k);
            break;
        }
        case 14: // nothing if not smaller
            u8str_truncate(&a, flag ? a.size + fuzz_u8(&in) : pos);
            if (!flag)
                ma.resize(k);
            break;
        case 15:
            if (flag)
            {
                const char32_t cp = codepoint(&in);
                const size_t n = fuzz_u8(&in) % 8;
                if (!room)
                    break;
                u8str_resize(&a, a.size + n * u8len(scalar(cp)), cp);
                ma.append(n, scalar(cp));
            }
            else
            {
                u8str_resize(&a, pos, codepoint(&in));
                ma.resize(k);
            }
            break;
        case 16:
            if (ma.empty())
                break;
            u8str_pop_back(&a);
            ma.pop_back();
            break;
        case 17:
            u8str_free(&b);
            b = u8str_copy(&a);
            mb = ma;
            break;
        case 18:
            u8str_swap(&a, &b);
            std::swap(ma, mb);
            break;
        case 19:
            u8str_clear(&a);
            ma.clear();
            break;
        case 20: {
            const size_t n = fuzz_u8(&in) * 2u, before = u8str_capacity(&a);
            u8str_reserve(&a, n);
            FUZZ_ASSERT(u8str_capacity(&a) >= n && u8str_capacity(&a) >= before);
            break;
        }
        case 21:
            u8str_shrink_to_fit(&a);
            break;
        case 22: // frees its argument
            if (!room)
                break;
            u8str_str_push_back(&a, u8str_copy(flag ? &a : &b));
            ma += flag ? model(ma) : mb;
            break;
        case 23:
            compare_properties(&a, ma, &b, mb);
            if (flag) // and with bytes to repair
            {
                const std::string t = text(&in);
                u8str other = u8str_init(t.c_str());
                if (usable(&a) && usable(&other))
                {
                    const int cmp = u8str_compare(&a, t.c_str());
                    FUZZ_ASSERT(sign(cmp) == sign(u8str_key_compare(&a, &other)));
                }
                check(&other, cmodel(t), true);
                u8str_free(&other);
            }
            break;
        case 24:
            norm_properties(&a, ma);
            break;
        case 27: { // the argument is the string itself, or a part of it
            const size_t ka = fuzz_index(&in, ma.size() + 1);
            const model part = ma.substr(ka); // as it is before the call
            const char *arg = u8str_c_str(&a) + off(ma, ka);
            switch (fuzz_u8(&in) % 7)
            {
            case 0:
                if (!room)
                    break;
                u8str_append(&a, arg);
                ma += part;
                break;
            case 1:
                if (!room)
                    break;
                u8str_insert_str(&a, pos, arg);
                ma.insert(k, part);
                break;
            case 2: {
                const size_t k2 = k + fuzz_index(&in, ma.size() - k + 1);
                if (!room)
                    break;
                u8str_replace(&a, pos, flag ? U8STR_NPOS : off(ma, k2) - pos, arg);
                ma.replace(k, flag ? model::npos : k2 - k, part);
                break;
            }
            case 3:
                u8str_assign(&a, arg);
                ma = part;
                break;
            case 4:
                FUZZ_ASSERT(u8str_find(&a, arg) == expect_pos(ma, ma.find(part)));
                FUZZ_ASSERT(u8str_rfind(&a, arg) == expect_pos(ma, ma.rfind(part)));
                break;
            case 5:
                FUZZ_ASSERT(u8str_find_first_of(&a, arg) == expect_pos(ma, ma.find_first_of(part)));
                FUZZ_ASSERT(u8str_find_last_of(&a, arg) == expect_pos(ma, ma.find_last_of(part)));
                FUZZ_ASSERT(u8str_find_first_not_of(&a, arg) == expect_pos(ma, ma.find_first_not_of(part)));
                FUZZ_ASSERT(u8str_find_last_not_of(&a, arg) == expect_pos(ma, ma.find_last_not_of(part)));
                break;
            default: {
                u8str other = u8str_init(arg);
                check(&other, part, false);
                if (usable(&a) && usable(&other))
                {
                    const int cmp = u8str_compare(&a, arg);
                    FUZZ_ASSERT(sign(cmp) == sign(u8str_key_compare(&a, &other)));
                    FUZZ_ASSERT(ka != 0 || cmp == 0);
                }
                u8str_free(&other);
                break;
            }
            }
            break;
        }
        case 25:
        case 26: { // the result is in the form, and stays
            static const enum u8str_norm forms[] = {U8STR_NFC, U8STR_NFD, U8STR_NFKC, U8STR_NFKD, U8STR_NORM_NONE,
#ifdef CTL_U8STR_LIBU8IDENT
                                                    U8STR_FCD, U8STR_FCC
#endif
            };
            const enum u8str_norm form = forms[fuzz_index(&in, sizeof forms / sizeof *forms)];
            const std::string e = encode(ma);
            bool ok;
            if (!can(&a, form))
                break;
            if (flag && usable(&a) && usable(&b))
                u8str_equal(&a, &b); // with the NFC form cached
            u8str n = normalized(&a, form, e);
            if (op == 25)
            {
                u8str_normalize(&a, form);
                NORM_ASSERT(u8str_equal_bytes(&a, &n), form, &n, &a);
                NORM_ASSERT(wellformed(&a), form, &n, &a);
                if (form >= U8STR_NFD && form <= U8STR_NFKC && can(&a, form))
                    NORM_ASSERT(u8str_is_normalized(&a, form), form, &n, &a);
                ma = decode(std::string_view((const char *)a.vector, a.size), &ok);
                u8str_free(&n);
            }
            else
            {
                u8str_free(&b);
                b = n;
                mb = decode(std::string_view((const char *)b.vector, b.size), &ok);
            }
            break;
        }
        }
        check(&a, ma, deep);
        check(&b, mb, deep);
    }
    u8str_free(&a);
    u8str_free(&b);
    return 0;
}
