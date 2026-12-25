/* Shared by the tests/verify/u8id-*.c cases. Include it after verify.h,
   instead of ctl/u8ident.h.

   The model checker cannot see into libu8ident, so u8id is verified with
   CTL_U8ID_CUSTOM and a model of the five backend functions:

   * letters: ASCII letters, U+00E9 (C3 A9) and U+00C5 (C3 85) of the script
     Latin, U+0430 (D0 B0) of the script Cyrillic
   * '_' starts and continues, ASCII digits continue; both have no script
   * U+030A COMBINING RING ABOVE (CC 8A) continues after a letter or another
     mark, else U8ID_ERR_COMBINE. It has no script.
   * everything else, and a digit at the start: U8ID_ERR_XID. So also the
     medials ' - . : and U+00B7 (C2 B7), as libu8ident_c: u8ident checks their
     place itself, and passes them as '_'.
   * Latin and Cyrillic in one context: U8ID_ERR_SCRIPTS. Only the scripts of
     accepted identifiers are remembered.
   * 'A' U+030A is valid but not NFC: U8ID_EOK_NORM with U+00C5, the pair of
     the normalization model in u8str.h
   * the profiles 1 to 6 and 8. U8ID_PROFILE_C11_6 is the profile this backend
     does not have.
   * VERIFY_ID_CTXS contexts, 0 being the default one. New ones take the
     lowest free id. Deleting the current context switches to the default.
   SPDX-License-Identifier: MIT */
#ifndef CTL_VERIFY_U8ID_H
#define CTL_VERIFY_U8ID_H

#include "u8str.h"

#define CTL_U8ID_CUSTOM
#include "ctl/u8ident.h"

#define VERIFY_ID_CTXS 4
#define VERIFY_ID_LATIN 1U
#define VERIFY_ID_CYRILLIC 2U

static struct
{
    bool used;
    unsigned scripts;
} verify_id_ctxs[VERIFY_ID_CTXS];
static u8id_ctx_t verify_id_ctx; // the current one
// what u8ident_init was called with, and how often it succeeded
static unsigned verify_id_inits;
// how often u8ident_check_buf was called
static unsigned verify_id_checks;
static int verify_id_profile;
static int verify_id_norm = -1;
static unsigned verify_id_options;

int u8ident_init(enum u8id_profile profile, enum u8id_norm norm, unsigned options)
{
    if ((int)profile < U8ID_PROFILE_1 || (int)profile > U8ID_PROFILE_TR39_4 || profile == U8ID_PROFILE_C11_6)
        return -1;
    verify_id_ctxs[0].used = true;
    verify_id_ctxs[0].scripts = 0;
    for (unsigned i = 1; i < VERIFY_ID_CTXS; i++)
    {
        verify_id_ctxs[i].used = false;
        verify_id_ctxs[i].scripts = 0;
    }
    verify_id_ctx = 0;
    verify_id_inits++;
    verify_id_profile = (int)profile;
    verify_id_norm = (int)norm;
    verify_id_options = options;
    return 0;
}

u8id_ctx_t u8ident_new_ctx(void)
{
    for (unsigned i = 1; i < VERIFY_ID_CTXS; i++)
    {
        if (!verify_id_ctxs[i].used)
        {
            verify_id_ctxs[i].used = true;
            verify_id_ctxs[i].scripts = 0;
            verify_id_ctx = i;
            return i;
        }
    }
    assert(!"too many contexts for the model");
    return 0;
}

int u8ident_set_ctx(u8id_ctx_t ctx)
{
    if (ctx >= VERIFY_ID_CTXS || !verify_id_ctxs[ctx].used)
        return -1;
    verify_id_ctx = ctx;
    return 0;
}

int u8ident_free_ctx(u8id_ctx_t ctx)
{
    if (ctx >= VERIFY_ID_CTXS || !verify_id_ctxs[ctx].used)
        return -1;
    verify_id_ctxs[ctx].scripts = 0;
    if (ctx) // the default context is only emptied
        verify_id_ctxs[ctx].used = false;
    if (verify_id_ctx == ctx)
        verify_id_ctx = 0;
    return 0;
}

static inline bool verify_id_alpha(unsigned char c)
{
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z');
}

// by bytes: the input is well-formed
enum u8id_errors u8ident_check_buf(const char *buf, const int len, char **outnorm)
{
    const unsigned char *s = (const unsigned char *)buf;
    unsigned scripts = 0;
    bool xid = false, combine = false, compose = false;
    bool base = false; // a mark may follow
    verify_id_checks++;
    for (int i = 0; i < len;)
    {
        const unsigned char c = s[i];
        const unsigned char d = i + 1 < len ? s[i + 1] : 0;
        if (verify_id_alpha(c))
        {
            scripts |= VERIFY_ID_LATIN;
            if (c == 'A' && d == 0xCC && i + 2 < len && s[i + 2] == 0x8A)
                compose = true;
            base = true;
            i++;
        }
        else if (c == '_' || (c >= '0' && c <= '9'))
        {
            if (i == 0 && c != '_')
                xid = true;
            base = false;
            i++;
        }
        else if ((c == 0xC3 && (d == 0xA9 || d == 0x85)) || (c == 0xD0 && d == 0xB0))
        {
            scripts |= c == 0xC3 ? VERIFY_ID_LATIN : VERIFY_ID_CYRILLIC;
            base = true;
            i += 2;
        }
        else if (c == 0xCC && d == 0x8A)
        {
            if (!base)
                combine = true;
            i += 2;
        }
        else
        {
            xid = true;
            i++;
        }
    }
    if (xid)
        return U8ID_ERR_XID;
    if (combine)
        return U8ID_ERR_COMBINE;
    scripts |= verify_id_ctxs[verify_id_ctx].scripts;
    if (scripts == (VERIFY_ID_LATIN | VERIFY_ID_CYRILLIC))
        return U8ID_ERR_SCRIPTS;
    verify_id_ctxs[verify_id_ctx].scripts = scripts;
    if (compose)
    {
        size_t n;
        *outnorm = (char *)verify_norm(s, (size_t)len, U8STR_NFC, &n);
        return U8ID_EOK_NORM;
    }
    return U8ID_EOK;
}

// the scripts remembered in the current context
static inline unsigned verify_id_scripts(void)
{
    return verify_id_ctxs[verify_id_ctx].scripts;
}

// What docs/u8ident.md wants for the n <= 3 bytes at s in a context which
// remembers the scripts ctx. Independent of the backend above: by decoded
// code points. With U8ID_EOK_NORM the NFC form is U+00C5, as 'A' U+030A are
// 3 bytes. *scripts are the scripts of the identifier, if valid.
static inline enum u8id_errors verify_id_expect(const unsigned char *s, size_t n, unsigned ctx, unsigned *scripts)
{
    char32_t cp[3] = {0, 0, 0};
    size_t k = 0;
    unsigned sc = 0;
    *scripts = 0;
    assert(n <= 3);
    if (n == 0 || !verify_wellformed(s, n))
        return U8ID_ERR_ENCODING;
    for (size_t i = 0; i < n; k++)
    {
        if (s[i] < 0x80)
            cp[k] = s[i], i += 1;
        else if (s[i] < 0xE0)
            cp[k] = ((char32_t)(s[i] & 0x1F) << 6) | (s[i + 1] & 0x3F), i += 2;
        else
            cp[k] = 0xFFFF, i += 3; // not in the model: the value does not matter
    }
    // 0. the medials are valid between two others only, like a '_' there.
    // In 3 bytes only one can be.
    for (size_t j = 0; j < k; j++)
    {
        if (cp[j] == '\'' || cp[j] == '-' || cp[j] == '.' || cp[j] == ':' || cp[j] == 0xB7)
        {
            if (j == 0 || j + 1 == k)
                return U8ID_ERR_XID;
            cp[j] = '_';
        }
    }
    // 1. the characters
    for (size_t j = 0; j < k; j++)
    {
        const char32_t c = cp[j];
        const bool ascii = c < 0x80 && verify_id_alpha((unsigned char)c);
        const bool digit = c >= '0' && c <= '9';
        if (ascii || c == 0xE9 || c == 0xC5)
            sc |= VERIFY_ID_LATIN;
        else if (c == 0x430)
            sc |= VERIFY_ID_CYRILLIC;
        else if (!(c == '_' || c == 0x30A || (digit && j > 0)))
            return U8ID_ERR_XID;
    }
    // 2. a mark needs a base. In 3 bytes there is at most one mark.
    if (cp[0] == 0x30A || (cp[1] == 0x30A && (cp[0] == '_' || (cp[0] >= '0' && cp[0] <= '9'))))
        return U8ID_ERR_COMBINE;
    // 3. the scripts
    if ((sc | ctx) == (VERIFY_ID_LATIN | VERIFY_ID_CYRILLIC))
        return U8ID_ERR_SCRIPTS;
    *scripts = sc;
    return cp[0] == 'A' && cp[1] == 0x30A ? U8ID_EOK_NORM : U8ID_EOK;
}

// What the type promises, docs/u8ident.md: valid or empty with the reason.
static inline void verify_id_invariants(u8id *id)
{
    verify_invariants(&id->str);
    if (id->error >= 0)
    {
        assert(id->str.size != 0);
        assert(u8id_valid(id));
        assert(!u8id_empty(id));
    }
    else
    {
        assert(id->str.size == 0);
        assert(!u8id_valid(id));
        assert(u8id_empty(id));
        assert(!u8id_normalized(id));
    }
    assert(u8id_valid(id) == (id->str.size != 0 && id->error >= 0));
    assert(u8id_size(id) == id->str.size);
    assert(u8id_error(id) == id->error);
    // the NFC form is the stored one
    assert(id->str.nfc_state == 1);
}

#endif
