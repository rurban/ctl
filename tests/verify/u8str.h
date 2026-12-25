/* Shared by the tests/verify/u8str-*.c cases. Include it after verify.h,
   instead of ctl/u8string.h.

   The model checker cannot see into libu8ident or libunistring, so u8str is
   verified with a custom normalization backend: a model which knows the one
   canonical pair 'A' U+030A COMBINING RING ABOVE (41 CC 8A) <=> U+00C5
   (C3 85) and copies everything else. The composing forms NFC, NFKC, FCC
   compose the pair, the decomposing forms NFD, NFKD, FCD decompose U+00C5.
   That is enough for the container logic: the NFC cache, equal, hash,
   compare, is_normalized, normalize and normalized.
   SPDX-License-Identifier: MIT */
#ifndef CTL_VERIFY_U8STR_H
#define CTL_VERIFY_U8STR_H

#include <stddef.h>

static inline unsigned char *verify_norm(const unsigned char *src, size_t n, int form, size_t *outlen);
#define CTL_U8STR_NORMALIZE(src, srclen, form, outlenp) verify_norm(src, srclen, form, outlenp)
#include "ctl/u8string.h"

// how often the backend was called: pure ASCII never reaches it, and the NFC
// form is cached
static unsigned verify_norm_calls;

static inline unsigned char *verify_norm(const unsigned char *src, size_t n, int form, size_t *outlen)
{
    const bool compose = form == U8STR_NFC || form == U8STR_NFKC || form == U8STR_FCC;
    const bool decompose = form == U8STR_NFD || form == U8STR_NFKD || form == U8STR_FCD;
    // decomposing adds one byte per 2 bytes
    unsigned char *out = (unsigned char *)malloc(n + n / 2 + 1);
    size_t o = 0;
    verify_norm_calls++;
    for (size_t i = 0; i < n;)
    {
        if (compose && n - i >= 3 && src[i] == 0x41 && src[i + 1] == 0xCC && src[i + 2] == 0x8A)
        {
            out[o++] = 0xC3;
            out[o++] = 0x85;
            i += 3;
        }
        else if (decompose && n - i >= 2 && src[i] == 0xC3 && src[i + 1] == 0x85)
        {
            out[o++] = 0x41;
            out[o++] = 0xCC;
            out[o++] = 0x8A;
            i += 2;
        }
        else
            out[o++] = src[i++];
    }
    out[o] = '\0';
    *outlen = o;
    return out;
}

// Well-formed UTF-8 without NUL. Independent of the header: decodes each
// sequence and checks the range of the code point, where the header checks
// the range of the second byte.
static inline bool verify_wellformed(const unsigned char *s, size_t n)
{
    for (size_t i = 0; i < n;)
    {
        const unsigned char c = s[i];
        size_t len;
        unsigned long cp, min;
        if (c < 0x80)
            len = 1, cp = c, min = 1;
        else if ((c & 0xE0) == 0xC0)
            len = 2, cp = c & 0x1F, min = 0x80;
        else if ((c & 0xF0) == 0xE0)
            len = 3, cp = c & 0x0F, min = 0x800;
        else if ((c & 0xF8) == 0xF0)
            len = 4, cp = c & 0x07, min = 0x10000;
        else
            return false;
        if (len > n - i)
            return false;
        for (size_t k = 1; k < len; k++)
        {
            if ((s[i + k] & 0xC0) != 0x80)
                return false;
            cp = (cp << 6) | (s[i + k] & 0x3F);
        }
        if (cp < min || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF))
            return false;
        i += len;
    }
    return true;
}

// The repair of the C string of at most 2 bytes at buf into out[7]: each
// maximal ill-formed subpart becomes U+FFFD. Returns the repaired size.
// Written from Table 3-7 of the Unicode Standard for this size only.
static inline size_t verify_repair2(const char *buf, unsigned char *out)
{
    const unsigned char a = (unsigned char)buf[0];
    const unsigned char b = a ? (unsigned char)buf[1] : 0;
    bool second = b != 0; // b is a subpart of its own
    size_t n = 0;
    if (a == 0)
        ;
    else if (a < 0x80)
        out[n++] = a;
    else if (a >= 0xC2 && a <= 0xDF && b >= 0x80 && b <= 0xBF)
    {
        out[n++] = a;
        out[n++] = b;
        second = false;
    }
    else
    {
        // a truncated 3 or 4 byte sequence takes its valid second byte along
        const unsigned char lo = a == 0xE0 ? 0xA0 : a == 0xF0 ? 0x90 : 0x80;
        const unsigned char hi = a == 0xED ? 0x9F : a == 0xF4 ? 0x8F : 0xBF;
        if (a >= 0xE0 && a <= 0xF4 && b >= lo && b <= hi)
            second = false;
        out[n++] = 0xEF;
        out[n++] = 0xBF;
        out[n++] = 0xBD;
    }
    if (second)
    {
        if (b < 0x80)
            out[n++] = b;
        else // a lead byte without the rest, or a stray byte
        {
            out[n++] = 0xEF;
            out[n++] = 0xBF;
            out[n++] = 0xBD;
        }
    }
    out[n] = '\0';
    return n;
}

// the n <= 6 bytes at s are those at t. Not a loop of 6: the unwind bound.
static inline void verify_bytes(const unsigned char *s, const unsigned char *t, size_t n)
{
    assert(n <= 6);
    for (size_t i = 0; i < 6; i += 2)
    {
        assert(i >= n || s[i] == t[i]);
        assert(i + 1 >= n || s[i + 1] == t[i + 1]);
    }
}

// the invariants 1-3 of docs/u8string.md
static inline void verify_invariants(u8str *s)
{
    assert(s->vector);
    assert(s->size <= s->capacity);
    assert(s->vector[s->size] == '\0');
    assert(verify_wellformed((const unsigned char *)s->vector, s->size));
}

// the code point which is stored for cp
static inline char32_t verify_scalar(char32_t cp)
{
    return cp == 0 || (cp >= 0xD800 && cp <= 0xDFFF) || cp > 0x10FFFF ? 0xFFFD : cp;
}

// the UTF-8 length of a scalar value
static inline size_t verify_cplen(char32_t cp)
{
    return cp < 0x80 ? 1 : cp < 0x800 ? 2 : cp < 0x10000 ? 3 : 4;
}

#endif
