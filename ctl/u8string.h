/* u8str: a Unicode string, stored as well-formed UTF-8.

   Positions are byte offsets on character boundaries (asserted), values are
   code points, compare/equal/hash are by canonical equivalence (NFC).
   See docs/u8string.md for the specification.

   Normalization needs a backend: libu8ident (-lu8ident) or libunistring
   (-lunistring). Select one with CTL_U8STR_LIBU8IDENT or CTL_U8STR_UNISTRING,
   else the first one found is taken. Or provide your own with
     #define CTL_U8STR_NORMALIZE(src, srclen, form, outlenp) ...
   returning a malloc'ed NUL-terminated string.

   SPDX-License-Identifier: MIT */
#ifndef __CTL_U8STRING_H__
#define __CTL_U8STRING_H__

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

// the storage unit. builtin since C++20, in <uchar.h> since C23.
#ifndef __cpp_char8_t
# if defined __cplusplus && defined __GNUC__
#  pragma GCC diagnostic push
#  pragma GCC diagnostic ignored "-Wpragmas"
#  pragma GCC diagnostic ignored "-Wc++20-compat"
typedef unsigned char char8_t;
#  pragma GCC diagnostic pop
# else
typedef unsigned char char8_t;
# endif
#endif
#ifndef __cplusplus
# if defined __has_include
#  if __has_include(<uchar.h>)
#   include <uchar.h>
#   define CTL_HAVE_UCHAR_H
#  endif
# endif
# ifndef CTL_HAVE_UCHAR_H
typedef uint_least32_t char32_t;
# endif
#endif

// UTF-8 literal as argument, in every C and C++ dialect: U8STR("Grüß")
#if !defined __cplusplus && (!defined __STDC_VERSION__ || __STDC_VERSION__ < 201112L)
# define U8STR(literal) ((const char *)literal) // no u8"" before C11
#else
# define U8STR(literal) ((const char *)u8##literal)
#endif

#define U8STR_NPOS ((size_t)-1)
#define U8STR_REPLACEMENT 0xFFFDu

enum u8str_norm
{
    U8STR_NORM_NONE = 0,
    U8STR_NFD,  /* canonical decomposition */
    U8STR_NFC,  /* canonical composition, the form of compare, equal, hash */
    U8STR_NFKD, /* compatibility decomposition, lossy */
    U8STR_NFKC, /* compatibility composition, lossy */
    U8STR_FCD,  /* FCD text is kept, else decomposed. libu8ident only */
    U8STR_FCC   /* contiguous composition only. libu8ident only */
};

// --- normalization backend

#if !defined CTL_U8STR_NORMALIZE && !defined CTL_U8STR_LIBU8IDENT && !defined CTL_U8STR_UNISTRING
# if defined __has_include
#  if __has_include(<uninorm.h>)
#   define CTL_U8STR_UNISTRING
#  elif __has_include(<u8ident.h>)
#   define CTL_U8STR_LIBU8IDENT
#  endif
# endif
#endif

#if defined CTL_U8STR_NORMALIZE
# define CTL_U8STR_BACKEND "custom"
#elif defined CTL_U8STR_LIBU8IDENT
# ifdef __cplusplus
extern "C" {
# endif
# include <u8ident.h>
# ifdef __cplusplus
}
# endif
# if !defined U8IDENT_VERSION_PATCH || \
    U8IDENT_VERSION_MAJOR * 10000 + U8IDENT_VERSION_MINOR * 100 + U8IDENT_VERSION_PATCH < 700
#  error "<ctl/u8string.h> needs libu8ident 0.7 or later, or libunistring"
# endif
# include <ctl/bits/u8ident_state.h>
# define CTL_U8STR_BACKEND "libu8ident"
#elif defined CTL_U8STR_UNISTRING
# include <uninorm.h>
# define CTL_U8STR_BACKEND "libunistring"
#else
# error "<ctl/u8string.h> needs libu8ident or libunistring, or a CTL_U8STR_NORMALIZE"
#endif

typedef struct u8str
{
    char8_t *vector; // well-formed UTF-8, NUL-terminated
    size_t size;     // in bytes, without the NUL
    size_t capacity; // in bytes, without the NUL
    char8_t *nfc;    // cached NFC form, if it differs from vector
    size_t nfc_size;
    unsigned char nfc_state; // 0: unknown, 1: vector is NFC, 2: nfc is set
} u8str;

typedef struct u8str_it
{
    const char8_t *ref; // first byte of the code point
    const char8_t *end;
    u8str *container;
} u8str_it;

// --- UTF-8 helpers

// The well-formed sequence at s, with n bytes left: its length, and *ok.
// For an ill-formed one the length of the maximal subpart, at least 1.
static inline size_t u8str__scan(const unsigned char *s, size_t n, bool *ok)
{
    const unsigned char c = s[0];
    unsigned char lo = 0x80, hi = 0xBF;
    size_t need;
    *ok = false;
    if (c < 0x80)
    {
        *ok = c != 0;
        return 1;
    }
    if (c < 0xC2) // continuation byte, or the overlong C0, C1
        return 1;
    if (c < 0xE0)
        need = 1;
    else if (c < 0xF0)
    {
        need = 2;
        if (c == 0xE0) // no overlongs
            lo = 0xA0;
        else if (c == 0xED) // no surrogates
            hi = 0x9F;
    }
    else if (c < 0xF5)
    {
        need = 3;
        if (c == 0xF0) // no overlongs
            lo = 0x90;
        else if (c == 0xF4) // not above U+10FFFF
            hi = 0x8F;
    }
    else
        return 1;
    for (size_t i = 1; i <= need; i++)
    {
        if (i >= n || s[i] < lo || s[i] > hi)
            return i;
        lo = 0x80;
        hi = 0xBF;
    }
    *ok = true;
    return need + 1;
}

// length of the well-formed sequence starting with lead byte c
static inline size_t u8str__seqlen(unsigned char c)
{
    return c < 0x80 ? 1 : c < 0xE0 ? 2 : c < 0xF0 ? 3 : 4;
}

// decode the well-formed sequence at s
static inline char32_t u8str__decode(const unsigned char *s)
{
    const unsigned char c = s[0];
    if (c < 0x80)
        return c;
    if (c < 0xE0)
        return ((char32_t)(c & 0x1F) << 6) | (s[1] & 0x3F);
    if (c < 0xF0)
        return ((char32_t)(c & 0x0F) << 12) | ((char32_t)(s[1] & 0x3F) << 6) | (s[2] & 0x3F);
    return ((char32_t)(c & 0x07) << 18) | ((char32_t)(s[1] & 0x3F) << 12) | ((char32_t)(s[2] & 0x3F) << 6) |
           (s[3] & 0x3F);
}

// a storable scalar value, or U+FFFD
static inline char32_t u8str__scalar(char32_t cp)
{
    if (cp == 0 || (cp >= 0xD800 && cp <= 0xDFFF) || cp > 0x10FFFF)
        return U8STR_REPLACEMENT;
    return cp;
}

// encode the scalar value cp into buf, returns its length 1-4
static inline size_t u8str__encode(char32_t cp, unsigned char *buf)
{
    if (cp < 0x80)
    {
        buf[0] = (unsigned char)cp;
        return 1;
    }
    if (cp < 0x800)
    {
        buf[0] = (unsigned char)(0xC0 | (cp >> 6));
        buf[1] = (unsigned char)(0x80 | (cp & 0x3F));
        return 2;
    }
    if (cp < 0x10000)
    {
        buf[0] = (unsigned char)(0xE0 | (cp >> 12));
        buf[1] = (unsigned char)(0x80 | ((cp >> 6) & 0x3F));
        buf[2] = (unsigned char)(0x80 | (cp & 0x3F));
        return 3;
    }
    buf[0] = (unsigned char)(0xF0 | (cp >> 18));
    buf[1] = (unsigned char)(0x80 | ((cp >> 12) & 0x3F));
    buf[2] = (unsigned char)(0x80 | ((cp >> 6) & 0x3F));
    buf[3] = (unsigned char)(0x80 | (cp & 0x3F));
    return 4;
}

static inline bool u8str__is_ascii(const unsigned char *s, size_t n)
{
    for (size_t i = 0; i < n; i++)
        if (s[i] >= 0x80)
            return false;
    return true;
}

// The repaired size of the n bytes at s, and if they are well-formed.
static inline size_t u8str__repaired_size(const unsigned char *s, size_t n, bool *valid)
{
    size_t size = 0;
    *valid = true;
    for (size_t i = 0; i < n;)
    {
        bool ok;
        const size_t len = u8str__scan(s + i, n - i, &ok);
        if (ok)
            size += len;
        else
        {
            size += 3; // U+FFFD
            *valid = false;
        }
        i += len;
    }
    return size;
}

// Copy the n bytes at s to dest, each maximal ill-formed subpart as U+FFFD.
static inline void u8str__repair(unsigned char *dest, const unsigned char *s, size_t n)
{
    for (size_t i = 0; i < n;)
    {
        bool ok;
        const size_t len = u8str__scan(s + i, n - i, &ok);
        if (ok)
        {
            memcpy(dest, s + i, len);
            dest += len;
        }
        else
        {
            dest[0] = 0xEF;
            dest[1] = 0xBF;
            dest[2] = 0xBD;
            dest += 3;
        }
        i += len;
    }
}

// --- the normalization backend
// Returns the normalized form of the n well-formed bytes at s as malloc'ed,
// NUL-terminated string, with its size in *outlen. NULL if unsupported.

static inline unsigned char *u8str__normalize(const unsigned char *s, size_t n, enum u8str_norm form, size_t *outlen)
{
#if defined CTL_U8STR_NORMALIZE
    return (unsigned char *)CTL_U8STR_NORMALIZE(s, n, form, outlen);
#elif defined CTL_U8STR_LIBU8IDENT
    // The form is global state of libu8ident. Setting it resets its contexts,
    // profile and options: <ctl/u8ident.h> then sets its profile again.
    enum u8id_norm norm;
    char *result;
    switch (form)
    {
    case U8STR_NFD: norm = U8ID_NFD; break;
    case U8STR_NFC: norm = U8ID_NFC; break;
    case U8STR_NFKD: norm = U8ID_NFKD; break;
    case U8STR_NFKC: norm = U8ID_NFKC; break;
    case U8STR_FCD: norm = U8ID_FCD; break;
    case U8STR_FCC: norm = U8ID_FCC; break;
    default: return NULL;
    }
    if (ctl_u8ident_norm_ != (int)norm)
    {
        if (u8ident_init(U8ID_PROFILE_DEFAULT, norm, 0) != 0)
            return NULL;
        ctl_u8ident_norm_ = (int)norm;
        if (ctl_u8ident_profile_ > 0)
            ctl_u8ident_profile_ = -ctl_u8ident_profile_;
    }
    result = u8ident_normalize((const char *)s, (int)n);
    if (!result) // longer than its maxlength
    {
        u8ident_set_maxlength((unsigned)(4 * n + 64));
        result = u8ident_normalize((const char *)s, (int)n);
        if (!result)
            return NULL;
    }
    *outlen = strlen(result);
    return (unsigned char *)result;
#else // libunistring
    uninorm_t nf;
    size_t len = 0;
    uint8_t *tmp;
    unsigned char *result;
    switch (form)
    {
    case U8STR_NFD: nf = UNINORM_NFD; break;
    case U8STR_NFC: nf = UNINORM_NFC; break;
    case U8STR_NFKD: nf = UNINORM_NFKD; break;
    case U8STR_NFKC: nf = UNINORM_NFKC; break;
    default: return NULL;
    }
    tmp = u8_normalize(nf, (const uint8_t *)s, n, NULL, &len);
    if (!tmp)
        return NULL;
    result = (unsigned char *)realloc(tmp, len + 1);
    if (!result)
    {
        free(tmp);   /* LCOV_EXCL_LINE */
        return NULL; /* LCOV_EXCL_LINE */
    }
    result[len] = '\0';
    *outlen = len;
    return result;
#endif
}

// --- construction

static inline void u8str__dirty(u8str *self)
{
    if (self->nfc)
    {
        free(self->nfc);
        self->nfc = NULL;
    }
    self->nfc_size = 0;
    self->nfc_state = 0;
}

static inline size_t u8str_max_size(void)
{
    return SIZE_MAX / 2 - 1;
}

static inline void u8str_reserve(u8str *self, size_t capacity)
{
    // above the capacity, so never below the size. Or freed: empty
    if (capacity > self->capacity || !self->vector)
    {
        self->vector = (char8_t *)realloc(self->vector, capacity + 1);
        assert(self->vector || !"out of memory");
        self->capacity = capacity;
        self->vector[self->size] = '\0';
    }
}

// room for n more bytes
static inline void u8str__grow(u8str *self, size_t n)
{
    if (self->size + n > self->capacity)
    {
        size_t capacity = self->capacity * 2;
        if (capacity < self->size + n)
            capacity = self->size + n;
        u8str_reserve(self, capacity);
    }
}

// Constructs from n bytes, repairing ill-formed input. A NUL byte is ill-formed.
static inline u8str u8str_init_n(const char *bytes, size_t n)
{
    u8str self;
    bool valid;
    const size_t size = u8str__repaired_size((const unsigned char *)bytes, n, &valid);
    self.vector = NULL;
    self.size = 0;
    self.capacity = 0;
    self.nfc = NULL;
    self.nfc_size = 0;
    self.nfc_state = 0;
    u8str_reserve(&self, size < 15 ? 15 : size);
    if (!valid)
        u8str__repair((unsigned char *)self.vector, (const unsigned char *)bytes, n);
    else if (n)
        memcpy(self.vector, bytes, n);
    self.size = size;
    self.vector[size] = '\0';
    return self;
}

// Constructs from a NUL-terminated UTF-8 string, repairing ill-formed input.
static inline u8str u8str_init(const char *c_str)
{
    return u8str_init_n(c_str, strlen(c_str));
}

static inline void u8str_free(u8str *self)
{
    u8str__dirty(self);
    free(self->vector);
    self->vector = NULL;
    self->size = 0;
    self->capacity = 0;
}

static inline u8str u8str_copy(u8str *self)
{
    return u8str_init_n((const char *)self->vector, self->size);
}

static inline void u8str_swap(u8str *self, u8str *other)
{
    u8str tmp = *self;
    *self = *other;
    *other = tmp;
}

static inline void u8str_clear(u8str *self)
{
    u8str__dirty(self);
    self->size = 0;
    self->vector[0] = '\0';
}

static inline void u8str_assign(u8str *self, const char *c_str)
{
    u8str other = u8str_init(c_str);
    u8str_swap(self, &other);
    u8str_free(&other);
}

// --- capacity

static inline int u8str_empty(u8str *self)
{
    return self->size == 0;
}

// in bytes
static inline size_t u8str_size(u8str *self)
{
    return self->size;
}

static inline size_t u8str_capacity(u8str *self)
{
    return self->capacity;
}

// in code points
static inline size_t u8str_length(u8str *self)
{
    size_t length = 0;
    for (size_t i = 0; i < self->size; i++)
        if ((self->vector[i] & 0xC0) != 0x80)
            length++;
    return length;
}

static inline void u8str_shrink_to_fit(u8str *self)
{
    if (self->capacity > self->size)
    {
        char8_t *vector = (char8_t *)realloc(self->vector, self->size + 1);
        if (vector)
        {
            self->vector = vector;
            self->capacity = self->size;
        }
    }
}

// --- positions

static inline bool u8str_is_char_boundary(u8str *self, size_t pos)
{
    if (pos >= self->size)
        return pos == self->size;
    return (self->vector[pos] & 0xC0) != 0x80;
}

static inline size_t u8str_floor_char_boundary(u8str *self, size_t pos)
{
    if (pos >= self->size)
        return self->size;
    while ((self->vector[pos] & 0xC0) == 0x80)
        pos--;
    return pos;
}

static inline size_t u8str_ceil_char_boundary(u8str *self, size_t pos)
{
    if (pos >= self->size)
        return self->size;
    while ((self->vector[pos] & 0xC0) == 0x80)
        pos++;
    return pos;
}

// --- validation

static inline bool u8str_is_valid_utf8(const char *c_str)
{
    bool valid;
    u8str__repaired_size((const unsigned char *)c_str, strlen(c_str), &valid);
    return valid;
}

// the number of code points after repair
static inline size_t u8str_utf8_length(const char *c_str)
{
    const size_t n = strlen(c_str);
    size_t length = 0;
    for (size_t i = 0; i < n; length++)
    {
        bool ok;
        i += u8str__scan((const unsigned char *)c_str + i, n - i, &ok);
    }
    return length;
}

// --- element access

static inline const char8_t *u8str_data(u8str *self)
{
    return self->vector;
}

static inline const char *u8str_c_str(u8str *self)
{
    return (const char *)self->vector;
}

static inline char32_t u8str_at(u8str *self, size_t pos)
{
    assert(pos < self->size || !"out of range");
    assert(u8str_is_char_boundary(self, pos) || !"not a char boundary");
    return u8str__decode((const unsigned char *)self->vector + pos);
}

static inline char32_t u8str_front(u8str *self)
{
    return u8str_at(self, 0);
}

static inline char32_t u8str_back(u8str *self)
{
    assert(self->size || !"empty");
    return u8str_at(self, u8str_floor_char_boundary(self, self->size - 1));
}

// --- iterators over code points

static inline u8str_it u8str_begin(u8str *self)
{
    u8str_it it;
    it.ref = self->vector;
    it.end = self->vector + self->size;
    it.container = self;
    return it;
}

static inline u8str_it u8str_end(u8str *self)
{
    u8str_it it;
    it.ref = self->vector + self->size;
    it.end = it.ref;
    it.container = self;
    return it;
}

static inline int u8str_it_done(u8str_it *it)
{
    return it->ref >= it->end;
}

static inline char32_t u8str_it_cp(u8str_it *it)
{
    assert(!u8str_it_done(it));
    return u8str__decode((const unsigned char *)it->ref);
}

static inline void u8str_it_next(u8str_it *it)
{
    assert(!u8str_it_done(it));
    it->ref += u8str__seqlen((unsigned char)*it->ref);
}

static inline void u8str_it_prev(u8str_it *it)
{
    assert(it->ref > it->container->vector);
    do
        it->ref--;
    while ((*it->ref & 0xC0) == 0x80);
}

// the position
static inline size_t u8str_it_index(u8str_it *it)
{
    return (size_t)(it->ref - it->container->vector);
}

#define u8str_foreach(self, it) for (u8str_it it = u8str_begin(self); !u8str_it_done(&it); u8str_it_next(&it))

// --- modifiers

// insert n well-formed bytes at the boundary pos
static inline void u8str__insert_bytes(u8str *self, size_t pos, const unsigned char *bytes, size_t n)
{
    assert(u8str_is_char_boundary(self, pos) || !"not a char boundary");
    u8str__dirty(self);
    u8str__grow(self, n);
    memmove(self->vector + pos + n, self->vector + pos, self->size - pos);
    memcpy(self->vector + pos, bytes, n);
    self->size += n;
    self->vector[self->size] = '\0';
}

// remove the n bytes between the boundaries pos and pos + n
static inline void u8str__erase_bytes(u8str *self, size_t pos, size_t n)
{
    assert(u8str_is_char_boundary(self, pos) || !"not a char boundary");
    assert(u8str_is_char_boundary(self, pos + n) || !"not a char boundary");
    u8str__dirty(self);
    memmove(self->vector + pos, self->vector + pos + n, self->size - pos - n);
    self->size -= n;
    self->vector[self->size] = '\0';
}

// does the argument point into the string itself?
static inline bool u8str__aliases(u8str *self, const char *c_str)
{
    const uintptr_t p = (uintptr_t)c_str;
    const uintptr_t v = (uintptr_t)self->vector;
    return p >= v && p <= v + self->size;
}

// insert the bytes of a C string at pos, repairing them. c_str may be the
// string itself, or a part of it.
static inline void u8str__insert_cstr(u8str *self, size_t pos, const char *c_str)
{
    const size_t n = strlen(c_str);
    bool valid;
    const size_t size = u8str__repaired_size((const unsigned char *)c_str, n, &valid);
    if (valid && !u8str__aliases(self, c_str))
        u8str__insert_bytes(self, pos, (const unsigned char *)c_str, n);
    else
    {
        unsigned char *tmp = (unsigned char *)malloc(size + 1);
        assert(tmp || !"out of memory");
        u8str__repair(tmp, (const unsigned char *)c_str, n);
        u8str__insert_bytes(self, pos, tmp, size);
        free(tmp);
    }
}

static inline void u8str_push_back(u8str *self, char32_t cp)
{
    unsigned char buf[4];
    const size_t n = u8str__encode(u8str__scalar(cp), buf);
    u8str__insert_bytes(self, self->size, buf, n);
}

static inline void u8str_pop_back(u8str *self)
{
    assert(self->size || !"empty");
    {
        const size_t pos = u8str_floor_char_boundary(self, self->size - 1);
        u8str__erase_bytes(self, pos, self->size - pos);
    }
}

static inline void u8str_append(u8str *self, const char *c_str)
{
    u8str__insert_cstr(self, self->size, c_str);
}

// appends other, and frees it. other must not be self.
static inline void u8str_str_push_back(u8str *self, u8str other)
{
    assert(other.vector != self->vector || !"other is self");
    u8str__insert_bytes(self, self->size, (const unsigned char *)other.vector, other.size);
    u8str_free(&other);
}

static inline void u8str_insert(u8str *self, size_t pos, char32_t cp)
{
    unsigned char buf[4];
    const size_t n = u8str__encode(u8str__scalar(cp), buf);
    assert(pos <= self->size || !"out of range");
    u8str__insert_bytes(self, pos, buf, n);
}

static inline void u8str_insert_str(u8str *self, size_t pos, const char *c_str)
{
    assert(pos <= self->size || !"out of range");
    u8str__insert_cstr(self, pos, c_str);
}

// removes the code point at pos
static inline void u8str_erase(u8str *self, size_t pos)
{
    assert(pos < self->size || !"out of range");
    assert(u8str_is_char_boundary(self, pos) || !"not a char boundary");
    u8str__erase_bytes(self, pos, u8str__seqlen((unsigned char)self->vector[pos]));
}

// removes count bytes at pos, clamped to the end
static inline void u8str_erase_n(u8str *self, size_t pos, size_t count)
{
    assert(pos <= self->size || !"out of range");
    if (count > self->size - pos)
        count = self->size - pos;
    u8str__erase_bytes(self, pos, count);
}

static inline void u8str_replace(u8str *self, size_t pos, size_t count, const char *c_str)
{
    if (u8str__aliases(self, c_str))
    {
        u8str tmp = u8str_init(c_str);
        u8str_erase_n(self, pos, count);
        u8str__insert_bytes(self, pos, (const unsigned char *)tmp.vector, tmp.size);
        u8str_free(&tmp);
    }
    else
    {
        u8str_erase_n(self, pos, count);
        u8str__insert_cstr(self, pos, c_str);
    }
}

static inline void u8str_truncate(u8str *self, size_t size)
{
    if (size < self->size)
        u8str__erase_bytes(self, size, self->size - size);
}

static inline void u8str_resize(u8str *self, size_t size, char32_t cp)
{
    if (size <= self->size)
        u8str_truncate(self, size);
    else
    {
        unsigned char buf[4];
        const size_t n = u8str__encode(u8str__scalar(cp), buf);
        assert((size - self->size) % n == 0 || !"not a multiple of the code point size");
        u8str_reserve(self, size);
        while (self->size + n <= size)
            u8str__insert_bytes(self, self->size, buf, n);
    }
}

// --- normalization

// The NFC form of self: the stored bytes, or the cache.
static inline const unsigned char *u8str__nfc(u8str *self, size_t *size)
{
    if (self->nfc_state == 0)
    {
        if (u8str__is_ascii((const unsigned char *)self->vector, self->size))
            self->nfc_state = 1;
        else
        {
            size_t len = 0;
            unsigned char *nfc =
                u8str__normalize((const unsigned char *)self->vector, self->size, U8STR_NFC, &len);
            assert(nfc || !"normalization failed");
            if (!nfc || (len == self->size && memcmp(nfc, self->vector, len) == 0))
            {
                free(nfc);
                self->nfc_state = 1;
            }
            else
            {
                self->nfc = (char8_t *)nfc;
                self->nfc_size = len;
                self->nfc_state = 2;
            }
        }
    }
    if (self->nfc_state == 2)
    {
        *size = self->nfc_size;
        return (const unsigned char *)self->nfc;
    }
    *size = self->size;
    return (const unsigned char *)self->vector;
}

// a new string in the normalization form
static inline u8str u8str_normalized(u8str *self, enum u8str_norm form)
{
    if (form == U8STR_NFC)
    {
        size_t size;
        const unsigned char *nfc = u8str__nfc(self, &size);
        return u8str_init_n((const char *)nfc, size);
    }
    if (form != U8STR_NORM_NONE && !u8str__is_ascii((const unsigned char *)self->vector, self->size))
    {
        size_t len = 0;
        unsigned char *norm = u8str__normalize((const unsigned char *)self->vector, self->size, form, &len);
        assert(norm || !"normalization form not supported by " CTL_U8STR_BACKEND);
        if (norm)
        {
            u8str result = u8str_init_n((const char *)norm, len);
            free(norm);
            return result;
        }
    }
    return u8str_copy(self);
}

static inline bool u8str_is_normalized(u8str *self, enum u8str_norm form)
{
    if (form == U8STR_NFC)
    {
        size_t size;
        u8str__nfc(self, &size);
        return self->nfc_state == 1;
    }
    else
    {
        u8str norm = u8str_normalized(self, form);
        const bool same = norm.size == self->size && memcmp(norm.vector, self->vector, norm.size) == 0;
        u8str_free(&norm);
        return same;
    }
}

// rewrites the stored bytes into the normalization form
static inline void u8str_normalize(u8str *self, enum u8str_norm form)
{
    u8str norm = u8str_normalized(self, form);
    u8str_swap(self, &norm);
    u8str_free(&norm);
    if (form == U8STR_NFC)
        self->nfc_state = 1;
}

// --- observers

static inline int u8str__compare_bytes(const unsigned char *a, size_t an, const unsigned char *b, size_t bn)
{
    const int cmp = memcmp(a, b, an < bn ? an : bn);
    if (cmp)
        return cmp < 0 ? -1 : 1;
    return an < bn ? -1 : an > bn;
}

// by the stored bytes: code point identity
static inline int u8str_compare_bytes(u8str *self, u8str *other)
{
    return u8str__compare_bytes((const unsigned char *)self->vector, self->size,
                                (const unsigned char *)other->vector, other->size);
}

static inline int u8str_equal_bytes(u8str *self, u8str *other)
{
    return self->size == other->size && memcmp(self->vector, other->vector, self->size) == 0;
}

// by the code point order of the NFC forms
static inline int u8str_key_compare(u8str *self, u8str *other)
{
    size_t an, bn;
    const unsigned char *a = u8str__nfc(self, &an);
    const unsigned char *b = u8str__nfc(other, &bn);
    return u8str__compare_bytes(a, an, b, bn);
}

// canonical equivalence
static inline int u8str_equal(u8str *self, u8str *other)
{
    return u8str_key_compare(self, other) == 0;
}

static inline int u8str_compare(u8str *self, const char *c_str)
{
    u8str other = u8str_init(c_str);
    const int cmp = u8str_key_compare(self, &other);
    u8str_free(&other);
    return cmp;
}

// of the NFC form: equal strings have equal hashes
static inline size_t u8str_hash(u8str *self)
{
    size_t n;
    const unsigned char *s = u8str__nfc(self, &n);
    size_t h = (size_t)14695981039346656037ULL; // FNV-1a
    for (size_t i = 0; i < n; i++)
        h = (h ^ s[i]) * (size_t)1099511628211ULL;
    return h;
}

// --- lookup. Exact code point sequences, no normalization.

// The repaired bytes of the argument: c_str itself if well-formed, else *tmp.
static inline const unsigned char *u8str__arg(const char *c_str, size_t *size, unsigned char **tmp)
{
    const size_t n = strlen(c_str);
    bool valid;
    *size = u8str__repaired_size((const unsigned char *)c_str, n, &valid);
    *tmp = NULL;
    if (valid)
        return (const unsigned char *)c_str;
    *tmp = (unsigned char *)malloc(*size + 1);
    assert(*tmp || !"out of memory");
    u8str__repair(*tmp, (const unsigned char *)c_str, n);
    return *tmp;
}

static inline size_t u8str_find(u8str *self, const char *needle)
{
    size_t n, result = U8STR_NPOS;
    unsigned char *tmp;
    const unsigned char *s = u8str__arg(needle, &n, &tmp);
    for (size_t i = 0; i + n <= self->size; i++)
        if (memcmp(self->vector + i, s, n) == 0)
        {
            result = i;
            break;
        }
    free(tmp);
    return result;
}

static inline size_t u8str_rfind(u8str *self, const char *needle)
{
    size_t n, result = U8STR_NPOS;
    unsigned char *tmp;
    const unsigned char *s = u8str__arg(needle, &n, &tmp);
    if (n <= self->size)
        for (size_t i = self->size - n + 1; i-- > 0;)
            if (memcmp(self->vector + i, s, n) == 0)
            {
                result = i;
                break;
            }
    free(tmp);
    return result;
}

static inline size_t u8str_find_cp(u8str *self, char32_t cp)
{
    unsigned char buf[5];
    const size_t n = u8str__encode(u8str__scalar(cp), buf);
    for (size_t i = 0; i + n <= self->size; i++)
        if (memcmp(self->vector + i, buf, n) == 0)
            return i;
    return U8STR_NPOS;
}

static inline size_t u8str_count(u8str *self, char32_t cp)
{
    unsigned char buf[4];
    const size_t n = u8str__encode(u8str__scalar(cp), buf);
    size_t count = 0;
    for (size_t i = 0; i + n <= self->size; i++)
        if (memcmp(self->vector + i, buf, n) == 0)
            count++;
    return count;
}

// is the code point at s, of length len, one of the code points of set?
static inline bool u8str__in_set(const unsigned char *s, size_t len, const unsigned char *set, size_t n)
{
    for (size_t i = 0; i < n;)
    {
        const size_t l = u8str__seqlen(set[i]);
        if (l == len && memcmp(set + i, s, len) == 0)
            return true;
        i += l;
    }
    return false;
}

// The first (or last) code point which is (in), or is not, in the set.
static inline size_t u8str__find_of(u8str *self, const char *set, bool in, bool last)
{
    size_t n, result = U8STR_NPOS;
    unsigned char *tmp;
    const unsigned char *s = u8str__arg(set, &n, &tmp);
    for (size_t i = 0; i < self->size;)
    {
        const size_t len = u8str__seqlen((unsigned char)self->vector[i]);
        if (u8str__in_set((const unsigned char *)self->vector + i, len, s, n) == in)
        {
            result = i;
            if (!last)
                break;
        }
        i += len;
    }
    free(tmp);
    return result;
}

static inline size_t u8str_find_first_of(u8str *self, const char *set)
{
    return u8str__find_of(self, set, true, false);
}

static inline size_t u8str_find_last_of(u8str *self, const char *set)
{
    return u8str__find_of(self, set, true, true);
}

static inline size_t u8str_find_first_not_of(u8str *self, const char *set)
{
    return u8str__find_of(self, set, false, false);
}

static inline size_t u8str_find_last_not_of(u8str *self, const char *set)
{
    return u8str__find_of(self, set, false, true);
}

// count bytes at pos, clamped to the end
static inline u8str u8str_substr(u8str *self, size_t pos, size_t count)
{
    assert(pos <= self->size || !"out of range");
    assert(u8str_is_char_boundary(self, pos) || !"not a char boundary");
    if (count > self->size - pos)
        count = self->size - pos;
    assert(u8str_is_char_boundary(self, pos + count) || !"not a char boundary");
    return u8str_init_n((const char *)self->vector + pos, count);
}

#endif
