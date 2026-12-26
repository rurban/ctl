/* u8id: a secure Unicode identifier, see docs/u8ident.md.

   Either a valid identifier in the sense of UTS #39, Unicode Security
   Mechanisms, http://unicode.org/reports/tr39/, checked by libu8ident with
   its Moderately Restrictive profile and stored NFC-normalized, or empty
   with the reason why not.

   Needs libu8ident >= 0.7, -lu8ident. Or define CTL_U8ID_LIBU8IDENT_C for
   libu8ident_c, -lu8ident_c. Or define CTL_U8ID_CUSTOM and provide the
   functions declared below yourself.

   SPDX-License-Identifier: MIT */

#ifndef __CTL_U8IDENT_H__
#define __CTL_U8IDENT_H__

#ifdef T
#error "Template type T defined for <ctl/u8ident.h>"
#endif

#include <limits.h>

// --- the backend: libu8ident, libu8ident_c, or the same functions of your own

#if defined CTL_U8ID_CUSTOM
# if defined CTL_U8STR_LIBU8IDENT || defined U8IDENT_H
#  error "CTL_U8ID_CUSTOM cannot be used together with <u8ident.h>"
# endif
# define U8IDENT_H
# ifdef __cplusplus
extern "C" {
# endif
enum u8id_norm
{
    U8ID_NFC = 0
};
enum u8id_profile
{
    U8ID_PROFILE_1 = 1,
    U8ID_PROFILE_2 = 2,
    U8ID_PROFILE_3 = 3,
    U8ID_PROFILE_4 = 4,
    U8ID_PROFILE_5 = 5,
    U8ID_PROFILE_6 = 6,
    U8ID_PROFILE_C11_6 = 7,
    U8ID_PROFILE_TR39_4 = 8
};
enum u8id_options
{
    U8ID_TR31_ALLOWED = 66
};
enum u8id_errors
{
    U8ID_EOK = 0,
    U8ID_EOK_NORM = 1,
    U8ID_EOK_WARN_CONFUS = 2,
    U8ID_EOK_NORM_WARN_CONFUS = 3,
    U8ID_ERR_XID = -1,
    U8ID_ERR_SCRIPT = -2,
    U8ID_ERR_SCRIPTS = -3,
    U8ID_ERR_ENCODING = -4,
    U8ID_ERR_COMBINE = -5,
    U8ID_ERR_CONFUS = -6
};
typedef unsigned u8id_ctx_t;
// 0, or -1 for an unknown profile. Deletes all contexts.
int u8ident_init(enum u8id_profile profile, enum u8id_norm norm, unsigned options);
// Checks len bytes of well-formed UTF-8 without NUL in the current context.
// With U8ID_EOK_NORM *outnorm is the malloc'ed NFC form.
enum u8id_errors u8ident_check_buf(const char *buf, const int len, char **outnorm);
u8id_ctx_t u8ident_new_ctx(void);
int u8ident_set_ctx(u8id_ctx_t ctx);  // 0 or -1
int u8ident_free_ctx(u8id_ctx_t ctx); // 0 or -1
# ifdef __cplusplus
}
# endif
# define CTL_U8ID_BACKEND "custom"
#else
# if defined CTL_U8ID_LIBU8IDENT_C && defined CTL_U8STR_LIBU8IDENT
#  error "libu8ident_c only has NFC: <ctl/u8string.h> needs libunistring or a CTL_U8STR_NORMALIZE with it"
# endif
# ifdef __cplusplus
extern "C" {
# endif
# include <u8ident.h>
# ifdef __cplusplus
}
# endif
# if !defined U8IDENT_VERSION_PATCH || \
    U8IDENT_VERSION_MAJOR * 10000 + U8IDENT_VERSION_MINOR * 100 + U8IDENT_VERSION_PATCH < 700
#  error "<ctl/u8ident.h> needs libu8ident 0.7 or later"
# endif
# ifdef CTL_U8ID_LIBU8IDENT_C
#  define CTL_U8ID_BACKEND "libu8ident_c"
# else
#  define CTL_U8ID_BACKEND "libu8ident"
# endif
#endif

// With the full library u8string normalizes with it by default.
#if !defined CTL_U8ID_CUSTOM && !defined CTL_U8ID_LIBU8IDENT_C && !defined CTL_U8STR_NORMALIZE && \
    !defined CTL_U8STR_LIBU8IDENT && !defined CTL_U8STR_UNISTRING
# if defined __has_include
#  if !__has_include(<uninorm.h>)
#   define CTL_U8STR_LIBU8IDENT
#  endif
# else
#  define CTL_U8STR_LIBU8IDENT
# endif
#endif
#include <ctl/bits/u8ident_state.h>
#include <ctl/u8string.h>

typedef struct u8id
{
    u8str str;              // the identifier in NFC, or empty
    enum u8id_errors error; // U8ID_EOK or U8ID_EOK_NORM if valid, else why not
} u8id;

typedef u8str_it u8id_it;

// --- contexts and profile

// Selects the TR39 profile for all following checks, and deletes all contexts.
static inline bool u8id_set_profile(int profile)
{
#ifdef CTL_U8ID_LIBU8IDENT_C
    if (profile != U8ID_PROFILE_4 && profile != U8ID_PROFILE_TR39_4)
        return false;
#endif
    if (profile < U8ID_PROFILE_1 || profile > U8ID_PROFILE_TR39_4)
        return false;
    // TR39 identifiers: only characters with the Identifier_Status Allowed
    if (u8ident_init((enum u8id_profile)profile, U8ID_NFC, U8ID_TR31_ALLOWED) != 0)
        return false;
    ctl_u8ident_norm_ = (int)U8ID_NFC;
    ctl_u8ident_profile_ = profile;
    return true;
}

// At the first use, and after u8string initialized libu8ident for another
// normalization form: that deleted the contexts and reset profile and options.
static inline void u8id__init(void)
{
    if (ctl_u8ident_profile_ < 0)
        u8id_set_profile(-ctl_u8ident_profile_);
    else if (!ctl_u8ident_profile_)
    {
#ifdef CTL_U8ID_LIBU8IDENT_C
        u8id_set_profile(U8ID_PROFILE_TR39_4);
#else
        u8id_set_profile(U8ID_PROFILE_4);
#endif
    }
}

// Creates a fresh context without remembered scripts, and switches to it.
static inline u8id_ctx_t u8id_new_ctx(void)
{
    u8id__init();
    return u8ident_new_ctx();
}

// Switches to a context. False if there is no such context.
static inline bool u8id_set_ctx(u8id_ctx_t ctx)
{
    u8id__init();
    return u8ident_set_ctx(ctx) == 0;
}

// Deletes a context. False if there is no such context.
static inline bool u8id_free_ctx(u8id_ctx_t ctx)
{
    u8id__init();
    return u8ident_free_ctx(ctx) == 0;
}

// --- checking

// Not empty, well-formed UTF-8 without NUL. libu8ident does not reject all
// ill-formed input.
static inline bool u8id__wellformed(const char *bytes, size_t n)
{
    bool wellformed;
    if (n == 0 || n > (size_t)INT_MAX)
        return false;
    u8str__repaired_size((const unsigned char *)bytes, n, &wellformed);
    return wellformed;
}

// The byte length of the UAX #31 medial character at s, or 0: ' - . : U+00B7
static inline size_t u8id__medial(const char *s, size_t n)
{
    if (*s == '\'' || *s == '-' || *s == '.' || *s == ':')
        return 1;
    return n > 1 && (unsigned char)s[0] == 0xC2 && (unsigned char)s[1] == 0xB7 ? 2 : 0;
}

// Checks the n well-formed bytes at c_str in the current context. They must
// be NUL-terminated: libu8ident reads up to the NUL. If valid and not in NFC
// *norm is the malloc'ed NFC form, else NULL.
static inline enum u8id_errors u8id__check(const char *c_str, size_t n, char **norm)
{
    enum u8id_errors err;
    size_t medials = 0;
    bool after = true; // at the start or after a medial
    *norm = NULL;
    // <Start> <Continue>* (<Medial> <Continue>+)*
    for (size_t i = 0; i < n;)
    {
        const size_t m = u8id__medial(&c_str[i], n - i);
        if (m && after)
            return U8ID_ERR_XID;
        after = m != 0;
        medials += after;
        i += m ? m : 1;
    }
    if (medials && after)
        return U8ID_ERR_XID;
    u8id__init();
    if (medials)
    {
        // The libraries disagree on the medials, and none has this rule.
        // A medial between two others is as valid as a _ there.
        size_t len = 0;
        char *copy = (char *)malloc(n + 1);
        if (!copy)
            return U8ID_ERR_XID;
        for (size_t i = 0; i < n;)
        {
            const size_t m = u8id__medial(&c_str[i], n - i);
            copy[len++] = m ? '_' : c_str[i];
            i += m ? m : 1;
        }
        copy[len] = '\0';
        err = u8ident_check_buf(copy, (int)len, norm);
        free(copy);
        free(*norm); // of the copy. The medials do not take part in the NFC
        *norm = NULL;
    }
    else
        err = u8ident_check_buf(c_str, (int)n, norm);
    if (err < 0)
    {
        free(*norm);
        *norm = NULL;
    }
    else if (!*norm && (err == U8ID_EOK_NORM || err == U8ID_EOK_NORM_WARN_CONFUS))
    {
        // no NFC from the library: it was of the copy without the medials,
        // or the string is longer than the library normalizes
        size_t len = 0;
        unsigned char *nfc = u8str__normalize((const unsigned char *)c_str, n, U8STR_NFC, &len);
        if (nfc && (len != n || memcmp(nfc, c_str, n) != 0))
            *norm = (char *)nfc;
        /* LCOV_EXCL_START */
        else // in NFC: only if the library did not know, or out of memory
        {
            free(nfc);
            err = err == U8ID_EOK_NORM ? U8ID_EOK : U8ID_EOK_WARN_CONFUS;
        }
        /* LCOV_EXCL_STOP */
    }
    return err;
}

// Checks a string in the current context without constructing anything.
static inline enum u8id_errors u8id_check(const char *c_str)
{
    char *norm;
    const size_t n = strlen(c_str);
    enum u8id_errors err;
    if (!u8id__wellformed(c_str, n))
        return U8ID_ERR_ENCODING;
    err = u8id__check(c_str, n, &norm);
    free(norm);
    return err;
}

// a short English description
static inline const char *u8id_error_str(enum u8id_errors error)
{
    switch ((int)error)
    {
    case U8ID_EOK: return "valid";
    case U8ID_EOK_NORM: return "valid, but was not normalized";
    case U8ID_EOK_WARN_CONFUS: return "valid, but confusable";
    case U8ID_EOK_NORM_WARN_CONFUS: return "valid, but confusable and was not normalized";
    case U8ID_ERR_XID: return "a character is not allowed in identifiers";
    case U8ID_ERR_SCRIPT: return "a script is not allowed";
    case U8ID_ERR_SCRIPTS: return "scripts may not be mixed";
    case U8ID_ERR_ENCODING: return "ill-formed UTF-8, or empty";
    case U8ID_ERR_COMBINE: return "a combining mark without a matching base";
    case U8ID_ERR_CONFUS: return "confusable";
    default: return "unknown error";
    }
}

// --- construct, destruct

// The checked bytes as identifier. They are in NFC: u8str need not normalize.
static inline u8id u8id__make(const char *bytes, size_t n, enum u8id_errors err)
{
    u8id self;
    self.str = u8str_init_n(bytes, n);
    self.str.nfc_state = 1;
    self.error = err;
    return self;
}

// Checks n bytes in the current context and constructs the identifier: its
// NFC form if valid, else the empty identifier with the error.
static inline u8id u8id_init_n(const char *bytes, size_t n)
{
    char *norm;
    u8id self;
    if (!u8id__wellformed(bytes, n))
        return u8id__make("", 0, U8ID_ERR_ENCODING);
    self = u8id__make(bytes, n, U8ID_EOK); // the NUL-terminated copy
    self.error = u8id__check((const char *)self.str.vector, n, &norm);
    if (self.error < 0)
    {
        u8str_free(&self.str);
        self.str = u8str_init_n("", 0);
    }
    else if (norm)
    {
        u8str_assign(&self.str, norm);
        free(norm);
    }
    self.str.nfc_state = 1;
    return self;
}

static inline u8id u8id_init(const char *c_str)
{
    return u8id_init_n(c_str, strlen(c_str));
}

static inline void u8id_free(u8id *self)
{
    u8str_free(&self->str);
    self->error = U8ID_ERR_ENCODING;
}

// a copy, without checking again
static inline u8id u8id_copy(u8id *self)
{
    return u8id__make((const char *)self->str.vector, self->str.size, self->error);
}

static inline void u8id_swap(u8id *self, u8id *other)
{
    u8id tmp = *self;
    *self = *other;
    *other = tmp;
}

// makes it the empty, invalid identifier
static inline void u8id_clear(u8id *self)
{
    u8str_clear(&self->str);
    self->str.nfc_state = 1;
    self->error = U8ID_ERR_ENCODING;
}

// --- state

static inline bool u8id_valid(u8id *self)
{
    return self->error >= 0 && self->str.size != 0;
}

static inline enum u8id_errors u8id_error(u8id *self)
{
    return self->error;
}

// true if the input was valid but not in NFC: the stored bytes differ from it
static inline bool u8id_normalized(u8id *self)
{
    return self->error == U8ID_EOK_NORM || self->error == U8ID_EOK_NORM_WARN_CONFUS;
}

// --- element access

// the identifier as u8string, read-only
static inline const u8str *u8id_str(u8id *self)
{
    return &self->str;
}

static inline const char *u8id_c_str(u8id *self)
{
    return (const char *)self->str.vector;
}

static inline const char8_t *u8id_data(u8id *self)
{
    return self->str.vector;
}

// pos is a byte offset on a character boundary
static inline char32_t u8id_at(u8id *self, size_t pos)
{
    return u8str_at(&self->str, pos);
}

static inline char32_t u8id_front(u8id *self)
{
    return u8str_front(&self->str);
}

static inline char32_t u8id_back(u8id *self)
{
    return u8str_back(&self->str);
}

// --- iterators over code points, with the u8str_it functions

static inline u8id_it u8id_begin(u8id *self)
{
    return u8str_begin(&self->str);
}

static inline u8id_it u8id_end(u8id *self)
{
    return u8str_end(&self->str);
}

// --- capacity

// true if invalid: a valid identifier is never empty
static inline int u8id_empty(u8id *self)
{
    return self->str.size == 0;
}

// in bytes
static inline size_t u8id_size(u8id *self)
{
    return self->str.size;
}

// in code points
static inline size_t u8id_length(u8id *self)
{
    return u8str_length(&self->str);
}

// --- modifiers. Every change is checked, a rejected one changes nothing.

static inline bool u8id__assign_n(u8id *self, const char *bytes, size_t n)
{
    u8id other = u8id_init_n(bytes, n);
    const bool valid = u8id_valid(&other);
    if (valid)
        u8id_swap(self, &other);
    u8id_free(&other);
    return valid;
}

// Replaces the identifier if c_str is valid.
static inline bool u8id_assign(u8id *self, const char *c_str)
{
    return u8id__assign_n(self, c_str, strlen(c_str));
}

// Appends, if the whole result is a valid identifier.
static inline bool u8id_append(u8id *self, const char *c_str)
{
    const size_t size = self->str.size;
    const size_t n = strlen(c_str);
    char *buf;
    bool valid;
    if (n == 0)
        return u8id_valid(self);
    buf = (char *)malloc(size + n + 1);
    if (!buf)
        return false;
    memcpy(buf, self->str.vector, size);
    memcpy(buf + size, c_str, n + 1); // c_str may be part of self
    valid = u8id__assign_n(self, buf, size + n);
    free(buf);
    return valid;
}

// --- observers. By the stored bytes: code point identity.

static inline int u8id_key_compare(u8id *self, u8id *other)
{
    return u8str_compare_bytes(&self->str, &other->str);
}

static inline int u8id_equal(u8id *self, u8id *other)
{
    return u8str_equal_bytes(&self->str, &other->str);
}

static inline int u8id_compare(u8id *self, const char *c_str)
{
    return u8str__compare_bytes((const unsigned char *)self->str.vector, self->str.size,
                                (const unsigned char *)c_str, strlen(c_str));
}

// of the stored bytes: equal identifiers have equal hashes
static inline size_t u8id_hash(u8id *self)
{
    size_t h = (size_t)14695981039346656037ULL; // FNV-1a
    for (size_t i = 0; i < self->str.size; i++)
        h = (h ^ self->str.vector[i]) * (size_t)1099511628211ULL;
    return h;
}

#endif
