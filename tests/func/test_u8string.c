/* The functional test of ctl/u8string.h against its specification
   docs/u8string.md. Not against std::u8string, which is a different thing. */
#include "../test.h"
#include <ctl/u8string.h>

#include <stdbool.h>
#ifndef _WIN32
# include <signal.h>
# include <sys/wait.h>
#endif

#define FFFD "\xEF\xBF\xBD"

// --- an independent reference: Unicode 3.9, Table 3-7 Well-Formed UTF-8 Byte Sequences

static const struct
{
    unsigned char lo, hi; // first byte
    unsigned char len;
    unsigned char lo2, hi2; // second byte
} table_3_7[] = {
    {0x01, 0x7F, 1, 0, 0}, // without U+0000, which a u8str cannot hold
    {0xC2, 0xDF, 2, 0x80, 0xBF},
    {0xE0, 0xE0, 3, 0xA0, 0xBF},
    {0xE1, 0xEC, 3, 0x80, 0xBF},
    {0xED, 0xED, 3, 0x80, 0x9F},
    {0xEE, 0xEF, 3, 0x80, 0xBF},
    {0xF0, 0xF0, 4, 0x90, 0xBF},
    {0xF1, 0xF3, 4, 0x80, 0xBF},
    {0xF4, 0xF4, 4, 0x80, 0x8F},
};

// the length of the well-formed sequence, or of the maximal subpart of the ill-formed one
static size_t ref_subpart(const unsigned char *s, size_t n, bool *ok)
{
    *ok = false;
    for (size_t r = 0; r < sizeof table_3_7 / sizeof *table_3_7; r++)
    {
        if (s[0] < table_3_7[r].lo || s[0] > table_3_7[r].hi)
            continue;
        for (size_t i = 1; i < table_3_7[r].len; i++)
        {
            const unsigned char lo = i == 1 ? table_3_7[r].lo2 : 0x80;
            const unsigned char hi = i == 1 ? table_3_7[r].hi2 : 0xBF;
            if (i >= n || s[i] < lo || s[i] > hi)
                return i;
        }
        *ok = true;
        return table_3_7[r].len;
    }
    return 1;
}

// repairs the n bytes at s into out (3 * n + 1 bytes), returns its size
static size_t ref_repair(const unsigned char *s, size_t n, unsigned char *out, size_t *length, bool *valid)
{
    size_t size = 0;
    *length = 0;
    *valid = true;
    for (size_t i = 0; i < n; (*length)++)
    {
        bool ok;
        const size_t len = ref_subpart(s + i, n - i, &ok);
        if (ok)
        {
            memcpy(out + size, s + i, len);
            size += len;
        }
        else
        {
            memcpy(out + size, FFFD, 3);
            size += 3;
            *valid = false;
        }
        i += len;
    }
    out[size] = '\0';
    return size;
}

static size_t ref_encode(char32_t cp, unsigned char *out)
{
    if (cp < 0x80)
    {
        out[0] = (unsigned char)cp;
        return 1;
    }
    if (cp < 0x800)
    {
        out[0] = (unsigned char)(0xC0 + cp / 64);
        out[1] = (unsigned char)(0x80 + cp % 64);
        return 2;
    }
    if (cp < 0x10000)
    {
        out[0] = (unsigned char)(0xE0 + cp / 4096);
        out[1] = (unsigned char)(0x80 + cp / 64 % 64);
        out[2] = (unsigned char)(0x80 + cp % 64);
        return 3;
    }
    out[0] = (unsigned char)(0xF0 + cp / 262144);
    out[1] = (unsigned char)(0x80 + cp / 4096 % 64);
    out[2] = (unsigned char)(0x80 + cp / 64 % 64);
    out[3] = (unsigned char)(0x80 + cp % 64);
    return 4;
}

// --- helpers
// libu8ident 0.5.2 normalizes wrongly, or fails an assertion of its own, with
//   1. a precomposed Hangul syllable U+AC00..U+D7A3, in every form
//   2. NFC, NFKC, FCC of a starter followed by two or more characters which
//      do not compose with it, as "q\u0307\u0323"
// libunistring is right. What is affected is tested with libunistring only.
#ifdef CTL_U8STR_LIBU8IDENT
# define RANDOM_NORMALIZATION false // any sequence of marks: bug 2
static bool u8ident_bug(u8str *s)
{
    u8str_foreach(s, it)
    {
        const char32_t cp = u8str_it_cp(&it);
        if (cp >= 0xAC00 && cp <= 0xD7A3) // bug 1
            return true;
    }
    return false;
}
#else
# define RANDOM_NORMALIZATION true
static bool u8ident_bug(u8str *s)
{
    (void)s;
    return false;
}
#endif
static bool check_nfc = true;


// The invariants of docs/u8string.md, and that a cached NFC form is not stale:
// the string must behave as a fresh one with the same bytes.
static void check(u8str *s)
{
    const char *c_str = u8str_c_str(s);
    size_t length;
    bool valid;
    unsigned char *tmp = (unsigned char *)malloc(3 * s->size + 1);
    u8str fresh;
    assert(tmp);
    assert(s->vector);
    assert((const char *)u8str_data(s) == c_str);
    assert(s->vector[s->size] == '\0');
    assert(strlen(c_str) == s->size); // no U+0000 inside
    assert(u8str_size(s) == s->size);
    assert(u8str_capacity(s) == s->capacity);
    assert(s->capacity >= s->size);
    assert(s->size <= u8str_max_size());
    assert(u8str_empty(s) == (s->size == 0));
    assert(u8str_is_valid_utf8(c_str));
    assert(ref_repair((const unsigned char *)c_str, s->size, tmp, &length, &valid) == s->size);
    assert(valid);
    assert(u8str_length(s) == length);
    assert(u8str_utf8_length(c_str) == length);
    assert(u8str_is_char_boundary(s, 0));
    assert(u8str_is_char_boundary(s, s->size));
    assert(!u8str_is_char_boundary(s, s->size + 1));
    free(tmp);
    if (!check_nfc || u8ident_bug(s))
        return;

    fresh = u8str_init(c_str);
    assert(u8str_equal_bytes(s, &fresh));
    assert(u8str_compare_bytes(s, &fresh) == 0);
    assert(u8str_hash(s) == u8str_hash(&fresh));
    assert(u8str_equal(s, &fresh));
    assert(u8str_key_compare(s, &fresh) == 0);
    assert(u8str_compare(s, c_str) == 0);
    assert(u8str_is_normalized(s, U8STR_NFC) == u8str_is_normalized(&fresh, U8STR_NFC));
    // and none of these changed the stored bytes
    assert(u8str_equal_bytes(s, &fresh));
    u8str_free(&fresh);
}

// are the stored bytes exactly these?
static bool is(u8str *s, const char *bytes)
{
    check(s);
    return s->size == strlen(bytes) && memcmp(s->vector, bytes, s->size) == 0;
}

static int sign(int i)
{
    return (i > 0) - (i < 0);
}

// Does the statement fail an assertion?
#ifndef _WIN32
static void on_abort(int sig)
{
    (void)sig;
    _exit(42);
}

# define ASSERTS(statement)                                                                                           \
    {                                                                                                                  \
        int status_ = 0;                                                                                               \
        const pid_t pid_ = fork();                                                                                     \
        assert(pid_ >= 0);                                                                                             \
        if (pid_ == 0)                                                                                                 \
        {                                                                                                              \
            signal(SIGABRT, on_abort);                                                                                 \
            if (!freopen("/dev/null", "w", stderr))                                                                    \
                _exit(1);                                                                                              \
            statement;                                                                                                 \
            _exit(0);                                                                                                  \
        }                                                                                                              \
        assert(waitpid(pid_, &status_, 0) == pid_);                                                                    \
        assert(WIFEXITED(status_) && WEXITSTATUS(status_) == 42);                                                      \
    }
#else
# define ASSERTS(statement)
#endif

// --- validation and repair

// Every method which takes bytes must repair `in` to `expect`
static void repairs(const char *in, const char *expect, size_t length, size_t replaced)
{
    char buf[128];
    const size_t n = strlen(expect);
    u8str s = u8str_init(in);
    u8str t = u8str_init_n(in, strlen(in));
    u8str u;
    assert(n < 32);
    assert(u8str_is_valid_utf8(expect));
    assert(u8str_is_valid_utf8(in) == (strcmp(in, expect) == 0));
    assert(u8str_utf8_length(in) == length);
    assert(u8str_utf8_length(expect) == length);

    assert(is(&s, expect));
    assert(is(&t, expect));
    assert(u8str_length(&s) == length);
    assert(u8str_count(&s, U8STR_REPLACEMENT) == replaced);
    assert(replaced == 0 || u8str_find_cp(&s, U8STR_REPLACEMENT) != U8STR_NPOS);

    // the searches repair the needle the same way
    assert(u8str_find(&s, in) == 0);
    assert(u8str_rfind(&s, in) == 0);
    assert(u8str_compare(&s, in) == 0);
    if (n)
    {
        assert(u8str_find_first_of(&s, in) == 0);
        assert(u8str_find_first_not_of(&s, in) == U8STR_NPOS);
        assert(u8str_find_last_not_of(&s, in) == U8STR_NPOS);
        assert(u8str_find_last_of(&s, in) == u8str_floor_char_boundary(&s, s.size - 1));
    }

    u8str_assign(&t, in);
    assert(is(&t, expect));

    u = u8str_init(U8STR("\u00e4\u00f6")); // 2 * 2 bytes
    u8str_append(&u, in);
    snprintf(buf, sizeof buf, "\xC3\xA4\xC3\xB6%s", expect);
    assert(is(&u, buf));
    u8str_insert_str(&u, 2, in);
    snprintf(buf, sizeof buf, "\xC3\xA4%s\xC3\xB6%s", expect, expect);
    assert(is(&u, buf));
    assert(u8str_find(&u, in) == (n ? 2 : 0));
    assert(u8str_rfind(&u, in) == 4 + n);
    u8str_insert_str(&u, 0, in);
    snprintf(buf, sizeof buf, "%s\xC3\xA4%s\xC3\xB6%s", expect, expect, expect);
    assert(is(&u, buf));
    u8str_replace(&u, n, 2, in); // the first a-umlaut
    snprintf(buf, sizeof buf, "%s%s%s\xC3\xB6%s", expect, expect, expect, expect);
    assert(is(&u, buf));
    u8str_replace(&u, 0, U8STR_NPOS, in);
    assert(is(&u, expect));

    u8str_free(&s);
    u8str_free(&t);
    u8str_free(&u);
}

static void test_validation(void)
{
    static const struct
    {
        const char *in;
        const char *expect;
        size_t length;   // code points after repair
        size_t replaced; // of them U+FFFD
    } cases[] = {
        // well-formed: the first and the last of each row of Table 3-7
        {"", "", 0, 0},
        {"\x01", "\x01", 1, 0},
        {"\x7F", "\x7F", 1, 0},
        {"\xC2\x80", "\xC2\x80", 1, 0},
        {"\xDF\xBF", "\xDF\xBF", 1, 0},
        {"\xE0\xA0\x80", "\xE0\xA0\x80", 1, 0},
        {"\xE0\xBF\xBF", "\xE0\xBF\xBF", 1, 0},
        {"\xE1\x80\x80", "\xE1\x80\x80", 1, 0},
        {"\xEC\xBF\xBF", "\xEC\xBF\xBF", 1, 0},
        {"\xED\x80\x80", "\xED\x80\x80", 1, 0},
        {"\xED\x9F\xBF", "\xED\x9F\xBF", 1, 0}, // U+D7FF
        {"\xEE\x80\x80", "\xEE\x80\x80", 1, 0}, // U+E000
        {"\xEF\xBF\xBF", "\xEF\xBF\xBF", 1, 0},
        {"\xF0\x90\x80\x80", "\xF0\x90\x80\x80", 1, 0}, // U+10000
        {"\xF0\xBF\xBF\xBF", "\xF0\xBF\xBF\xBF", 1, 0},
        {"\xF1\x80\x80\x80", "\xF1\x80\x80\x80", 1, 0},
        {"\xF3\xBF\xBF\xBF", "\xF3\xBF\xBF\xBF", 1, 0},
        {"\xF4\x80\x80\x80", "\xF4\x80\x80\x80", 1, 0},
        {"\xF4\x8F\xBF\xBF", "\xF4\x8F\xBF\xBF", 1, 0}, // U+10FFFF
        {FFFD, FFFD, 1, 1},                             // a real U+FFFD stays
        {"a\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80z", "a\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80z", 5, 0},
        // the example of the specification
        {"a\xFF" "b", "a" FFFD "b", 3, 1},
        // stray continuation bytes
        {"\x80", FFFD, 1, 1},
        {"\xBF", FFFD, 1, 1},
        {"a\x80\xBF" "b", "a" FFFD FFFD "b", 4, 2},
        {"\xC3\xA9\xA9", "\xC3\xA9" FFFD, 2, 1},
        {"\xE2\x82\xAC\xAC\x82", "\xE2\x82\xAC" FFFD FFFD, 3, 2},
        {"\xF0\x9F\x98\x80\x80", "\xF0\x9F\x98\x80" FFFD, 2, 1},
        // overlong, 2 bytes: C0 and C1 are never valid
        {"\xC0\x80", FFFD FFFD, 2, 2}, // U+0000, "modified UTF-8"
        {"\xC0\xAF", FFFD FFFD, 2, 2}, // '/'
        {"\xC1\xBF", FFFD FFFD, 2, 2}, // U+007F
        {"\xC0", FFFD, 1, 1},
        {"\xC1" "a", FFFD "a", 2, 1},
        // overlong, 3 bytes: E0 80..9F
        {"\xE0\x80\x80", FFFD FFFD FFFD, 3, 3},
        {"\xE0\x80\xAF", FFFD FFFD FFFD, 3, 3},
        {"\xE0\x9F\xBF", FFFD FFFD FFFD, 3, 3}, // U+07FF
        // overlong, 4 bytes: F0 80..8F
        {"\xF0\x80\x80\x80", FFFD FFFD FFFD FFFD, 4, 4},
        {"\xF0\x80\x80\xAF", FFFD FFFD FFFD FFFD, 4, 4},
        {"\xF0\x8F\xBF\xBF", FFFD FFFD FFFD FFFD, 4, 4}, // U+FFFF
        // surrogates: ED A0..BF
        {"\xED\xA0\x80", FFFD FFFD FFFD, 3, 3}, // U+D800
        {"\xED\xAF\xBF", FFFD FFFD FFFD, 3, 3}, // U+DBFF
        {"\xED\xB0\x80", FFFD FFFD FFFD, 3, 3}, // U+DC00
        {"\xED\xBF\xBF", FFFD FFFD FFFD, 3, 3}, // U+DFFF
        {"\xED\xA0\xBD\xED\xB8\x80", FFFD FFFD FFFD FFFD FFFD FFFD, 6, 6}, // CESU-8 U+1F600
        // above U+10FFFF: F4 90..BF
        {"\xF4\x90\x80\x80", FFFD FFFD FFFD FFFD, 4, 4}, // U+110000
        {"\xF4\xBF\xBF\xBF", FFFD FFFD FFFD FFFD, 4, 4},
        // F5..FF are never valid
        {"\xF5", FFFD, 1, 1},
        {"\xF5\x80\x80\x80", FFFD FFFD FFFD FFFD, 4, 4},
        {"\xF7\xBF\xBF\xBF", FFFD FFFD FFFD FFFD, 4, 4},
        {"\xF8\x88\x80\x80\x80", FFFD FFFD FFFD FFFD FFFD, 5, 5},           // 5 byte form
        {"\xFC\x84\x80\x80\x80\x80", FFFD FFFD FFFD FFFD FFFD FFFD, 6, 6}, // 6 byte form
        {"\xFE", FFFD, 1, 1},
        {"\xFF", FFFD, 1, 1},
        {"\xFE\xFF", FFFD FFFD, 2, 2},  // UTF-16 BOM
        {"\xFF\xFE" "a", FFFD FFFD "a", 3, 2},
        // truncated at the end: one U+FFFD for the whole subpart
        {"\xC2", FFFD, 1, 1},
        {"\xDF", FFFD, 1, 1},
        {"\xE0", FFFD, 1, 1},
        {"\xE0\xA0", FFFD, 1, 1},
        {"\xE2", FFFD, 1, 1},
        {"\xE2\x82", FFFD, 1, 1},
        {"\xED\x9F", FFFD, 1, 1},
        {"\xEF\xBF", FFFD, 1, 1},
        {"\xF0", FFFD, 1, 1},
        {"\xF0\x9F", FFFD, 1, 1},
        {"\xF0\x9F\x98", FFFD, 1, 1},
        {"\xF4", FFFD, 1, 1},
        {"\xF4\x8F", FFFD, 1, 1},
        {"\xF4\x8F\xBF", FFFD, 1, 1},
        {"ab\xF0\x9F\x98", "ab" FFFD, 3, 1},
        // truncated by another character
        {"\xC2" "a", FFFD "a", 2, 1},
        {"\xE2\x82" "a", FFFD "a", 2, 1},
        {"\xE2" "a", FFFD "a", 2, 1},
        {"\xF0\x9F\x98" "a", FFFD "a", 2, 1},
        {"\xF0\x9F" "a", FFFD "a", 2, 1},
        {"\xF0" "a", FFFD "a", 2, 1},
        {"\xC2\xC3\xA9", FFFD "\xC3\xA9", 2, 1},
        {"\xE2\x82\xC3\xA9", FFFD "\xC3\xA9", 2, 1},
        {"\xF0\x9F\x98\xE2\x82\xAC", FFFD "\xE2\x82\xAC", 2, 1},
        {"\xF0\x9F\x98\xF0\x9F\x98\x80", FFFD "\xF0\x9F\x98\x80", 2, 1},
        {"\xE2\x82\xE2\x82\xE2\x82", FFFD FFFD FFFD, 3, 3},
        {"\xC2\xC2\xC2", FFFD FFFD FFFD, 3, 3},
        // the second byte decides, not the lead byte alone
        {"\xE0\x9F", FFFD FFFD, 2, 2},
        {"\xED\xA0", FFFD FFFD, 2, 2},
        {"\xF0\x8F", FFFD FFFD, 2, 2},
        {"\xF4\x90", FFFD FFFD, 2, 2},
        // The Unicode Standard, 3.9, U+FFFD Substitution of Maximal Subparts
        {"\x61\xF1\x80\x80\xE1\x80\xC2\x62\x80\x63\x80\xBF\x64",
         "a" FFFD FFFD FFFD "b" FFFD "c" FFFD FFFD "d", 10, 6},
        // Table 3-8, non-shortest forms
        {"\xC0\xAF\xE0\x80\xBF\xF0\x81\x82\x41", FFFD FFFD FFFD FFFD FFFD FFFD FFFD FFFD "A", 9, 8},
        // Table 3-9, ill-formed sequences for surrogates
        {"\xED\xA0\x80\xED\xBF\xBF\xED\xAF\x41", FFFD FFFD FFFD FFFD FFFD FFFD FFFD FFFD "A", 9, 8},
        // Table 3-10, other ill-formed sequences
        {"\xF4\x91\x92\x93\xFF\x41\x80\xBF\x42", FFFD FFFD FFFD FFFD FFFD "A" FFFD FFFD "B", 9, 7},
        // Table 3-11, truncated sequences
        {"\xE1\x80\xE2\xF0\x91\x92\xF1\xBF\x41", FFFD FFFD FFFD FFFD "A", 5, 4},
    };
    for (size_t i = 0; i < sizeof cases / sizeof *cases; i++)
        repairs(cases[i].in, cases[i].expect, cases[i].length, cases[i].replaced);

    assert(u8str_is_valid_utf8(""));
    assert(u8str_is_valid_utf8("plain ASCII"));
    assert(u8str_is_valid_utf8(U8STR("Gr\u00fc\u00df \u20ac \U0001F600")));
    assert(!u8str_is_valid_utf8("Gr\xFC\xDF")); // Latin-1
    assert(u8str_utf8_length("") == 0);
    assert(u8str_utf8_length("abc") == 3);
    assert(u8str_utf8_length(U8STR("Gr\u00fc\u00df \u20ac \U0001F600")) == 8);
    assert(u8str_utf8_length("Gr\xFC\xDF") == 4);

    // init_n: a NUL byte is ill-formed
    {
        u8str s = u8str_init_n("a\0b", 3);
        assert(is(&s, "a" FFFD "b"));
        assert(u8str_length(&s) == 3);
        u8str_free(&s);
        s = u8str_init_n("\0", 1);
        assert(is(&s, FFFD));
        u8str_free(&s);
        s = u8str_init_n("\0\0\xC3\0\xA9", 5);
        assert(is(&s, FFFD FFFD FFFD FFFD FFFD));
        u8str_free(&s);
        s = u8str_init_n("abcdef", 3); // not up to the NUL
        assert(is(&s, "abc"));
        u8str_free(&s);
        s = u8str_init_n("\xC3\xA9\xC3\xA9", 3); // cuts the second
        assert(is(&s, "\xC3\xA9" FFFD));
        u8str_free(&s);
        s = u8str_init_n("abc", 0);
        assert(is(&s, ""));
        assert(u8str_empty(&s));
        u8str_free(&s);
        s = u8str_init("");
        assert(is(&s, ""));
        assert(u8str_length(&s) == 0);
        u8str_free(&s);
    }

    // all sequences of 2 bytes, and all of 3 bytes with the special lead bytes
    {
        static const unsigned char leads[] = {0xE0, 0xE1, 0xED, 0xEF, 0xF0, 0xF1, 0xF4};
        unsigned char in[4] = {0}, expect[13];
        size_t length;
        bool valid;
        for (unsigned a = 0; a < 256; a++)
            for (unsigned b = 0; b < 256; b++)
            {
                u8str s;
                size_t size;
                in[0] = (unsigned char)a;
                in[1] = (unsigned char)b;
                in[2] = '\0';
                size = ref_repair(in, 2, expect, &length, &valid);
                s = u8str_init_n((const char *)in, 2);
                assert(s.size == size && memcmp(s.vector, expect, size + 1) == 0);
                assert(u8str_length(&s) == length);
                if (a && b)
                {
                    assert(u8str_is_valid_utf8((const char *)in) == valid);
                    assert(u8str_utf8_length((const char *)in) == length);
                }
                u8str_free(&s);
            }
        for (size_t l = 0; l < sizeof leads; l++)
            for (unsigned a = 1; a < 256; a++)
                for (unsigned b = 1; b < 256; b++)
                {
                    u8str s;
                    size_t size;
                    in[0] = leads[l];
                    in[1] = (unsigned char)a;
                    in[2] = (unsigned char)b;
                    in[3] = '\0';
                    size = ref_repair(in, 3, expect, &length, &valid);
                    s = u8str_init((const char *)in);
                    assert(s.size == size && memcmp(s.vector, expect, size + 1) == 0);
                    assert(u8str_is_valid_utf8((const char *)in) == valid);
                    assert(u8str_utf8_length((const char *)in) == length);
                    u8str_free(&s);
                }
    }
}

// random bytes, biased to the bytes where the rows of Table 3-7 change
static void test_random_bytes(void)
{
    static const unsigned char bytes[] = {0x00, 0x01, 0x41, 0x7F, 0x80, 0x8F, 0x90, 0x9F, 0xA0, 0xBF, 0xC0,
                                          0xC1, 0xC2, 0xDF, 0xE0, 0xE1, 0xEC, 0xED, 0xEE, 0xEF, 0xF0, 0xF1,
                                          0xF3, 0xF4, 0xF5, 0xF7, 0xF8, 0xFB, 0xFC, 0xFD, 0xFE, 0xFF};
    check_nfc = RANDOM_NORMALIZATION;
    for (int loop = 0; loop < 20000; loop++)
    {
        unsigned char in[17], expect[3 * 16 + 1];
        const size_t n = (size_t)TEST_RAND(17);
        size_t size, length;
        bool valid, nul = false;
        u8str s;
        for (size_t i = 0; i < n; i++)
        {
            in[i] = TEST_RAND(4) ? bytes[TEST_RAND((int)sizeof bytes)] : (unsigned char)TEST_RAND(256);
            if (!in[i])
                nul = true;
        }
        in[n] = '\0';
        size = ref_repair(in, n, expect, &length, &valid);
        s = u8str_init_n((const char *)in, n);
        assert(is(&s, (const char *)expect));
        assert(s.size == size);
        assert(u8str_length(&s) == length);
        if (!nul)
        {
            u8str t = u8str_init((const char *)in);
            assert(u8str_equal_bytes(&s, &t));
            assert(u8str_is_valid_utf8((const char *)in) == valid);
            assert(u8str_utf8_length((const char *)in) == length);
            u8str_append(&t, (const char *)in);
            assert(t.size == 2 * size);
            assert(u8str_length(&t) == 2 * length);
            assert(u8str_find(&t, (const char *)in) == 0);
            assert(u8str_rfind(&t, (const char *)in) == size);
            check(&t);
            u8str_free(&t);
        }
        u8str_free(&s);
    }
    check_nfc = true;
}

// --- code points

static void test_code_points(void)
{
    static const struct
    {
        char32_t cp;
        const char *bytes;
    } cps[] = {
        {0x01, "\x01"},
        {0x41, "A"},
        {0x7F, "\x7F"},
        {0x80, "\xC2\x80"},
        {0xE9, "\xC3\xA9"},
        {0x7FF, "\xDF\xBF"},
        {0x800, "\xE0\xA0\x80"},
        {0x20AC, "\xE2\x82\xAC"},
        {0xD7FF, "\xED\x9F\xBF"},
        {0xE000, "\xEE\x80\x80"},
        {0xFFFD, FFFD},
        {0xFFFF, "\xEF\xBF\xBF"},
        {0x10000, "\xF0\x90\x80\x80"},
        {0x1F600, "\xF0\x9F\x98\x80"},
        {0x10FFFF, "\xF4\x8F\xBF\xBF"},
    };
    static const char32_t bad[] = {0, 0xD800, 0xDBFF, 0xDC00, 0xDFFF, 0x110000, 0x1FFFFF, 0x7FFFFFFF, 0xFFFFFFFF};
    const size_t n = sizeof cps / sizeof *cps;
    char all[64] = "";
    size_t offset[sizeof cps / sizeof *cps + 1];
    u8str s = u8str_init("");

    // push_back, back, at, front
    for (size_t i = 0; i < n; i++)
    {
        const size_t len = strlen(cps[i].bytes);
        unsigned char buf[4];
        assert(ref_encode(cps[i].cp, buf) == len && memcmp(buf, cps[i].bytes, len) == 0);
        offset[i] = s.size;
        u8str_push_back(&s, cps[i].cp);
        strcat(all, cps[i].bytes);
        assert(is(&s, all));
        assert(s.size == offset[i] + len);
        assert(u8str_length(&s) == i + 1);
        assert(u8str_back(&s) == cps[i].cp);
        assert(u8str_front(&s) == cps[0].cp);
        assert(u8str_at(&s, offset[i]) == cps[i].cp);
    }
    offset[n] = s.size;
    for (size_t i = 0; i < n; i++)
    {
        assert(u8str_at(&s, offset[i]) == cps[i].cp);
        assert(u8str_find_cp(&s, cps[i].cp) == offset[i]);
        assert(u8str_count(&s, cps[i].cp) == 1);
        assert(u8str_find(&s, cps[i].bytes) == offset[i]);
        assert(u8str_rfind(&s, cps[i].bytes) == offset[i]);
    }
    assert(u8str_find_cp(&s, 0x42) == U8STR_NPOS);
    assert(u8str_find_cp(&s, 0xE8) == U8STR_NPOS);    // C3 A8, only C3 is there
    assert(u8str_find_cp(&s, 0x20AD) == U8STR_NPOS);  // E2 82 AD
    assert(u8str_find_cp(&s, 0x1F601) == U8STR_NPOS); // F0 9F 98 81
    assert(u8str_find_cp(&s, 0x69) == U8STR_NPOS);
    assert(u8str_count(&s, 0x42) == 0);
    assert(u8str_count(&s, 0xE8) == 0);
    assert(u8str_count(&s, 0x1F601) == 0);

    // erase and insert each one, at its place
    for (size_t i = 0; i < n; i++)
    {
        const size_t len = strlen(cps[i].bytes);
        char expect[64];
        memcpy(expect, all, offset[i]);
        strcpy(expect + offset[i], all + offset[i] + len);
        u8str_erase(&s, offset[i]);
        assert(is(&s, expect));
        assert(u8str_length(&s) == n - 1);
        assert(u8str_count(&s, cps[i].cp) == 0);
        assert(u8str_find_cp(&s, cps[i].cp) == U8STR_NPOS);
        u8str_insert(&s, offset[i], cps[i].cp);
        assert(is(&s, all));
        assert(u8str_at(&s, offset[i]) == cps[i].cp);
    }
    // insert at the front and at the end
    u8str_insert(&s, 0, 0x1F600);
    assert(u8str_front(&s) == 0x1F600);
    assert(u8str_count(&s, 0x1F600) == 2);
    assert(u8str_find_cp(&s, 0x1F600) == 0);
    assert(u8str_at(&s, 4) == cps[0].cp);
    u8str_erase(&s, 0);
    u8str_insert(&s, s.size, 0x20AC);
    assert(u8str_back(&s) == 0x20AC);
    assert(u8str_count(&s, 0x20AC) == 2);
    assert(s.size == offset[n] + 3);
    u8str_erase(&s, offset[n]);
    assert(is(&s, all));

    // pop_back removes one code point, not one byte
    for (size_t i = n; i-- > 0;)
    {
        assert(u8str_back(&s) == cps[i].cp);
        u8str_pop_back(&s);
        assert(s.size == offset[i]);
        assert(u8str_length(&s) == i);
        all[offset[i]] = '\0';
        assert(is(&s, all));
    }
    assert(u8str_empty(&s));

    // no scalar value: U+FFFD
    for (size_t i = 0; i < sizeof bad / sizeof *bad; i++)
    {
        u8str_assign(&s, "ab");
        assert(u8str_find_cp(&s, bad[i]) == U8STR_NPOS);
        assert(u8str_count(&s, bad[i]) == 0);
        u8str_push_back(&s, bad[i]);
        assert(is(&s, "ab" FFFD));
        assert(u8str_back(&s) == 0xFFFD);
        u8str_insert(&s, 1, bad[i]);
        assert(is(&s, "a" FFFD "b" FFFD));
        assert(u8str_at(&s, 1) == 0xFFFD);
        u8str_insert(&s, 0, bad[i]);
        assert(is(&s, FFFD "a" FFFD "b" FFFD));
        assert(u8str_front(&s) == 0xFFFD);
        assert(u8str_length(&s) == 5);
        assert(u8str_find_cp(&s, bad[i]) == 0);
        assert(u8str_count(&s, bad[i]) == 3);
        assert(u8str_count(&s, 0xFFFD) == 3);
        u8str_resize(&s, s.size + 6, bad[i]);
        assert(is(&s, FFFD "a" FFFD "b" FFFD FFFD FFFD));
        u8str_pop_back(&s);
        u8str_erase(&s, 0);
        assert(is(&s, "a" FFFD "b" FFFD FFFD));
    }
    u8str_free(&s);

    // count and find_cp with repeats
    s = u8str_init(U8STR("\u00e9a\u00e9\u00e9\u20ac\u00e9\U0001F600\U0001F600"));
    assert(u8str_count(&s, 0xE9) == 4);
    assert(u8str_count(&s, 0x61) == 1);
    assert(u8str_count(&s, 0x20AC) == 1);
    assert(u8str_count(&s, 0x1F600) == 2);
    assert(u8str_find_cp(&s, 0xE9) == 0);
    assert(u8str_find_cp(&s, 0x61) == 2);
    assert(u8str_find_cp(&s, 0x20AC) == 7);
    assert(u8str_find_cp(&s, 0x1F600) == 12);
    assert(u8str_front(&s) == 0xE9);
    assert(u8str_back(&s) == 0x1F600);
    u8str_free(&s);

    ASSERTS(u8str e = u8str_init(""); u8str_front(&e));
    ASSERTS(u8str e = u8str_init(""); u8str_back(&e));
    ASSERTS(u8str e = u8str_init(""); u8str_pop_back(&e));
    ASSERTS(u8str e = u8str_init("a"); u8str_at(&e, 1));
    ASSERTS(u8str e = u8str_init("a"); u8str_erase(&e, 1));
    ASSERTS(u8str e = u8str_init("a"); u8str_insert(&e, 2, 0x61));
    ASSERTS(u8str e = u8str_init("a"); u8str_insert_str(&e, 2, "a"));
}

// --- positions

static void test_positions(void)
{
    // a, e-acute (2), euro (3), grinning face (4), z
    u8str s = u8str_init(U8STR("a\u00e9\u20ac\U0001F600z"));
    static const size_t floors[] = {0, 1, 1, 3, 3, 3, 6, 6, 6, 6, 10, 11, 11, 11, 11};
    static const size_t ceils[] = {0, 1, 3, 3, 6, 6, 6, 10, 10, 10, 10, 11, 11, 11, 11};
    assert(s.size == 11);
    assert(u8str_length(&s) == 5);
    for (size_t pos = 0; pos < 15; pos++)
    {
        const bool expect = pos == 0 || pos == 1 || pos == 3 || pos == 6 || pos == 10 || pos == 11;
        assert(u8str_is_char_boundary(&s, pos) == expect);
        assert(u8str_floor_char_boundary(&s, pos) == floors[pos]);
        assert(u8str_ceil_char_boundary(&s, pos) == ceils[pos]);
    }
    assert(!u8str_is_char_boundary(&s, U8STR_NPOS));
    assert(u8str_floor_char_boundary(&s, U8STR_NPOS) == 11);
    assert(u8str_ceil_char_boundary(&s, U8STR_NPOS) == 11);
    assert(u8str_at(&s, 0) == 0x61);
    assert(u8str_at(&s, 1) == 0xE9);
    assert(u8str_at(&s, 3) == 0x20AC);
    assert(u8str_at(&s, 6) == 0x1F600);
    assert(u8str_at(&s, 10) == 0x7A);
    {
        u8str e = u8str_init("");
        assert(u8str_is_char_boundary(&e, 0));
        assert(!u8str_is_char_boundary(&e, 1));
        assert(u8str_floor_char_boundary(&e, 0) == 0);
        assert(u8str_ceil_char_boundary(&e, 0) == 0);
        assert(u8str_floor_char_boundary(&e, 7) == 0);
        assert(u8str_ceil_char_boundary(&e, 7) == 0);
        u8str_free(&e);
    }

    // substr: count bytes, clamped
    {
        u8str t = u8str_substr(&s, 1, 5);
        assert(is(&t, "\xC3\xA9\xE2\x82\xAC"));
        u8str_free(&t);
        t = u8str_substr(&s, 6, U8STR_NPOS);
        assert(is(&t, "\xF0\x9F\x98\x80z"));
        u8str_free(&t);
        t = u8str_substr(&s, 6, 100);
        assert(is(&t, "\xF0\x9F\x98\x80z"));
        u8str_free(&t);
        t = u8str_substr(&s, 0, U8STR_NPOS);
        assert(u8str_equal_bytes(&s, &t));
        assert(t.vector != s.vector);
        u8str_free(&t);
        t = u8str_substr(&s, 3, 0);
        assert(is(&t, ""));
        u8str_free(&t);
        t = u8str_substr(&s, 11, 0);
        assert(is(&t, ""));
        u8str_free(&t);
        t = u8str_substr(&s, 11, U8STR_NPOS);
        assert(is(&t, ""));
        u8str_free(&t);
        assert(is(&s, "a\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80z"));
    }

    // erase_n: count bytes, clamped
    u8str_erase_n(&s, 3, 3);
    assert(is(&s, "a\xC3\xA9\xF0\x9F\x98\x80z"));
    u8str_erase_n(&s, 3, 0);
    assert(is(&s, "a\xC3\xA9\xF0\x9F\x98\x80z"));
    u8str_erase_n(&s, 8, 0); // at the end
    u8str_erase_n(&s, 8, 5);
    u8str_erase_n(&s, 8, U8STR_NPOS);
    assert(is(&s, "a\xC3\xA9\xF0\x9F\x98\x80z"));
    u8str_erase_n(&s, 3, 100);
    assert(is(&s, "a\xC3\xA9"));
    u8str_erase_n(&s, 1, U8STR_NPOS);
    assert(is(&s, "a"));
    u8str_erase_n(&s, 0, 1);
    assert(is(&s, ""));
    u8str_erase_n(&s, 0, U8STR_NPOS);
    assert(is(&s, ""));

    // replace
    u8str_assign(&s, U8STR("a\u00e9\u20ac\U0001F600z"));
    u8str_replace(&s, 1, 2, "e"); // shorter
    assert(is(&s, "ae\xE2\x82\xAC\xF0\x9F\x98\x80z"));
    u8str_replace(&s, 2, 3, U8STR("\U0001F601\U0001F602")); // longer
    assert(is(&s, "ae\xF0\x9F\x98\x81\xF0\x9F\x98\x82\xF0\x9F\x98\x80z"));
    u8str_replace(&s, 2, 4, U8STR("\U0001F603")); // same size
    assert(is(&s, "ae\xF0\x9F\x98\x83\xF0\x9F\x98\x82\xF0\x9F\x98\x80z"));
    u8str_replace(&s, 2, 0, "-"); // inserts
    assert(is(&s, "ae-\xF0\x9F\x98\x83\xF0\x9F\x98\x82\xF0\x9F\x98\x80z"));
    u8str_replace(&s, 3, 12, ""); // erases
    assert(is(&s, "ae-z"));
    u8str_replace(&s, 4, 0, U8STR("\u00df")); // appends
    assert(is(&s, "ae-z\xC3\x9F"));
    u8str_replace(&s, 6, 10, "!"); // appends, count clamped
    assert(is(&s, "ae-z\xC3\x9F!"));
    u8str_replace(&s, 2, U8STR_NPOS, U8STR("\u20ac")); // count clamped
    assert(is(&s, "ae\xE2\x82\xAC"));
    u8str_replace(&s, 0, 100, "");
    assert(is(&s, ""));
    u8str_replace(&s, 0, 0, "x");
    assert(is(&s, "x"));

    // truncate
    u8str_assign(&s, U8STR("a\u00e9\u20ac\U0001F600z"));
    u8str_truncate(&s, 12);
    u8str_truncate(&s, U8STR_NPOS);
    u8str_truncate(&s, 11);
    assert(is(&s, "a\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80z"));
    u8str_truncate(&s, 10);
    assert(is(&s, "a\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80"));
    u8str_truncate(&s, 6);
    assert(is(&s, "a\xC3\xA9\xE2\x82\xAC"));
    u8str_truncate(&s, u8str_floor_char_boundary(&s, 5)); // cut at a byte limit
    assert(is(&s, "a\xC3\xA9"));
    u8str_truncate(&s, 0);
    assert(is(&s, ""));
    u8str_truncate(&s, 0);
    assert(is(&s, ""));

    // resize
    u8str_assign(&s, U8STR("a\u00e9\u20ac"));
    u8str_resize(&s, 6, 0x78); // nothing
    assert(is(&s, "a\xC3\xA9\xE2\x82\xAC"));
    u8str_resize(&s, 9, 0x78);
    assert(is(&s, "a\xC3\xA9\xE2\x82\xACxxx"));
    u8str_resize(&s, 13, 0xE9);
    assert(is(&s, "a\xC3\xA9\xE2\x82\xACxxx\xC3\xA9\xC3\xA9"));
    u8str_resize(&s, 19, 0x20AC);
    assert(is(&s, "a\xC3\xA9\xE2\x82\xACxxx\xC3\xA9\xC3\xA9\xE2\x82\xAC\xE2\x82\xAC"));
    u8str_resize(&s, 27, 0x1F600);
    assert(is(&s, "a\xC3\xA9\xE2\x82\xACxxx\xC3\xA9\xC3\xA9\xE2\x82\xAC\xE2\x82\xAC\xF0\x9F\x98\x80\xF0\x9F\x98\x80"));
    assert(u8str_length(&s) == 12);
    u8str_resize(&s, 23, 0x1F600); // shortens as truncate, the code point is not used
    assert(u8str_length(&s) == 11);
    u8str_resize(&s, 3, 0x1F600);
    assert(is(&s, "a\xC3\xA9"));
    u8str_resize(&s, 0, 0x78);
    assert(is(&s, ""));
    u8str_resize(&s, 8, 0x1F600); // from empty
    assert(is(&s, "\xF0\x9F\x98\x80\xF0\x9F\x98\x80"));
    u8str_resize(&s, 300, 0x1F600); // must grow
    assert(s.size == 300);
    assert(u8str_length(&s) == 75);
    assert(u8str_count(&s, 0x1F600) == 75);
    check(&s);
    u8str_free(&s);

    // A position inside a character fails an assertion: nothing can split one
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_at(&e, 2));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_insert(&e, 2, 0x78));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_insert_str(&e, 2, "x"));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_erase(&e, 2));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_erase_n(&e, 2, 1));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_erase_n(&e, 1, 1)); // the end
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_erase_n(&e, 0, 2));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_erase_n(&e, 5, 0)); // out of range
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_replace(&e, 2, 1, "x"));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_replace(&e, 1, 1, "x"));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_truncate(&e, 2));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_resize(&e, 2, 0x78));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_substr(&e, 2, 1));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_substr(&e, 1, 1));
    ASSERTS(u8str e = u8str_init("a\xC3\xA9z"); u8str_substr(&e, 5, 0));
    ASSERTS(u8str e = u8str_init("a\xE2\x82\xACz"); u8str_at(&e, 3));
    ASSERTS(u8str e = u8str_init("a\xF0\x9F\x98\x80z"); u8str_erase(&e, 4));
    // growing by a part of a code point
    ASSERTS(u8str e = u8str_init("a"); u8str_resize(&e, 2, 0xE9));
    ASSERTS(u8str e = u8str_init("a"); u8str_resize(&e, 6, 0x1F600));
}

// --- searches

static void test_searches(void)
{
    // n-tilde at 1, euro at 3, face at 6. the second half starts at 10
    u8str s = u8str_init(U8STR("a\u00f1\u20ac\U0001F600a\u00f1\u20ac\U0001F600"));
    u8str e = u8str_init("");
    assert(s.size == 20);

    assert(u8str_find(&s, "a") == 0);
    assert(u8str_rfind(&s, "a") == 10);
    assert(u8str_find(&s, U8STR("\u00f1")) == 1);
    assert(u8str_rfind(&s, U8STR("\u00f1")) == 11);
    assert(u8str_find(&s, U8STR("\u00f1\u20ac")) == 1);
    assert(u8str_rfind(&s, U8STR("\u00f1\u20ac")) == 11);
    assert(u8str_find(&s, U8STR("\u20ac\U0001F600")) == 3);
    assert(u8str_rfind(&s, U8STR("\u20ac\U0001F600")) == 13);
    assert(u8str_find(&s, U8STR("\U0001F600")) == 6);
    assert(u8str_rfind(&s, U8STR("\U0001F600")) == 16);
    assert(u8str_find(&s, U8STR("\U0001F600a")) == 6);
    assert(u8str_rfind(&s, U8STR("\U0001F600a")) == 6);
    assert(u8str_find(&s, u8str_c_str(&s)) == 0);
    assert(u8str_rfind(&s, u8str_c_str(&s)) == 0);
    // the empty needle
    assert(u8str_find(&s, "") == 0);
    assert(u8str_rfind(&s, "") == s.size);
    assert(u8str_find(&e, "") == 0);
    assert(u8str_rfind(&e, "") == 0);
    // not found
    assert(u8str_find(&s, "b") == U8STR_NPOS);
    assert(u8str_rfind(&s, "b") == U8STR_NPOS);
    assert(u8str_find(&s, U8STR("\u00f2")) == U8STR_NPOS); // C3 B2, shares C3
    assert(u8str_rfind(&s, U8STR("\u00f2")) == U8STR_NPOS);
    assert(u8str_find(&s, U8STR("\u20ad")) == U8STR_NPOS); // E2 82 AD, shares E2 82
    assert(u8str_rfind(&s, U8STR("\u20ad")) == U8STR_NPOS);
    assert(u8str_find(&s, U8STR("\u00f1a")) == U8STR_NPOS);
    assert(u8str_rfind(&s, U8STR("\u00f1a")) == U8STR_NPOS);
    assert(u8str_find(&s, U8STR("\U0001F600\U0001F600")) == U8STR_NPOS);
    assert(u8str_find(&e, "a") == U8STR_NPOS);
    assert(u8str_rfind(&e, "a") == U8STR_NPOS);
    assert(u8str_find(&e, U8STR("\u20ac")) == U8STR_NPOS);
    {
        // longer than the string
        u8str l = u8str_copy(&s);
        u8str_push_back(&l, 0x61);
        assert(u8str_find(&s, u8str_c_str(&l)) == U8STR_NPOS);
        assert(u8str_rfind(&s, u8str_c_str(&l)) == U8STR_NPOS);
        assert(u8str_find(&l, u8str_c_str(&s)) == 0);
        assert(u8str_rfind(&l, u8str_c_str(&s)) == 0);
        u8str_free(&l);
    }
    assert(U8STR_NPOS == SIZE_MAX);

    // An ill-formed needle is repaired: a part of a character is U+FFFD, and
    // does not match the bytes of a character
    assert(u8str_find(&s, "\xC3") == U8STR_NPOS);
    assert(u8str_rfind(&s, "\xC3") == U8STR_NPOS);
    assert(u8str_find(&s, "\xB1") == U8STR_NPOS);
    assert(u8str_rfind(&s, "\xB1") == U8STR_NPOS);
    assert(u8str_find(&s, "\xE2\x82") == U8STR_NPOS);
    assert(u8str_find(&s, "\x82\xAC") == U8STR_NPOS);
    assert(u8str_find(&s, "\xF0\x9F\x98") == U8STR_NPOS);
    assert(u8str_rfind(&s, "\x9F\x98\x80") == U8STR_NPOS);
    assert(u8str_find(&s, "\xFF") == U8STR_NPOS);
    assert(u8str_find(&s, "\xB1\xE2") == U8STR_NPOS);
    assert(u8str_find_first_of(&s, "\xC3") == U8STR_NPOS);
    assert(u8str_find_last_of(&s, "\xB1\x80\x9F\xE2\xF0") == U8STR_NPOS);
    assert(u8str_find_first_not_of(&s, "\xC3\xB1\x80") == 0); // n-tilde, U+FFFD
    assert(u8str_find_first_not_of(&s, "a\xC3\xB1\x80") == 3);
    {
        u8str r = u8str_init("a\xFFz\x80\xC3\xB1"); // a U+FFFD z U+FFFD n-tilde
        assert(r.size == 10);
        assert(u8str_find(&r, "\xFF") == 1);
        assert(u8str_find(&r, "\xC3") == 1); // any ill-formed subpart is U+FFFD
        assert(u8str_rfind(&r, "\xFF") == 5);
        assert(u8str_rfind(&r, "\xE2\x82") == 5);
        assert(u8str_find(&r, FFFD) == 1);
        assert(u8str_find(&r, "\xFFz") == 1);
        assert(u8str_find(&r, "z\xF5") == 4);
        assert(u8str_find(&r, "z\xF5\xC3\xB1") == 4);
        assert(u8str_find(&r, "\xC0\xC3\xB1") == 5);
        assert(u8str_find(&r, "\xFF\xFF") == U8STR_NPOS);
        assert(u8str_find_first_of(&r, "\xFF") == 1);
        assert(u8str_find_last_of(&r, "\xFF") == 5);
        assert(u8str_find_first_of(&r, "\xC3") == 1); // not the n-tilde at 8
        assert(u8str_find_last_of(&r, "\xC3") == 5);
        assert(u8str_find_first_not_of(&r, "a\xFE") == 4);
        assert(u8str_find_last_not_of(&r, "\xC3\xB1\xFE") == 4);
        assert(u8str_find_last_not_of(&r, "\xC3\xB1") == 5);
        assert(u8str_find_cp(&r, 0xFFFD) == 1);
        assert(u8str_count(&r, 0xFFFD) == 2);
        u8str_free(&r);
    }

    // the _of searches: sets of code points, not of bytes
    assert(u8str_find_first_of(&s, "a") == 0);
    assert(u8str_find_last_of(&s, "a") == 10);
    assert(u8str_find_first_of(&s, U8STR("\u20ac\u00f1")) == 1);
    assert(u8str_find_last_of(&s, U8STR("\u20ac\u00f1")) == 13);
    assert(u8str_find_first_of(&s, U8STR("x\U0001F600y\u20ac")) == 3);
    assert(u8str_find_last_of(&s, U8STR("x\U0001F600y\u20ac")) == 16);
    assert(u8str_find_first_of(&s, U8STR("\U0001F600")) == 6);
    assert(u8str_find_last_of(&s, U8STR("\U0001F600")) == 16);
    assert(u8str_find_last_of(&s, U8STR("\u00f1")) == 11);
    assert(u8str_find_first_not_of(&s, "a") == 1);
    assert(u8str_find_first_not_of(&s, U8STR("\u00f1a")) == 3);
    assert(u8str_find_first_not_of(&s, U8STR("\u20aca\u00f1")) == 6);
    assert(u8str_find_first_not_of(&s, U8STR("\U0001F600\u20aca\u00f1")) == U8STR_NPOS);
    assert(u8str_find_last_not_of(&s, "a") == 16);
    assert(u8str_find_last_not_of(&s, U8STR("\U0001F600")) == 13);
    assert(u8str_find_last_not_of(&s, U8STR("\U0001F600\u20ac")) == 11);
    assert(u8str_find_last_not_of(&s, U8STR("\u00f1\U0001F600\u20ac")) == 10);
    assert(u8str_find_last_not_of(&s, U8STR("\u00f1\U0001F600a\u20ac")) == U8STR_NPOS);
    // code points which share bytes with the ones in the string
    //   U+00F2 C3 B2, U+00B1 C2 B1, U+20AD E2 82 AD, U+2C82 E2 B2 82, U+1F601 F0 9F 98 81,
    //   U+0131 C4 B1, U+00C3 C3 83, U+0080 C2 80, U+20000 F0 A0 80 80, U+1F8C0 F0 9F A3 80
    assert(u8str_find_first_of(&s, U8STR("\u00f2\u00b1\u20ad\u2c82\U0001F601\u0131\u00c3" "\xC2\x80")) == U8STR_NPOS);
    assert(u8str_find_last_of(&s, U8STR("\u00f2\u00b1\u20ad\u2c82\U0001F601\u0131\u00c3" "\xC2\x80")) == U8STR_NPOS);
    assert(u8str_find_first_of(&s, U8STR("\U00020000\U0001F8C0")) == U8STR_NPOS);
    assert(u8str_find_first_not_of(&s, U8STR("\u00f2\u00b1\u20ad\u2c82\U0001F601\u0131\u00c3" "\xC2\x80")) == 0);
    assert(u8str_find_first_not_of(&s, U8STR("a\u00f2\u00b1\u0131\u00c3")) == 1);
    assert(u8str_find_first_not_of(&s, U8STR("a\u00f1\u20ad\u2c82")) == 3);
    assert(u8str_find_first_not_of(&s, U8STR("a\u00f1\u20ac\U0001F601\U0001F8C0")) == 6);
    assert(u8str_find_last_not_of(&s, U8STR("\U0001F601\U0001F8C0\U00020000")) == 16);
    assert(u8str_find_last_not_of(&s, U8STR("\U0001F600\u20ad\u2c82")) == 13);
    assert(u8str_find_last_not_of(&s, U8STR("\U0001F600\u20ac\u00f2\u00b1\u0131\u00c3")) == 11);
    // the empty set, the empty string
    assert(u8str_find_first_of(&s, "") == U8STR_NPOS);
    assert(u8str_find_last_of(&s, "") == U8STR_NPOS);
    assert(u8str_find_first_not_of(&s, "") == 0);
    assert(u8str_find_last_not_of(&s, "") == 16);
    assert(u8str_find_first_of(&e, "a") == U8STR_NPOS);
    assert(u8str_find_last_of(&e, "a") == U8STR_NPOS);
    assert(u8str_find_first_not_of(&e, "a") == U8STR_NPOS);
    assert(u8str_find_last_not_of(&e, "a") == U8STR_NPOS);
    assert(u8str_find_first_of(&e, "") == U8STR_NPOS);
    assert(u8str_find_last_of(&e, "") == U8STR_NPOS);
    assert(u8str_find_first_not_of(&e, "") == U8STR_NPOS);
    assert(u8str_find_last_not_of(&e, "") == U8STR_NPOS);

    // no normalization: exact code point sequences
    {
        u8str a = u8str_init(U8STR("x\u00c5y"));
        u8str b = u8str_init(U8STR("xA\u030ay"));
        assert(u8str_find(&a, U8STR("A\u030a")) == U8STR_NPOS);
        assert(u8str_rfind(&a, U8STR("A\u030a")) == U8STR_NPOS);
        assert(u8str_find(&a, U8STR("\u00c5")) == 1);
        assert(u8str_find(&b, U8STR("\u00c5")) == U8STR_NPOS);
        assert(u8str_find(&b, U8STR("A\u030a")) == 1);
        assert(u8str_find(&b, "A") == 1); // code points, not grapheme clusters
        assert(u8str_find_cp(&a, 0x41) == U8STR_NPOS);
        assert(u8str_find_cp(&b, 0xC5) == U8STR_NPOS);
        assert(u8str_find_cp(&b, 0x30A) == 2);
        assert(u8str_count(&a, 0xC5) == 1);
        assert(u8str_count(&b, 0xC5) == 0);
        assert(u8str_find_first_of(&a, U8STR("A\u030a")) == U8STR_NPOS);
        assert(u8str_find_first_of(&b, U8STR("\u00c5")) == U8STR_NPOS);
        assert(u8str_find_first_of(&b, U8STR("\u030a")) == 2);
        // and searching did not normalize them either
        assert(is(&a, "x\xC3\x85y"));
        assert(is(&b, "xA\xCC\x8Ay"));
        u8str_free(&a);
        u8str_free(&b);
    }
    assert(is(&s, "a\xC3\xB1\xE2\x82\xAC\xF0\x9F\x98\x80" "a\xC3\xB1\xE2\x82\xAC\xF0\x9F\x98\x80"));
    u8str_free(&s);
    u8str_free(&e);
}

// --- iterator

static void test_iterator(void)
{
    static const char32_t cps[] = {0x61, 0xE9, 0x20AC, 0x1F600, 0x7A};
    static const size_t offsets[] = {0, 1, 3, 6, 10};
    u8str s = u8str_init(U8STR("a\u00e9\u20ac\U0001F600z"));
    u8str e = u8str_init("");
    size_t i = 0;
    u8str_it it;

    u8str_foreach(&s, each)
    {
        assert(i < 5);
        assert(u8str_it_cp(&each) == cps[i]);
        assert(u8str_it_index(&each) == offsets[i]);
        assert(each.ref == s.vector + offsets[i]);
        assert(each.container == &s);
        assert(u8str_at(&s, u8str_it_index(&each)) == cps[i]);
        i++;
    }
    assert(i == 5);

    it = u8str_begin(&s);
    assert(!u8str_it_done(&it));
    assert(u8str_it_index(&it) == 0);
    assert(u8str_it_cp(&it) == 0x61);
    for (i = 0; i < 5; i++)
    {
        assert(!u8str_it_done(&it));
        assert(u8str_it_cp(&it) == cps[i]);
        u8str_it_next(&it);
    }
    assert(u8str_it_done(&it));
    assert(u8str_it_index(&it) == s.size);

    // backward
    it = u8str_end(&s);
    assert(u8str_it_done(&it));
    assert(u8str_it_index(&it) == s.size);
    for (i = 5; i-- > 0;)
    {
        u8str_it_prev(&it);
        assert(u8str_it_cp(&it) == cps[i]);
        assert(u8str_it_index(&it) == offsets[i]);
    }
    assert(u8str_it_index(&it) == 0);
    // and forth and back
    u8str_it_next(&it);
    u8str_it_next(&it);
    assert(u8str_it_cp(&it) == 0x20AC);
    u8str_it_prev(&it);
    assert(u8str_it_cp(&it) == 0xE9);
    assert(u8str_it_index(&it) == 1);
    // back from the forward end
    it = u8str_begin(&s);
    while (!u8str_it_done(&it))
        u8str_it_next(&it);
    u8str_it_prev(&it);
    assert(u8str_it_cp(&it) == 0x7A);
    assert(u8str_it_index(&it) == 10);
    assert(!u8str_it_done(&it));
    u8str_it_next(&it);
    assert(u8str_it_done(&it));

    // the positions of the iterator are positions for the methods
    it = u8str_begin(&s);
    u8str_it_next(&it);
    u8str_it_next(&it);
    u8str_erase(&s, u8str_it_index(&it));
    assert(is(&s, "a\xC3\xA9\xF0\x9F\x98\x80z"));

    it = u8str_begin(&e);
    assert(u8str_it_done(&it));
    assert(u8str_it_index(&it) == 0);
    it = u8str_end(&e);
    assert(u8str_it_done(&it));
    i = 0;
    u8str_foreach(&e, each)
    {
        (void)each;
        i++;
    }
    assert(i == 0);
    u8str_free(&s);
    u8str_free(&e);

    ASSERTS(u8str x = u8str_init("a"); u8str_it xi = u8str_end(&x); u8str_it_next(&xi));
    ASSERTS(u8str x = u8str_init("a"); u8str_it xi = u8str_end(&x); u8str_it_cp(&xi));
    ASSERTS(u8str x = u8str_init("a"); u8str_it xi = u8str_begin(&x); u8str_it_prev(&xi));
}

// --- normalization

// all canonically equivalent: equal, same hash, different bytes
static void equivalent(const char *x, const char *y)
{
    u8str a = u8str_init(x);
    u8str b = u8str_init(y);
    u8str nfc, nfd;
    assert(strcmp(x, y) != 0);
    assert(!u8str_equal_bytes(&a, &b));
    assert(!u8str_equal_bytes(&b, &a));
    assert(u8str_compare_bytes(&a, &b) != 0);
    assert(u8str_compare_bytes(&a, &b) == -u8str_compare_bytes(&b, &a));
    assert(sign(u8str_compare_bytes(&a, &b)) == sign(strcmp(x, y)));
    assert(u8str_equal(&a, &b));
    assert(u8str_equal(&b, &a));
    assert(u8str_key_compare(&a, &b) == 0);
    assert(u8str_key_compare(&b, &a) == 0);
    assert(u8str_compare(&a, y) == 0);
    assert(u8str_compare(&b, x) == 0);
    assert(u8str_hash(&a) == u8str_hash(&b));
    // the stored bytes do not change
    assert(is(&a, x));
    assert(is(&b, y));
    // one NFC, one NFD form
    nfc = u8str_normalized(&a, U8STR_NFC);
    nfd = u8str_normalized(&b, U8STR_NFC);
    assert(u8str_equal_bytes(&nfc, &nfd));
    assert(u8str_is_normalized(&nfc, U8STR_NFC));
    assert(u8str_is_normalized(&a, U8STR_NFC) == u8str_equal_bytes(&a, &nfc));
    assert(u8str_is_normalized(&b, U8STR_NFC) == u8str_equal_bytes(&b, &nfc));
    assert(u8str_equal(&nfc, &a) && u8str_equal(&b, &nfc));
    assert(u8str_hash(&nfc) == u8str_hash(&a));
    u8str_free(&nfc);
    u8str_free(&nfd);
    nfc = u8str_normalized(&a, U8STR_NFD);
    nfd = u8str_normalized(&b, U8STR_NFD);
    assert(u8str_equal_bytes(&nfc, &nfd));
    assert(u8str_is_normalized(&nfd, U8STR_NFD));
    assert(u8str_is_normalized(&a, U8STR_NFD) == u8str_equal_bytes(&a, &nfd));
    assert(u8str_is_normalized(&b, U8STR_NFD) == u8str_equal_bytes(&b, &nfd));
    assert(u8str_equal(&nfd, &a) && u8str_equal(&b, &nfd));
    assert(u8str_hash(&nfd) == u8str_hash(&b));
    u8str_free(&nfc);
    u8str_free(&nfd);
    assert(is(&a, x));
    assert(is(&b, y));
    u8str_free(&a);
    u8str_free(&b);
}

// the form of `in` is exactly `expect`
static void normalizes(const char *in, enum u8str_norm form, const char *expect)
{
    u8str s = u8str_init(in);
    u8str n = u8str_normalized(&s, form);
    u8str again;
    assert(is(&n, expect));
    assert(is(&s, in)); // a new string
    assert(n.vector != s.vector);
    assert(u8str_is_normalized(&n, form));
    assert(u8str_is_normalized(&s, form) == (strcmp(in, expect) == 0));
    assert(is(&s, in));
    again = u8str_normalized(&n, form); // idempotent
    assert(is(&again, expect));
    u8str_free(&again);
    // in place
    u8str_hash(&s); // caches the NFC form
    u8str_normalize(&s, form);
    assert(is(&s, expect));
    assert(u8str_is_normalized(&s, form));
    assert(u8str_equal_bytes(&s, &n));
    assert(u8str_equal(&s, &n));
    assert(u8str_hash(&s) == u8str_hash(&n));
    u8str_normalize(&s, form);
    assert(is(&s, expect));
    u8str_free(&s);
    u8str_free(&n);
}

static void test_normalization(void)
{
    // U+00C5 A WITH RING ABOVE, A + U+030A COMBINING RING ABOVE, U+212B ANGSTROM SIGN
    static const char *const ring[] = {"\xC3\x85", "A\xCC\x8A", "\xE2\x84\xAB"};
    assert(strcmp(U8STR("\u00c5"), ring[0]) == 0);
    assert(strcmp(U8STR("A\u030a"), ring[1]) == 0);
    assert(strcmp(U8STR("\u212b"), ring[2]) == 0);
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < 3; j++)
            if (i != j)
                equivalent(ring[i], ring[j]);
    // inside of a string
    equivalent(U8STR("x\u00c5y\u00c5"), U8STR("xA\u030ay\u212b"));
    // U+2126 OHM SIGN, U+03A9 GREEK CAPITAL LETTER OMEGA: a singleton
    equivalent(U8STR("\u2126"), U8STR("\u03a9"));
    // Hangul: the syllable U+AC01, and its jamo U+1100 U+1161 U+11A8
#ifndef CTL_U8STR_LIBU8IDENT // libu8ident bug 1: precomposed Hangul syllables
    equivalent(U8STR("\uac01"), U8STR("\u1100\u1161\u11a8"));
    equivalent(U8STR("\uac01"), U8STR("\uac00\u11a8")); // LV + T
    equivalent(U8STR("\ud55c\uae00"), U8STR("\u1112\u1161\u11ab\u1100\u1173\u11af"));
#endif
    // reordering of combining marks: U+0307 DOT ABOVE (ccc 230), U+0323 DOT BELOW (ccc 220)
#ifndef CTL_U8STR_LIBU8IDENT // libu8ident bug 2: two marks which do not compose
    equivalent(U8STR("q\u0307\u0323"), U8STR("q\u0323\u0307"));
#endif
    equivalent(U8STR("\u1e0b\u0323"), U8STR("\u1e0d\u0307")); // d with dot above, with dot below
    equivalent(U8STR("d\u0307\u0323"), U8STR("\u1e0d\u0307"));
    equivalent(U8STR("d\u0323\u0307"), U8STR("\u1e0b\u0323"));
    // several marks
    equivalent(U8STR("\u1ee9"), U8STR("u\u031b\u0301")); // u with horn and acute
    equivalent(U8STR("\u1ee9"), U8STR("u\u0301\u031b"));
    equivalent(U8STR("\u1ee9"), U8STR("\u00fa\u031b"));
    equivalent(U8STR("\u1ee9"), U8STR("\u01b0\u0301"));
    // a composition exclusion: U+0958 DEVANAGARI LETTER QA stays decomposed in NFC
    equivalent(U8STR("\u0958"), U8STR("\u0915\u093c"));

    // not equivalent
    {
        static const char *const differ[][2] = {
            {"A", "\xC3\x85"},
            {"A", "a"},
            {"\xEF\xAC\x81", "fi"},         // U+FB01 LATIN SMALL LIGATURE FI: only compatible
            {"\xC2\xB2", "2"},              // U+00B2 SUPERSCRIPT TWO
            {"A\xCC\x8A", "A\xCC\x88"},     // ring, diaeresis
            {"a\xCC\x88\xCC\x8A", "a\xCC\x8A\xCC\x88"}, // same class 230: the order matters
            {"\xC3\x85", "\xC3\x85\xCC\x8A"},
            {"", "\xCC\x8A"},
            {"", " "},
        };
        for (size_t i = 0; i < sizeof differ / sizeof *differ; i++)
        {
            u8str a = u8str_init(differ[i][0]);
            u8str b = u8str_init(differ[i][1]);
            assert(!u8str_equal(&a, &b));
            assert(!u8str_equal(&b, &a));
            assert(!u8str_equal_bytes(&a, &b));
            assert(u8str_key_compare(&a, &b) != 0);
            assert(sign(u8str_key_compare(&a, &b)) == -sign(u8str_key_compare(&b, &a)));
            assert(sign(u8str_compare(&a, differ[i][1])) == sign(u8str_key_compare(&a, &b)));
            assert(u8str_compare_bytes(&a, &b) != 0);
            assert(u8str_hash(&a) != u8str_hash(&b)); // FNV-1a of short different strings
            assert(is(&a, differ[i][0]));
            assert(is(&b, differ[i][1]));
            u8str_free(&a);
            u8str_free(&b);
        }
    }

    // the order: code point order of the NFC forms
    {
        // in NFC order. With the NFD forms, or the stored bytes, the order would differ
        static const char *const sorted[] = {
            "",
            "A",
            "AB",
            "B",
            "Z",
            "a",
            "ab",
            "abc",
            "b",
            "\x7F",
            "A\xCC\x8A",            // U+00C5
            "\xE2\x84\xAB" "b",     // U+00C5 b
            "\xC3\x85\xCC\x8A",     // U+00C5 U+030A, not composed further
            "\xC3\x86",             // U+00C6
            "e\xCC\x81",            // U+00E9
            "\xC3\xA9" "a",
            "\xC3\xBF",             // U+00FF
            "\xC4\x80",             // U+0100
            "\xE2\x84\xA6\xCC\x81", // OHM SIGN + acute: U+038F
            "\xCE\xA9",             // U+03A9
            "\xCE\xB1",             // U+03B1
            "\xE1\x84\x80",         // U+1100
            "\xE2\x82\xAC",         // U+20AC
#ifndef CTL_U8STR_LIBU8IDENT // libu8ident bug 1: precomposed Hangul syllables
            "\xE1\x84\x80\xE1\x85\xA1\xE1\x86\xA8", // U+AC01
            "\xEA\xB0\x81" "a",     // U+AC01 a
#endif
            "\xEF\xAC\x81",         // U+FB01
            "\xEF\xBF\xBD",         // U+FFFD
            "\xF0\x90\x80\x80",     // U+10000
            "\xF0\x9F\x98\x80",     // U+1F600
            "\xF4\x8F\xBF\xBF",     // U+10FFFF
        };
        const size_t n = sizeof sorted / sizeof *sorted;
        for (size_t i = 0; i < n; i++)
            for (size_t j = 0; j < n; j++)
            {
                u8str a = u8str_init(sorted[i]);
                u8str b = u8str_init(sorted[j]);
                const int expect = i < j ? -1 : i > j;
                assert(sign(u8str_key_compare(&a, &b)) == expect);
                assert(sign(u8str_compare(&a, sorted[j])) == expect);
                assert(u8str_equal(&a, &b) == (i == j));
                assert((u8str_hash(&a) == u8str_hash(&b)) == (i == j));
                assert(sign(u8str_compare_bytes(&a, &b)) == sign(strcmp(sorted[i], sorted[j])));
                assert(u8str_equal_bytes(&a, &b) == (i == j));
                u8str_free(&a);
                u8str_free(&b);
            }
    }
    {
        // the stored bytes order differently than the NFC forms
        u8str a = u8str_init(U8STR("A\u030a")); // U+00C5 in NFC
        u8str b = u8str_init("B");
        u8str c = u8str_init(U8STR("\u212b")); // U+00C5 in NFC
        u8str d = u8str_init(U8STR("\u00e9"));
        assert(u8str_compare_bytes(&a, &b) < 0);
        assert(u8str_key_compare(&a, &b) > 0);
        assert(u8str_compare(&a, "B") > 0);
        assert(u8str_compare(&b, U8STR("A\u030a")) < 0);
        assert(u8str_compare_bytes(&c, &d) > 0);
        assert(u8str_key_compare(&c, &d) < 0);
        assert(u8str_compare(&c, U8STR("\u00e9")) < 0);
        assert(u8str_compare(&c, U8STR("e\u0301")) < 0);
        assert(u8str_compare(&d, U8STR("\u212b")) > 0);
        assert(u8str_compare(&d, U8STR("e\u0301")) == 0);
        assert(u8str_compare(&d, "") > 0);
        assert(is(&a, "A\xCC\x8A"));
        assert(is(&c, "\xE2\x84\xAB"));
        u8str_free(&a);
        u8str_free(&b);
        u8str_free(&c);
        u8str_free(&d);
    }

    // the four forms
    normalizes(U8STR("\u00c5"), U8STR_NFC, U8STR("\u00c5"));
    normalizes(U8STR("A\u030a"), U8STR_NFC, U8STR("\u00c5"));
    normalizes(U8STR("\u212b"), U8STR_NFC, U8STR("\u00c5"));
    normalizes(U8STR("\u00c5"), U8STR_NFD, U8STR("A\u030a"));
    normalizes(U8STR("A\u030a"), U8STR_NFD, U8STR("A\u030a"));
    normalizes(U8STR("\u212b"), U8STR_NFD, U8STR("A\u030a"));
    normalizes(U8STR("\u212b"), U8STR_NFKC, U8STR("\u00c5"));
    normalizes(U8STR("\u212b"), U8STR_NFKD, U8STR("A\u030a"));
    normalizes(U8STR("\u00c5"), U8STR_NFKC, U8STR("\u00c5"));
    normalizes(U8STR("\u00c5"), U8STR_NFKD, U8STR("A\u030a"));
    normalizes(U8STR("x\u212by\u00c5zA\u030a"), U8STR_NFC, U8STR("x\u00c5y\u00c5z\u00c5"));
    normalizes(U8STR("x\u212by\u00c5zA\u030a"), U8STR_NFD, U8STR("xA\u030ayA\u030azA\u030a"));
    normalizes(U8STR("\u2126"), U8STR_NFC, U8STR("\u03a9"));
    normalizes(U8STR("\u2126"), U8STR_NFD, U8STR("\u03a9"));
    normalizes(U8STR("\u1100\u1161\u11a8"), U8STR_NFD, U8STR("\u1100\u1161\u11a8"));
#ifndef CTL_U8STR_LIBU8IDENT // libu8ident bug 1: precomposed Hangul syllables
    normalizes(U8STR("\uac01"), U8STR_NFD, U8STR("\u1100\u1161\u11a8"));
    normalizes(U8STR("\uac01"), U8STR_NFC, U8STR("\uac01"));
    normalizes(U8STR("\u1100\u1161\u11a8"), U8STR_NFC, U8STR("\uac01"));
    normalizes(U8STR("\uac00\u11a8"), U8STR_NFC, U8STR("\uac01"));
    normalizes(U8STR("\uac01"), U8STR_NFKD, U8STR("\u1100\u1161\u11a8"));
    normalizes(U8STR("\u1100\u1161\u11a8"), U8STR_NFKC, U8STR("\uac01"));
#endif
    normalizes(U8STR("q\u0307\u0323"), U8STR_NFD, U8STR("q\u0323\u0307"));
#ifndef CTL_U8STR_LIBU8IDENT // libu8ident bug 2: two marks which do not compose
    normalizes(U8STR("q\u0307\u0323"), U8STR_NFC, U8STR("q\u0323\u0307"));
    normalizes(U8STR("q\u0323\u0307"), U8STR_NFC, U8STR("q\u0323\u0307"));
#endif
    normalizes(U8STR("\u1e0b\u0323"), U8STR_NFC, U8STR("\u1e0d\u0307"));
    normalizes(U8STR("\u1e0b\u0323"), U8STR_NFD, U8STR("d\u0323\u0307"));
    normalizes(U8STR("\u1e0d\u0307"), U8STR_NFC, U8STR("\u1e0d\u0307"));
    normalizes(U8STR("d\u0307\u0323"), U8STR_NFC, U8STR("\u1e0d\u0307"));
    normalizes(U8STR("\u0958"), U8STR_NFC, U8STR("\u0915\u093c"));
    normalizes(U8STR("\u0958"), U8STR_NFD, U8STR("\u0915\u093c"));
    // compatibility: lossy
    normalizes(U8STR("\ufb01"), U8STR_NFC, U8STR("\ufb01"));
    normalizes(U8STR("\ufb01"), U8STR_NFD, U8STR("\ufb01"));
    normalizes(U8STR("\ufb01"), U8STR_NFKC, "fi");
    normalizes(U8STR("\ufb01"), U8STR_NFKD, "fi");
    normalizes(U8STR("\u00b2"), U8STR_NFC, U8STR("\u00b2"));
    normalizes(U8STR("\u00b2"), U8STR_NFD, U8STR("\u00b2"));
    normalizes(U8STR("\u00b2"), U8STR_NFKC, "2");
    normalizes(U8STR("\u00b2"), U8STR_NFKD, "2");
    normalizes(U8STR("x\u00b2 \ufb01n"), U8STR_NFKC, "x2 fin");
    // UAX #15: U+1E9B LATIN SMALL LETTER LONG S WITH DOT ABOVE, U+0323
    normalizes(U8STR("\u1e9b\u0323"), U8STR_NFC, U8STR("\u1e9b\u0323"));
    normalizes(U8STR("\u1e9b\u0323"), U8STR_NFD, U8STR("\u017f\u0323\u0307"));
    normalizes(U8STR("\u1e9b\u0323"), U8STR_NFKC, U8STR("\u1e69"));
    normalizes(U8STR("\u1e9b\u0323"), U8STR_NFKD, U8STR("s\u0323\u0307"));
    // nothing to do
    {
        static const enum u8str_norm forms[] = {U8STR_NFD, U8STR_NFC, U8STR_NFKD, U8STR_NFKC,
#ifdef CTL_U8STR_LIBU8IDENT
                                               U8STR_FCD, U8STR_FCC,
#endif
        };
        for (size_t i = 0; i < sizeof forms / sizeof *forms; i++)
        {
            normalizes("", forms[i], "");
            normalizes("plain ASCII, in every form ~", forms[i], "plain ASCII, in every form ~");
            normalizes(U8STR("\u20ac \u03b1\u03b2 \U0001F600"), forms[i], U8STR("\u20ac \u03b1\u03b2 \U0001F600"));
        }
    }

    // is_normalized
    {
        u8str a = u8str_init(U8STR("\u00c5"));
        u8str b = u8str_init(U8STR("A\u030a"));
        u8str c = u8str_init(U8STR("\u212b"));
        u8str f = u8str_init(U8STR("\ufb01"));
        assert(u8str_is_normalized(&a, U8STR_NFC));
        assert(u8str_is_normalized(&a, U8STR_NFKC));
        assert(!u8str_is_normalized(&a, U8STR_NFD));
        assert(!u8str_is_normalized(&a, U8STR_NFKD));
        assert(!u8str_is_normalized(&b, U8STR_NFC));
        assert(!u8str_is_normalized(&b, U8STR_NFKC));
        assert(u8str_is_normalized(&b, U8STR_NFD));
        assert(u8str_is_normalized(&b, U8STR_NFKD));
        assert(!u8str_is_normalized(&c, U8STR_NFC));
        assert(!u8str_is_normalized(&c, U8STR_NFKC));
        assert(!u8str_is_normalized(&c, U8STR_NFD));
        assert(!u8str_is_normalized(&c, U8STR_NFKD));
        assert(u8str_is_normalized(&f, U8STR_NFC));
        assert(u8str_is_normalized(&f, U8STR_NFD));
        assert(!u8str_is_normalized(&f, U8STR_NFKC));
        assert(!u8str_is_normalized(&f, U8STR_NFKD));
        // repeated, with the cache
        assert(u8str_is_normalized(&a, U8STR_NFC));
        assert(!u8str_is_normalized(&b, U8STR_NFC));
        assert(!u8str_is_normalized(&c, U8STR_NFC));
        assert(is(&a, "\xC3\x85"));
        assert(is(&b, "A\xCC\x8A"));
        assert(is(&c, "\xE2\x84\xAB"));
        assert(is(&f, "\xEF\xAC\x81"));
        u8str_free(&a);
        u8str_free(&b);
        u8str_free(&c);
        u8str_free(&f);
    }

#ifdef CTL_U8STR_LIBU8IDENT
    // FCD: decomposed, not reordered. FCC: contiguous composition only.
    // Both stay canonically equivalent.
    {
        // no Hangul: libu8ident bug 1
        static const char *const in[] = {"\xC3\x85", "A\xCC\x8A", "\xE2\x84\xAB", "q\xCC\x87\xCC\xA3",
                                         "\xE1\xB8\x8B\xCC\xA3", "x\xC3\xA9y\xE2\x82\xAC"};
        static const enum u8str_norm forms[] = {U8STR_FCD, U8STR_FCC};
        for (size_t i = 0; i < sizeof in / sizeof *in; i++)
            for (int f = 0; f < 2; f++)
            {
                u8str s = u8str_init(in[i]);
                u8str n = u8str_normalized(&s, forms[f]);
                assert(is(&s, in[i]));
                check(&n);
                assert(u8str_equal(&s, &n));
                assert(u8str_hash(&s) == u8str_hash(&n));
                assert(u8str_is_normalized(&n, forms[f]));
                assert(u8str_is_normalized(&s, forms[f]) == u8str_equal_bytes(&s, &n));
                u8str_normalize(&s, forms[f]);
                assert(u8str_equal_bytes(&s, &n));
                check(&s);
                u8str_free(&s);
                u8str_free(&n);
            }
    }
    normalizes(U8STR("\u00c5"), U8STR_FCD, U8STR("A\u030a"));
    normalizes(U8STR("A\u030a"), U8STR_FCD, U8STR("A\u030a"));
    normalizes(U8STR("\u00c5"), U8STR_FCC, U8STR("\u00c5"));
    normalizes(U8STR("A\u030a"), U8STR_FCC, U8STR("\u00c5"));
    // and the next NFC is right again: the form is global state of libu8ident
    normalizes(U8STR("A\u030a"), U8STR_NFC, U8STR("\u00c5"));
    normalizes(U8STR("\u00c5"), U8STR_NFD, U8STR("A\u030a"));
#else
    // libunistring has no FCD and FCC: an assertion
    ASSERTS(u8str x = u8str_init("\xC3\x85"); u8str_normalized(&x, U8STR_FCD));
    ASSERTS(u8str x = u8str_init("\xC3\x85"); u8str_normalized(&x, U8STR_FCC));
    ASSERTS(u8str x = u8str_init("\xC3\x85"); u8str_normalize(&x, U8STR_FCD));
    ASSERTS(u8str x = u8str_init("\xC3\x85"); u8str_is_normalized(&x, U8STR_FCC));
#endif

    // the cache of the NFC form is dropped by every modification
    {
        u8str ring_x = u8str_init(U8STR("\u00c5x"));
        u8str a_ring = u8str_init(U8STR("\u00c5"));
        u8str s = u8str_init(U8STR("A\u030a"));
        const size_t hash = u8str_hash(&a_ring);
        const size_t hash_x = u8str_hash(&ring_x);
        assert(hash != hash_x);
#define CACHED(same, bytes)                                                                                            \
    assert(u8str_equal(&s, &a_ring) == same);                                                                          \
    assert((u8str_hash(&s) == hash) == same);                                                                          \
    assert(is(&s, bytes));                                                                                             \
    assert(u8str_equal(&s, &a_ring) == same)

        CACHED(true, "A\xCC\x8A");
        u8str_push_back(&s, 0x78);
        CACHED(false, "A\xCC\x8Ax");
        assert(u8str_equal(&s, &ring_x));
        assert(u8str_hash(&s) == hash_x);
        assert(u8str_compare(&s, U8STR("\u212bx")) == 0);
        u8str_pop_back(&s);
        CACHED(true, "A\xCC\x8A");
        u8str_pop_back(&s); // the ring
        CACHED(false, "A");
        assert(u8str_is_normalized(&s, U8STR_NFC));
        u8str_push_back(&s, 0x30A);
        CACHED(true, "A\xCC\x8A");
        assert(!u8str_is_normalized(&s, U8STR_NFC));
        u8str_insert(&s, 1, 0x323); // dot below, reordered before the ring
        CACHED(false, "A\xCC\xA3\xCC\x8A");
        assert(u8str_compare(&s, U8STR("\u1ea0\u030a")) == 0);
        u8str_erase(&s, 1);
        CACHED(true, "A\xCC\x8A");
        u8str_insert_str(&s, 0, "x");
        CACHED(false, "xA\xCC\x8A");
        u8str_erase_n(&s, 0, 1);
        CACHED(true, "A\xCC\x8A");
        u8str_append(&s, "x");
        CACHED(false, "A\xCC\x8Ax");
        assert(u8str_equal(&s, &ring_x));
        u8str_truncate(&s, 3);
        CACHED(true, "A\xCC\x8A");
        u8str_resize(&s, 4, 0x78);
        CACHED(false, "A\xCC\x8Ax");
        assert(u8str_hash(&s) == hash_x);
        u8str_resize(&s, 3, 0x78);
        CACHED(true, "A\xCC\x8A");
        u8str_replace(&s, 1, 2, U8STR("\u0308")); // diaeresis
        CACHED(false, "A\xCC\x88");
        assert(u8str_compare(&s, U8STR("\u00c4")) == 0);
        u8str_replace(&s, 0, 3, U8STR("\u212b"));
        CACHED(true, "\xE2\x84\xAB");
        u8str_str_push_back(&s, u8str_init("x"));
        CACHED(false, "\xE2\x84\xABx");
        assert(u8str_equal(&s, &ring_x));
        u8str_assign(&s, U8STR("A\u030a"));
        CACHED(true, "A\xCC\x8A");
        u8str_clear(&s);
        CACHED(false, "");
        assert(u8str_is_normalized(&s, U8STR_NFC));
        u8str_append(&s, U8STR("A\u030a"));
        CACHED(true, "A\xCC\x8A");
        u8str_normalize(&s, U8STR_NFD);
        CACHED(true, "A\xCC\x8A");
        u8str_normalize(&s, U8STR_NFC);
        CACHED(true, "\xC3\x85");
        assert(u8str_is_normalized(&s, U8STR_NFC));
        u8str_normalize(&s, U8STR_NFD);
        CACHED(true, "A\xCC\x8A");
        assert(!u8str_is_normalized(&s, U8STR_NFC));
        u8str_normalize(&s, U8STR_NFKD);
        CACHED(true, "A\xCC\x8A");
        u8str_normalize(&s, U8STR_NFKC);
        CACHED(true, "\xC3\x85");
        u8str_push_back(&s, 0x323); // composes with the A, below the ring
        CACHED(false, "\xC3\x85\xCC\xA3");
        assert(!u8str_is_normalized(&s, U8STR_NFC));
        assert(u8str_compare(&s, U8STR("\u1ea0\u030a")) == 0);
        {
            // a copy and a swap keep the right form
            u8str copy = u8str_copy(&s);
            u8str other = u8str_init(U8STR("e\u0301"));
            u8str e_acute = u8str_init(U8STR("\u00e9"));
            assert(u8str_equal(&copy, &s));
            assert(u8str_hash(&copy) == u8str_hash(&s));
            assert(u8str_equal(&other, &e_acute));
            u8str_swap(&s, &other);
            assert(u8str_equal(&s, &e_acute));
            assert(u8str_hash(&s) == u8str_hash(&e_acute));
            assert(!u8str_equal(&other, &e_acute));
            assert(u8str_equal(&other, &copy));
            assert(u8str_hash(&other) == u8str_hash(&copy));
            assert(is(&s, "e\xCC\x81"));
            assert(is(&other, "\xC3\x85\xCC\xA3"));
            u8str_free(&copy);
            u8str_free(&other);
            u8str_free(&e_acute);
        }
#undef CACHED
        u8str_free(&s);
        u8str_free(&a_ring);
        u8str_free(&ring_x);
    }

    // longer than any internal buffer of a backend
    {
#ifndef CTL_U8STR_LIBU8IDENT
        const char32_t third = 0xAC01; // 3 bytes, in NFD 3 code points of 3 bytes
        const size_t nfd_size = 9, nfd_length = 3;
#else // libu8ident bug 1: precomposed Hangul syllables
        const char32_t third = 0x1E0D; // 3 bytes, in NFD 2 code points of 1 and 2 bytes
        const size_t nfd_size = 3, nfd_length = 2;
#endif
        u8str s = u8str_init("");
        u8str d;
        for (int i = 0; i < 3000; i++)
            u8str_push_back(&s, i % 3 == 0 ? 0xC5 : i % 3 == 1 ? 0x212B : third);
        assert(s.size == 8000);
        d = u8str_normalized(&s, U8STR_NFD);
        assert(d.size == 1000 * (3 + 3 + nfd_size));
        assert(u8str_length(&d) == 1000 * (2 + 2 + nfd_length));
        assert(u8str_equal(&s, &d));
        assert(u8str_hash(&s) == u8str_hash(&d));
        assert(!u8str_is_normalized(&s, U8STR_NFC));
        u8str_normalize(&d, U8STR_NFC);
        assert(d.size == 1000 * (2 + 2 + 3));
        assert(u8str_length(&d) == 3000);
        assert(u8str_count(&d, 0xC5) == 2000);
        assert(u8str_count(&d, third) == 1000);
        check(&s);
        check(&d);
        u8str_free(&s);
        u8str_free(&d);
    }
}

// random sequences of characters which are stable since Unicode 3
static void test_random_normalization(void)
{
#ifndef CTL_U8STR_LIBU8IDENT // libu8ident bugs 1 and 2: Hangul, and sequences of marks
    static const char32_t pool[] = {0x41,   0x61,   0x65,   0x6F,   0x71,  0x73,   0x20,   0xC5,   0xE9,
                                    0xF6,   0x1E69, 0x1E0B, 0x1E0D, 0x1EE9, 0x1B0,  0x212B, 0x2126, 0x3A9,
                                    0x301,  0x308,  0x30A,  0x307,  0x323,  0x327,  0x31B,  0xAC00, 0xAC01,
                                    0x1100, 0x1161, 0x11A8, 0x20AC, 0x1F600};
    for (int loop = 0; loop < 500; loop++)
    {
        const int n = TEST_RAND(24);
        u8str s = u8str_init("");
        u8str c, d, dc, cd, kc, kd;
        for (int i = 0; i < n; i++)
            u8str_push_back(&s, pool[TEST_RAND((int)(sizeof pool / sizeof *pool))]);
        c = u8str_normalized(&s, U8STR_NFC);
        d = u8str_normalized(&s, U8STR_NFD);
        dc = u8str_normalized(&d, U8STR_NFC);
        cd = u8str_normalized(&c, U8STR_NFD);
        kc = u8str_normalized(&s, U8STR_NFKC);
        kd = u8str_normalized(&s, U8STR_NFKD);
        check(&c);
        check(&d);
        assert(u8str_equal_bytes(&dc, &c));
        assert(u8str_equal_bytes(&cd, &d));
        assert(c.size <= d.size);
        assert(u8str_length(&c) <= u8str_length(&d));
        assert(u8str_is_normalized(&c, U8STR_NFC));
        assert(u8str_is_normalized(&d, U8STR_NFD));
        assert(u8str_is_normalized(&kc, U8STR_NFKC));
        assert(u8str_is_normalized(&kd, U8STR_NFKD));
        assert(u8str_is_normalized(&kc, U8STR_NFC));
        assert(u8str_is_normalized(&kd, U8STR_NFD));
        assert(u8str_is_normalized(&s, U8STR_NFC) == u8str_equal_bytes(&s, &c));
        assert(u8str_is_normalized(&s, U8STR_NFD) == u8str_equal_bytes(&s, &d));
        assert(u8str_equal(&s, &c) && u8str_equal(&s, &d) && u8str_equal(&c, &d));
        assert(u8str_hash(&s) == u8str_hash(&c));
        assert(u8str_hash(&s) == u8str_hash(&d));
        assert(u8str_key_compare(&c, &d) == 0);
        // the order of any two is the byte order of their NFC forms, and antisymmetric
        {
            const int m = TEST_RAND(6);
            u8str t = u8str_init("");
            u8str tc;
            int cmp;
            for (int i = 0; i < m; i++)
                u8str_push_back(&t, pool[TEST_RAND((int)(sizeof pool / sizeof *pool))]);
            tc = u8str_normalized(&t, U8STR_NFC);
            cmp = sign(u8str_key_compare(&s, &t));
            assert(cmp == sign(u8str_compare_bytes(&c, &tc)));
            assert(cmp == sign(strcmp(u8str_c_str(&c), u8str_c_str(&tc))));
            assert(cmp == -sign(u8str_key_compare(&t, &s)));
            assert(cmp == sign(u8str_key_compare(&d, &t)));
            assert(cmp == sign(u8str_compare(&s, u8str_c_str(&t))));
            assert((cmp == 0) == u8str_equal(&s, &t));
            assert((cmp == 0) == (u8str_hash(&s) == u8str_hash(&t)));
            u8str_free(&t);
            u8str_free(&tc);
        }
        u8str_free(&s);
        u8str_free(&c);
        u8str_free(&d);
        u8str_free(&dc);
        u8str_free(&cd);
        u8str_free(&kc);
        u8str_free(&kd);
    }
#endif
}

// --- random valid strings

static char32_t random_cp(void)
{
    char32_t cp;
    switch (TEST_RAND(4))
    {
    case 0: return 1 + (char32_t)TEST_RAND(0x7F);
    case 1: return 0x80 + (char32_t)TEST_RAND(0x780);
    case 2:
        cp = 0x800 + (char32_t)TEST_RAND(0xF800);
        return cp >= 0xD800 && cp <= 0xDFFF ? cp + 0x800 : cp; // no surrogate
    default: return 0x10000 + (char32_t)TEST_RAND(0x100000);
    }
}

#define RANDOM_MAX 400

static void test_random(void)
{
    static char32_t cps[RANDOM_MAX + 1];
    static size_t offsets[RANDOM_MAX + 2];
    static unsigned char expect[4 * RANDOM_MAX + 8];
    check_nfc = RANDOM_NORMALIZATION;
    for (int loop = 0; loop < 300; loop++)
    {
        // some longer than the default maxlength of libu8ident
        const size_t n = (size_t)TEST_RAND(loop % 10 ? 40 : RANDOM_MAX);
        size_t size = 0, i;
        u8str s = u8str_init("");
        u8str_it it;
        for (i = 0; i < n; i++)
        {
            cps[i] = random_cp();
            offsets[i] = size;
            size += ref_encode(cps[i], expect + size);
            u8str_push_back(&s, cps[i]);
            assert(s.size == size);
            assert(s.vector[s.size] == '\0');
            assert(u8str_back(&s) == cps[i]);
        }
        offsets[n] = size;
        expect[size] = '\0';
        assert(is(&s, (const char *)expect));
        assert(u8str_is_valid_utf8(u8str_c_str(&s)));
        assert(u8str_length(&s) == n);
        assert(u8str_utf8_length(u8str_c_str(&s)) == n);
        assert(u8str_size(&s) == size);
        assert(s.vector[s.size] == '\0');

        // round trip, forward and backward
        i = 0;
        u8str_foreach(&s, each)
        {
            assert(i < n);
            assert(u8str_it_cp(&each) == cps[i]);
            assert(u8str_it_index(&each) == offsets[i]);
            i++;
        }
        assert(i == n);
        it = u8str_end(&s);
        for (i = n; i-- > 0;)
        {
            u8str_it_prev(&it);
            assert(u8str_it_cp(&it) == cps[i]);
            assert(u8str_it_index(&it) == offsets[i]);
        }
        assert(u8str_it_index(&it) == 0);

        // every byte position
        i = 0;
        for (size_t pos = 0; pos <= size; pos++)
        {
            if (pos == offsets[i + 1] && i < n)
                i++;
            // now offsets[i] <= pos, and pos < offsets[i + 1] or i == n
            assert(u8str_is_char_boundary(&s, pos) == (pos == offsets[i]));
            assert(u8str_floor_char_boundary(&s, pos) == offsets[i]);
            assert(u8str_ceil_char_boundary(&s, pos) == (pos == offsets[i] ? pos : offsets[i + 1]));
            if (pos == offsets[i] && i < n)
                assert(u8str_at(&s, pos) == cps[i]);
        }

        if (n)
        {
            const size_t j = (size_t)TEST_RAND((int)n);
            const size_t k = j + (size_t)TEST_RAND((int)(n - j));
            const char32_t cp = cps[j];
            size_t first = j, count = 0;
            unsigned char one[5];
            u8str sub, copy;
            for (i = n; i-- > 0;)
                if (cps[i] == cp)
                {
                    first = i;
                    count++;
                }
            assert(u8str_front(&s) == cps[0]);
            assert(u8str_back(&s) == cps[n - 1]);
            assert(u8str_find_cp(&s, cp) == offsets[first]);
            assert(u8str_count(&s, cp) == count);
            one[ref_encode(cp, one)] = '\0';
            assert(u8str_find(&s, (const char *)one) == offsets[first]);
            assert(u8str_find_first_of(&s, (const char *)one) == offsets[first]);
            assert(u8str_rfind(&s, (const char *)one) == u8str_find_last_of(&s, (const char *)one));
            assert(u8str_rfind(&s, (const char *)one) >= offsets[j]);

            // the part j..k
            sub = u8str_substr(&s, offsets[j], offsets[k] - offsets[j]);
            assert(sub.size == offsets[k] - offsets[j]);
            assert(memcmp(sub.vector, expect + offsets[j], sub.size) == 0);
            assert(u8str_length(&sub) == k - j);
            check(&sub);
            assert(u8str_find(&s, u8str_c_str(&sub)) <= offsets[j]);
            assert(u8str_rfind(&s, u8str_c_str(&sub)) >= offsets[j]);
            assert(u8str_find_first_not_of(&sub, u8str_c_str(&s)) == U8STR_NPOS);
            assert(u8str_find_last_not_of(&sub, u8str_c_str(&sub)) == U8STR_NPOS);

            // erase it, and insert it again
            copy = u8str_copy(&s);
            u8str_erase_n(&copy, offsets[j], sub.size);
            assert(copy.size == size - sub.size);
            assert(u8str_length(&copy) == n - (k - j));
            assert(memcmp(copy.vector, expect, offsets[j]) == 0);
            assert(memcmp(copy.vector + offsets[j], expect + offsets[k], size - offsets[k] + 1) == 0);
            check(&copy);
            u8str_insert_str(&copy, offsets[j], u8str_c_str(&sub));
            assert(is(&copy, (const char *)expect));
            // erase one code point, and insert it again
            u8str_erase(&copy, offsets[j]);
            assert(copy.size == size - (offsets[j + 1] - offsets[j]));
            assert(u8str_length(&copy) == n - 1);
            assert(u8str_count(&copy, cp) == count - 1);
            check(&copy);
            u8str_insert(&copy, offsets[j], cp);
            assert(is(&copy, (const char *)expect));
            // replace the part by itself, and the rest by nothing
            u8str_replace(&copy, offsets[j], sub.size, u8str_c_str(&sub));
            assert(is(&copy, (const char *)expect));
            u8str_replace(&copy, offsets[k], U8STR_NPOS, "");
            u8str_replace(&copy, 0, offsets[j], "");
            assert(u8str_equal_bytes(&copy, &sub));
            check(&copy);
            // and build it again
            u8str_assign(&copy, "");
            u8str_str_push_back(&copy, u8str_substr(&s, 0, offsets[j]));
            u8str_str_push_back(&copy, sub);
            u8str_append(&copy, (const char *)expect + offsets[k]);
            assert(is(&copy, (const char *)expect));
            // cut at a byte limit
            {
                const size_t limit = (size_t)TEST_RAND((int)size + 2);
                const size_t cut = u8str_floor_char_boundary(&copy, limit);
                assert(cut <= limit && cut <= size);
                assert(limit >= size || limit - cut < 4);
                u8str_truncate(&copy, cut);
                assert(copy.size == cut);
                assert(memcmp(copy.vector, expect, cut) == 0);
                check(&copy);
            }
            u8str_free(&copy);

            // pop them all
            for (i = n; i-- > 0;)
            {
                assert(u8str_back(&s) == cps[i]);
                u8str_pop_back(&s);
                assert(s.size == offsets[i]);
                assert(s.vector[s.size] == '\0');
            }
        }
        assert(is(&s, ""));
        assert(u8str_empty(&s));
        u8str_free(&s);
    }
    check_nfc = true;
}

// --- the rest

static void test_synopsis(void)
{
    u8str s = u8str_init(U8STR("Gru\u00df"));
    u8str a, b;
    u8str_push_back(&s, 0x1F600);
    assert(u8str_length(&s) == 5);
    assert(s.size == 9);
    assert(u8str_at(&s, 3) == 0xdf);
    assert(u8str_is_char_boundary(&s, 5));
    assert(!u8str_is_char_boundary(&s, 4));
    assert(is(&s, "Gru\xC3\x9F\xF0\x9F\x98\x80"));

    a = u8str_init(U8STR("\u00c5"));
    b = u8str_init(U8STR("A\u030a"));
    assert(u8str_equal(&a, &b));
    assert(!u8str_equal_bytes(&a, &b));

    u8str_free(&s);
    u8str_free(&a);
    u8str_free(&b);

    assert(strcmp(U8STR("Gr\u00fc\u00df"), "Gr\xC3\xBC\xC3\x9F") == 0);
    assert(strcmp(U8STR("abc"), "abc") == 0);
    assert(strcmp(U8STR(""), "") == 0);
    assert(sizeof(char8_t) == 1);
    assert(sizeof(char32_t) >= 4);
    assert(strlen(CTL_U8STR_BACKEND) > 0);
    assert(U8STR_NORM_NONE == 0);
}

static void test_container(void)
{
    u8str s = u8str_init("");
    u8str t, c;
    size_t capacity;

    // capacity, in bytes
    assert(u8str_empty(&s));
    assert(u8str_size(&s) == 0);
    assert(u8str_length(&s) == 0);
    assert(strcmp(u8str_c_str(&s), "") == 0);
    assert(u8str_max_size() >= SIZE_MAX / 4);
    assert(u8str_max_size() < SIZE_MAX);
    u8str_reserve(&s, 100);
    assert(u8str_capacity(&s) >= 100);
    assert(is(&s, ""));
    u8str_append(&s, U8STR("\u20ac\u20ac"));
    assert(!u8str_empty(&s));
    assert(u8str_size(&s) == 6);
    assert(u8str_length(&s) == 2);
    capacity = u8str_capacity(&s);
    assert(capacity >= 100);
    u8str_reserve(&s, 10); // never shrinks
    assert(u8str_capacity(&s) == capacity);
    u8str_reserve(&s, 0);
    assert(u8str_capacity(&s) == capacity);
    assert(is(&s, "\xE2\x82\xAC\xE2\x82\xAC"));
    {
        // no reallocation within the capacity
        const char8_t *data = u8str_data(&s);
        while (s.size + 4 <= capacity)
            u8str_push_back(&s, 0x1F600);
        assert(u8str_data(&s) == data);
        assert(u8str_capacity(&s) == capacity);
        check(&s);
        u8str_push_back(&s, 0x1F600); // grows
        u8str_push_back(&s, 0x1F600);
        assert(u8str_capacity(&s) > capacity);
        assert(u8str_capacity(&s) >= s.size);
        assert(u8str_count(&s, 0x1F600) == u8str_length(&s) - 2);
        check(&s);
    }
    u8str_reserve(&s, 4000);
    assert(u8str_capacity(&s) >= 4000);
    check(&s);
    c = u8str_copy(&s);
    u8str_shrink_to_fit(&s);
    assert(u8str_capacity(&s) >= s.size);
    assert(u8str_capacity(&s) < 4000);
    assert(u8str_equal_bytes(&s, &c));
    check(&s);
    u8str_shrink_to_fit(&s);
    assert(u8str_equal_bytes(&s, &c));
    u8str_push_back(&s, 0xE9); // and grows again
    u8str_pop_back(&s);
    assert(u8str_equal_bytes(&s, &c));
    check(&s);
    u8str_free(&c);

    // clear
    capacity = u8str_capacity(&s);
    u8str_clear(&s);
    assert(u8str_empty(&s));
    assert(u8str_size(&s) == 0);
    assert(u8str_length(&s) == 0);
    assert(is(&s, ""));
    assert(u8str_capacity(&s) <= capacity);
    u8str_clear(&s);
    assert(is(&s, ""));
    u8str_shrink_to_fit(&s);
    assert(is(&s, ""));
    u8str_push_back(&s, 0x20AC);
    assert(is(&s, "\xE2\x82\xAC"));

    // assign
    u8str_assign(&s, U8STR("Gr\u00fc\u00df"));
    assert(is(&s, "Gr\xC3\xBC\xC3\x9F"));
    u8str_assign(&s, "a longer one, longer than the short string before, and of plain ASCII");
    assert(is(&s, "a longer one, longer than the short string before, and of plain ASCII"));
    u8str_assign(&s, "a\xFFz");
    assert(is(&s, "a" FFFD "z"));
    u8str_assign(&s, "");
    assert(is(&s, ""));
    assert(u8str_empty(&s));
    u8str_assign(&s, U8STR("\u00e9"));
    assert(is(&s, "\xC3\xA9"));

    // copy: the same bytes, not the NFC form, and independent
    u8str_assign(&s, U8STR("A\u030a\u212b"));
    c = u8str_copy(&s);
    assert(c.vector != s.vector);
    assert(u8str_equal_bytes(&c, &s));
    assert(is(&c, "A\xCC\x8A\xE2\x84\xAB"));
    assert(u8str_equal(&c, &s)); // caches the NFC form of both
    u8str_free(&c);
    c = u8str_copy(&s); // with a cache
    assert(is(&c, "A\xCC\x8A\xE2\x84\xAB"));
    u8str_push_back(&c, 0x78);
    u8str_erase(&c, 0);
    assert(is(&c, "\xCC\x8A\xE2\x84\xABx"));
    assert(is(&s, "A\xCC\x8A\xE2\x84\xAB"));
    u8str_clear(&s);
    assert(is(&c, "\xCC\x8A\xE2\x84\xABx"));
    u8str_free(&c);
    c = u8str_copy(&s); // of the empty one
    assert(is(&c, ""));
    u8str_push_back(&c, 0x61);
    assert(is(&c, "a"));
    assert(is(&s, ""));
    u8str_free(&c);

    // swap
    u8str_assign(&s, U8STR("\u20acuro"));
    t = u8str_init("a much longer string, to have another capacity than the other one");
    {
        const char8_t *sdata = u8str_data(&s), *tdata = u8str_data(&t);
        const size_t scap = u8str_capacity(&s), tcap = u8str_capacity(&t);
        u8str_swap(&s, &t);
        assert(u8str_data(&s) == tdata && u8str_data(&t) == sdata);
        assert(u8str_capacity(&s) == tcap && u8str_capacity(&t) == scap);
    }
    assert(is(&t, "\xE2\x82\xACuro"));
    assert(is(&s, "a much longer string, to have another capacity than the other one"));
    assert(u8str_length(&t) == 4);
    u8str_swap(&s, &t);
    assert(is(&s, "\xE2\x82\xACuro"));
    u8str_swap(&s, &s);
    assert(is(&s, "\xE2\x82\xACuro"));
    u8str_clear(&t);
    u8str_swap(&s, &t); // with the empty one
    assert(is(&s, ""));
    assert(is(&t, "\xE2\x82\xACuro"));

    // append
    u8str_append(&s, "");
    assert(is(&s, ""));
    u8str_append(&s, "a");
    u8str_append(&s, U8STR("\u00e9\u20ac"));
    u8str_append(&s, "");
    u8str_append(&s, U8STR("\U0001F600"));
    assert(is(&s, "a\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80"));
    assert(u8str_length(&s) == 4);
    // two ill-formed halves do not make a character
    u8str_append(&s, "\xC3");
    u8str_append(&s, "\xA9");
    assert(is(&s, "a\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80" FFFD FFFD));
    // insert_str
    u8str_assign(&s, "ad");
    u8str_insert_str(&s, 1, U8STR("\u00df\u20ac"));
    assert(is(&s, "a\xC3\x9F\xE2\x82\xAC" "d"));
    u8str_insert_str(&s, 0, U8STR("\U0001F600"));
    assert(is(&s, "\xF0\x9F\x98\x80" "a\xC3\x9F\xE2\x82\xAC" "d"));
    u8str_insert_str(&s, s.size, "!"); // appends
    assert(is(&s, "\xF0\x9F\x98\x80" "a\xC3\x9F\xE2\x82\xAC" "d!"));
    u8str_insert_str(&s, 5, "");
    assert(is(&s, "\xF0\x9F\x98\x80" "a\xC3\x9F\xE2\x82\xAC" "d!"));
    u8str_insert_str(&s, 7, "\xE2\x82"); // between two characters, not merged with the next
    assert(is(&s, "\xF0\x9F\x98\x80" "a\xC3\x9F" FFFD "\xE2\x82\xAC" "d!"));

    // str_push_back: appends, and frees the other
    u8str_assign(&s, U8STR("\u00e9"));
    u8str_str_push_back(&s, t);
    assert(is(&s, "\xC3\xA9\xE2\x82\xACuro"));
    u8str_str_push_back(&s, u8str_init(""));
    assert(is(&s, "\xC3\xA9\xE2\x82\xACuro"));
    u8str_str_push_back(&s, u8str_copy(&s));
    assert(is(&s, "\xC3\xA9\xE2\x82\xACuro\xC3\xA9\xE2\x82\xACuro"));
    u8str_str_push_back(&s, u8str_init("\xFF"));
    assert(is(&s, "\xC3\xA9\xE2\x82\xACuro\xC3\xA9\xE2\x82\xACuro" FFFD));
    t = u8str_init("");
    u8str_str_push_back(&t, s); // to the empty one
    assert(is(&t, "\xC3\xA9\xE2\x82\xACuro\xC3\xA9\xE2\x82\xACuro" FFFD));
    assert(u8str_length(&t) == 11);

    // free
    u8str_free(&t);
    t = u8str_init(U8STR("A\u030a"));
    u8str_hash(&t); // with a cached NFC form
    u8str_free(&t);
}

// A string argument may be the string itself or a part of it
enum alias_op
{
    ALIAS_APPEND,
    ALIAS_INSERT,
    ALIAS_REPLACE,
    ALIAS_ASSIGN
};

// tight: capacity == size, so the string must be reallocated
static void aliased(const char *text, enum alias_op op, size_t pos, size_t count, size_t from, bool tight)
{
    char expect[256];
    const size_t size = strlen(text);
    const size_t end = count > size - pos ? size : pos + count;
    u8str s = u8str_init(text);
    const char *arg;
    assert(3 * size < sizeof expect);
    if (tight)
        u8str_shrink_to_fit(&s);
    else
        u8str_reserve(&s, 3 * size + 16); // moved in place
    u8str_hash(&s); // with the cache of its NFC form
    arg = u8str_c_str(&s) + from;
    switch (op)
    {
    case ALIAS_APPEND:
        snprintf(expect, sizeof expect, "%s%s", text, text + from);
        u8str_append(&s, arg);
        break;
    case ALIAS_INSERT:
        snprintf(expect, sizeof expect, "%.*s%s%s", (int)pos, text, text + from, text + pos);
        u8str_insert_str(&s, pos, arg);
        break;
    case ALIAS_REPLACE:
        snprintf(expect, sizeof expect, "%.*s%s%s", (int)pos, text, text + from, text + end);
        u8str_replace(&s, pos, count, arg);
        break;
    case ALIAS_ASSIGN:
        snprintf(expect, sizeof expect, "%s", text + from);
        u8str_assign(&s, arg);
        break;
    }
    assert(is(&s, expect));
    u8str_free(&s);
}

static void test_aliasing(void)
{
    static const char *const texts[] = {
        "a",
        "abc",
        "a\xC3\xA9\xE2\x82\xAC\xF0\x9F\x98\x80z",             // 1, 2, 3, 4, 1 bytes
        "A\xCC\x8A\xE2\x84\xAB\xC3\x85\xEF\xBF\xBD\xCC\xA3",  // not in NFC
        "a longer one, longer than the 15 bytes of a small string: \xF0\x9F\x98\x80\xF0\x9F\x98\x81!",
    };
    for (size_t t = 0; t < sizeof texts / sizeof *texts; t++)
    {
        const char *text = texts[t];
        const size_t size = strlen(text);
        u8str b = u8str_init(text); // for the boundaries only
        for (int tight = 0; tight < 2; tight++)
            for (size_t from = 0; from <= size; from++)
            {
                if (!u8str_is_char_boundary(&b, from))
                    continue;
                aliased(text, ALIAS_APPEND, 0, 0, from, tight);
                aliased(text, ALIAS_ASSIGN, 0, 0, from, tight);
                for (size_t pos = 0; pos <= size; pos++)
                {
                    if (!u8str_is_char_boundary(&b, pos))
                        continue;
                    aliased(text, ALIAS_INSERT, pos, 0, from, tight);
                    aliased(text, ALIAS_REPLACE, pos, U8STR_NPOS, from, tight);
                    for (size_t end = pos; end <= size; end++)
                        if (u8str_is_char_boundary(&b, end))
                            aliased(text, ALIAS_REPLACE, pos, end - pos, from, tight);
                }
            }
        u8str_free(&b);
    }
    {
        // the examples
        u8str s = u8str_init(U8STR("\u20acu"));
        u8str_shrink_to_fit(&s);
        u8str_append(&s, u8str_c_str(&s)); // doubles
        assert(is(&s, "\xE2\x82\xACu\xE2\x82\xACu"));
        u8str_shrink_to_fit(&s);
        u8str_append(&s, u8str_c_str(&s));
        u8str_append(&s, u8str_c_str(&s));
        assert(s.size == 32);
        assert(u8str_count(&s, 0x20AC) == 8);
        assert(u8str_length(&s) == 16);
        check(&s);
        u8str_assign(&s, U8STR("a\u00e9\u20ac"));
        u8str_shrink_to_fit(&s);
        u8str_replace(&s, 0, 1, u8str_c_str(&s) + 3); // with its own suffix
        assert(is(&s, "\xE2\x82\xAC\xC3\xA9\xE2\x82\xAC"));
        u8str_replace(&s, 3, 2, u8str_c_str(&s)); // with all of itself
        assert(is(&s, "\xE2\x82\xAC\xE2\x82\xAC\xC3\xA9\xE2\x82\xAC\xE2\x82\xAC"));
        u8str_insert_str(&s, 6, u8str_c_str(&s) + 6); // the tail before itself
        assert(is(&s, "\xE2\x82\xAC\xE2\x82\xAC\xC3\xA9\xE2\x82\xAC\xE2\x82\xAC\xC3\xA9\xE2\x82\xAC\xE2\x82\xAC"));
        u8str_assign(&s, u8str_c_str(&s)); // nothing
        assert(is(&s, "\xE2\x82\xAC\xE2\x82\xAC\xC3\xA9\xE2\x82\xAC\xE2\x82\xAC\xC3\xA9\xE2\x82\xAC\xE2\x82\xAC"));
        u8str_assign(&s, u8str_c_str(&s) + 19);
        assert(is(&s, "\xE2\x82\xAC"));
        u8str_append(&s, u8str_c_str(&s) + s.size); // its own end: the empty string
        assert(is(&s, "\xE2\x82\xAC"));
        u8str_assign(&s, u8str_c_str(&s) + s.size);
        assert(is(&s, ""));
        u8str_append(&s, u8str_c_str(&s));
        u8str_insert_str(&s, 0, u8str_c_str(&s));
        u8str_replace(&s, 0, U8STR_NPOS, u8str_c_str(&s));
        assert(is(&s, ""));
        u8str_free(&s);
    }
}

// init_n (NULL, 0), and U8STR_NORM_NONE
static void test_none(void)
{
    static const char *const texts[] = {
        "",
        "plain ASCII",
        "\xC3\x85",                               // in NFC
        "A\xCC\x8A",                              // in NFD
        "\xE2\x84\xAB",                           // in none of them
        "q\xCC\x87\xCC\xA3",                      // not reordered
        "\xEF\xAC\x81\xC2\xB2",                   // compatibility characters
        "\xEA\xB0\x81\xE1\x84\x80\xE1\x85\xA1\xE1\x86\xA8", // Hangul: no backend is asked
        "a\xEF\xBF\xBD\xF0\x9F\x98\x80",
    };
    u8str s = u8str_init_n(NULL, 0);
    assert(s.vector);
    assert(u8str_empty(&s));
    assert(u8str_size(&s) == 0);
    assert(u8str_length(&s) == 0);
    assert(strcmp(u8str_c_str(&s), "") == 0);
    assert(is(&s, ""));
    u8str_push_back(&s, 0x20AC); // and usable
    assert(is(&s, "\xE2\x82\xAC"));
    u8str_free(&s);

    for (size_t i = 0; i < sizeof texts / sizeof *texts; i++)
    {
        u8str n;
        s = u8str_init(texts[i]);
        assert(u8str_is_normalized(&s, U8STR_NORM_NONE));
        n = u8str_normalized(&s, U8STR_NORM_NONE);
        assert(n.vector != s.vector);
        assert(u8str_equal_bytes(&n, &s));
        assert(n.size == strlen(texts[i]) && memcmp(n.vector, texts[i], n.size + 1) == 0);
        assert(u8str_is_normalized(&n, U8STR_NORM_NONE));
        u8str_push_back(&n, 0x78); // a copy
        assert(s.size == strlen(texts[i]) && memcmp(s.vector, texts[i], s.size + 1) == 0);
        u8str_free(&n);
        u8str_normalize(&s, U8STR_NORM_NONE);
        assert(s.size == strlen(texts[i]) && memcmp(s.vector, texts[i], s.size + 1) == 0);
        assert(u8str_is_normalized(&s, U8STR_NORM_NONE));
        check(&s); // the cache is right after it
        u8str_normalize(&s, U8STR_NORM_NONE); // and with a cache
        assert(is(&s, texts[i]));
        u8str_free(&s);
    }
}

int main(void)
{
    INIT_SRAND;
    (void)seed;
    test_synopsis();
    test_validation();
    test_random_bytes();
    test_code_points();
    test_positions();
    test_searches();
    test_iterator();
    test_normalization();
    test_random_normalization();
    test_random();
    test_container();
    test_aliasing();
    test_none();
#ifdef CTL_U8STR_LIBU8IDENT
    u8ident_free();
#endif
    TEST_PASS(__FILE__);
    return 0;
}
