/* The functional test of ctl/u8ident.h against its specification
   docs/u8ident.md, with libu8ident or with -DCTL_U8ID_LIBU8IDENT_C. */
#include "../test.h"
#include <ctl/u8ident.h>

#include <stdbool.h>


#define LEN(a) (sizeof(a) / sizeof *(a))

#define E_ACUTE "\xC3\xA9"         // U+00E9
#define ACUTE "\xCC\x81"           // U+0301 combining acute accent
#ifdef CTL_U8ID_LIBU8IDENT_C
#define MARK_AT_START U8ID_ERR_XID
#else
#define MARK_AT_START U8ID_ERR_COMBINE
#endif
#define CAFE_NFC "Caf" E_ACUTE
#define CAFE_NFD "Cafe" ACUTE
#define CYRILLIC "\xD0\xB6\xD0\xB4" // U+0436 U+0434
#define CYR_A "\xD0\xB0"           // U+0430, looks like a
#define GREEK "\xCE\xBB\xCE\xB4"   // U+03BB U+03B4
#define THAI "\xE0\xB8\x81"        // U+0E01
#define THAI_MAI_EK "\xE0\xB9\x88" // U+0E48, a tone mark
#define DEVANAGARI "\xE0\xA4\x95"  // U+0915
#define HEBREW "\xD7\x90"          // U+05D0
#define ARABIC "\xD8\xA8"          // U+0628
#define ARABIC_FATHA "\xD9\x8E"    // U+064E, a mark
#define HAN "\xE6\x97\xA5"         // U+65E5
#define HAN_B "\xF0\xA0\x9C\x8E"   // U+2070E
#define HIRAGANA "\xE3\x81\x82"    // U+3042
#define KATAKANA "\xE3\x82\xA2"    // U+30A2
#define HANGUL "\xED\x95\x9C"      // U+D55C
#define BOPOMOFO "\xE3\x84\x85"    // U+3105
#define RUNIC "\xE1\x9A\xA0"       // U+16A0, an Excluded script
#define SYRIAC "\xDC\x90"          // U+0710, a Limited Use script

// The medial characters of UAX #31 are valid between two others only.
// U+00B7 is the fifth.
static bool medial(int c)
{
    return c == '\'' || c == '-' || c == '.' || c == ':';
}

// The default profile and no contexts but the empty default one.
static void fresh(void)
{
    assert(u8id_set_profile(4));
}

// a valid identifier with these bytes
static void is(u8id *a, const char *bytes)
{
    const size_t n = strlen(bytes);
    assert(u8id_valid(a));
    assert(u8id_error(a) == U8ID_EOK || u8id_error(a) == U8ID_EOK_NORM);
    assert(!u8id_empty(a));
    assert(u8id_size(a) == n);
    assert(memcmp(u8id_c_str(a), bytes, n + 1) == 0);
    assert((const char *)u8id_data(a) == u8id_c_str(a));
    assert(u8id_str(a)->size == n);
    assert(u8id_length(a) >= 1 && u8id_length(a) <= n);
    assert(u8id_compare(a, bytes) == 0);
}

// the empty identifier with this error
static void invalid(u8id *a, enum u8id_errors error)
{
    u8id_it it = u8id_begin(a);
    u8id_it end = u8id_end(a);
    assert(error < 0);
    assert(!u8id_valid(a));
    assert(u8id_error(a) == error);
    assert(!u8id_normalized(a));
    assert(u8id_empty(a));
    assert(u8id_size(a) == 0);
    assert(u8id_length(a) == 0);
    assert(u8id_c_str(a) && u8id_c_str(a)[0] == '\0');
    assert((const char *)u8id_data(a) == u8id_c_str(a));
    assert(u8id_str(a)->size == 0);
    assert(u8id_compare(a, "") == 0);
    assert(u8id_compare(a, "a") < 0);
    assert(u8str_it_done(&it));
    assert(u8str_it_done(&end));
    assert(u8str_it_index(&it) == 0 && u8str_it_index(&end) == 0);
}

// init, init_n and check agree on the error of an invalid string, in a fresh context
static void rejected(const char *bytes, enum u8id_errors error)
{
    u8id a;
    fresh();
    a = u8id_init(bytes);
    invalid(&a, error);
    u8id_free(&a);
    fresh();
    a = u8id_init_n(bytes, strlen(bytes));
    invalid(&a, error);
    u8id_free(&a);
    fresh();
    assert(u8id_check(bytes) == error);
}

// and on a valid string in NFC
static void accepted(const char *bytes)
{
    u8id a;
    fresh();
    a = u8id_init(bytes);
    is(&a, bytes);
    assert(u8id_error(&a) == U8ID_EOK);
    assert(!u8id_normalized(&a));
    u8id_free(&a);
    fresh();
    a = u8id_init_n(bytes, strlen(bytes));
    is(&a, bytes);
    assert(u8id_error(&a) == U8ID_EOK);
    u8id_free(&a);
    fresh();
    assert(u8id_check(bytes) == U8ID_EOK);
}

static void test_synopsis(void)
{
    fresh();
    {
        u8id a = u8id_init("Caf\u00e9"); // Latin: valid
        u8id b;
        assert(u8id_valid(&a));

        b = u8id_init(U8STR("p\u0430ypal")); // Latin with a Cyrillic а
        assert(!u8id_valid(&b));
        assert(u8id_error(&b) == U8ID_ERR_SCRIPTS);
        assert(u8id_empty(&b));

        u8id_free(&a);
        u8id_free(&b);
    }
}

// --- What is a valid identifier

static void test_rule_encoding(void)
{
    accepted("abc");
    rejected("", U8ID_ERR_ENCODING);
    rejected("\xC3", U8ID_ERR_ENCODING);
    // rejected, not repaired to U+FFFD. And checked before the other rules.
    rejected("ab\xFF", U8ID_ERR_ENCODING);
    rejected("9\xC3", U8ID_ERR_ENCODING);
    rejected("a b\x80", U8ID_ERR_ENCODING);
    rejected("p" CYR_A "ypal\xC0\x80", U8ID_ERR_ENCODING);
}

static void test_rule_xid(void)
{
    accepted("_");
    accepted("_abc");
    accepted("__");
    accepted("_9");
    accepted("a_b9");
    accepted("x");
    accepted("Z0");
    accepted(CAFE_NFC);
    accepted(E_ACUTE);

    rejected("9a", U8ID_ERR_XID); // a start character
    rejected("9", U8ID_ERR_XID);
    rejected("a b", U8ID_ERR_XID); // continue characters
    rejected(" a", U8ID_ERR_XID);
    rejected("a ", U8ID_ERR_XID);
    rejected("$a", U8ID_ERR_XID);
    rejected("a$", U8ID_ERR_XID);
    rejected("a+b", U8ID_ERR_XID);
    rejected("a\n", U8ID_ERR_XID);
    rejected("a'", U8ID_ERR_XID);
    // XID_Start or XID_Continue, but not Allowed
    rejected("\xC2\xAA", U8ID_ERR_XID);         // U+00AA feminine ordinal indicator
    rejected("a\xE2\x80\x8D" "b", U8ID_ERR_XID); // U+200D zero width joiner
    rejected(THAI "\xE0\xB8\xB3", U8ID_ERR_XID); // U+0E33 Thai sara am
    rejected("\xE2\x84\xAB", U8ID_ERR_XID);     // U+212B Angstrom sign
    rejected("\xEF\xAC\x81", U8ID_ERR_XID);     // U+FB01 ligature fi
    rejected("a\xE2\x80\xAE", U8ID_ERR_XID);    // U+202E right-to-left override

    // Pure ASCII identifiers, [A-Za-z_][A-Za-z0-9_]*(['.:-][A-Za-z0-9_]+)*, are always valid.
    // And no other pure ASCII.
    fresh();
    for (int c1 = 1; c1 < 128; c1++)
    {
        const bool start = (c1 >= 'A' && c1 <= 'Z') || (c1 >= 'a' && c1 <= 'z') || c1 == '_';
        char s[4];
        s[0] = (char)c1;
        s[1] = '\0';
        assert(u8id_check(s) == (start ? U8ID_EOK : U8ID_ERR_XID));
        s[2] = '\0';
        for (int c2 = 1; c2 < 128; c2++)
        {
            const bool cont = (c2 >= 'A' && c2 <= 'Z') || (c2 >= 'a' && c2 <= 'z') || c2 == '_' ||
                              (c2 >= '0' && c2 <= '9');
            s[1] = (char)c2;
            assert(u8id_check(s) == (start && cont ? U8ID_EOK : U8ID_ERR_XID));
        }
    }
    for (int c = 1; c < 128; c++)
    {
        const bool cont = (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_' || (c >= '0' && c <= '9');
        char s[4] = {'a', (char)c, 'b', '\0'};
        assert(u8id_check(s) == (cont || medial(c) ? U8ID_EOK : U8ID_ERR_XID));
    }
    // medials: between two others only
    accepted("a:b:c");
    accepted("a-b.c'd:e_f");
    accepted("a-1");
    accepted("a\xC2\xB7" "b"); // U+00B7 middle dot
    accepted("caf\xC3\xA9-\xC3\xA9t\xC3\xA9");
    {
        static const char *const misplaced[] = {"-",  ":a", "-a", "'1", "a:", "a-b-", "_-",   "a::b",
                                                "a--b", "a-.b", "\xC2\xB7", "\xC2\xB7" "a", "a\xC2\xB7",
                                                "a\xC2\xB7\xC2\xB7" "b", "a-\xC2\xB7" "b", "\xC3\xA9-"};
        for (size_t i = 0; i < sizeof misplaced / sizeof *misplaced; i++)
        {
            fresh();
            assert(u8id_check(misplaced[i]) == U8ID_ERR_XID);
        }
    }
    // and they do not take part in the normalization
    {
        fresh();
        assert(u8id_check("e" ACUTE "-e" ACUTE) == U8ID_EOK_NORM);
        u8id a = u8id_init("e" ACUTE "-e" ACUTE);
        assert(u8id_valid(&a) && u8id_normalized(&a) && u8id_compare(&a, "\xC3\xA9-\xC3\xA9") == 0);
        u8id_free(&a);
    }
}

static void test_rule_script(void)
{
    // Recommended scripts
    accepted(THAI "\xE0\xB8\xB2");
    accepted(CYRILLIC);
    accepted(HEBREW);
    accepted(ARABIC);
    accepted(DEVANAGARI);
    accepted(HAN);
    accepted(HIRAGANA KATAKANA);

    // An Excluded and a Limited Use script. Their characters are not Allowed
    // either, so rule 2 rejects them too.
    {
        static const char *const others[] = {RUNIC, "a" RUNIC, SYRIAC, "a" SYRIAC};
        for (size_t i = 0; i < LEN(others); i++)
        {
            u8id a;
            fresh();
            a = u8id_init(others[i]);
            invalid(&a, U8ID_ERR_SCRIPT);
            u8id_free(&a);
        }
    }
}

static void test_rule_scripts(void)
{
    // ASCII only, or a single script
    accepted("ascii_0nly");
    accepted(CYRILLIC CYRILLIC);
    accepted(GREEK);
    accepted(THAI THAI);
    accepted(CYRILLIC "9");
    accepted(THAI "_");
    accepted("_" CYRILLIC "9"); // _ is not Latin
    // Latin + Han + Hiragana + Katakana
    accepted("a" HAN HIRAGANA KATAKANA);
    accepted(HAN "a" KATAKANA);
    accepted(HIRAGANA HAN);
    // Latin and one other Recommended script
    accepted("a" THAI);
    accepted(THAI "a");
    accepted("a" HEBREW);
    accepted("a" DEVANAGARI "b");
    accepted("a" ARABIC);

    // except Cyrillic and Greek
    rejected("p" CYR_A "ypal", U8ID_ERR_SCRIPTS);
    rejected(CYR_A "pple", U8ID_ERR_SCRIPTS);
    rejected("a" CYRILLIC, U8ID_ERR_SCRIPTS);
#ifdef CTL_U8ID_LIBU8IDENT_C
    rejected("a" GREEK, U8ID_ERR_CONFUS);
    rejected("x\xCE\xBF", U8ID_ERR_CONFUS); // U+03BF omicron
#else
    rejected("a" GREEK, U8ID_ERR_SCRIPTS);
    rejected("x\xCE\xBF", U8ID_ERR_SCRIPTS);
    rejected(GREEK "a", U8ID_ERR_SCRIPTS);
#endif
    // two others
    rejected(THAI DEVANAGARI, U8ID_ERR_SCRIPTS);
    rejected(HEBREW ARABIC, U8ID_ERR_SCRIPTS);
    rejected(CYRILLIC GREEK, U8ID_ERR_SCRIPTS);
    rejected("a" THAI DEVANAGARI, U8ID_ERR_SCRIPTS);
    rejected(HAN THAI, U8ID_ERR_SCRIPTS);

    // Latin + Han + Hangul
    accepted(HANGUL);
    accepted("a" HAN HANGUL);
    accepted(HAN HANGUL);
    rejected(HIRAGANA HANGUL, U8ID_ERR_SCRIPTS);
    // Latin + Han + Bopomofo is a valid mix of Recommended scripts, but the
    // Bopomofo letters are of the Identifier_Type Limited_Use: rule 2
    rejected(BOPOMOFO, U8ID_ERR_XID);
    rejected("a" HAN BOPOMOFO, U8ID_ERR_XID);
}

static void test_rule_combine(void)
{
    accepted(THAI THAI_MAI_EK);
    accepted(DEVANAGARI "\xE0\xA4\xBE"); // U+093E Devanagari vowel sign aa
    accepted(ARABIC ARABIC_FATHA);
    rejected("a" ARABIC_FATHA, U8ID_ERR_COMBINE); // not the script of the base
    rejected("a" THAI_MAI_EK, U8ID_ERR_COMBINE);
    u8id a;
    fresh();
    assert(u8id_check("e" ACUTE) == U8ID_EOK_NORM);
    fresh();
    a = u8id_init("x" ACUTE); // no precomposed character: stays
    is(&a, "x" ACUTE);
    assert(u8id_length(&a) == 2);
    u8id_free(&a);

    // no base. libu8ident_c: a mark is no identifier start
    rejected(ACUTE, MARK_AT_START);
    rejected(ACUTE "a", MARK_AT_START);
    rejected(THAI_MAI_EK, MARK_AT_START);
    rejected("_" ACUTE, U8ID_ERR_COMBINE);
    rejected("e" ACUTE ACUTE, U8ID_ERR_COMBINE);

    // marks after different bases
    fresh();
    assert(u8id_check("a\xCC\x88" "b\xCC\x88" "c\xCC\xA7" "d\xCC\xA3" "e" ACUTE "f") == U8ID_EOK_NORM);
}

// --- Contexts: scripts are remembered

static void test_contexts(void)
{
    u8id_ctx_t c1, c2, c3;
    bool back;
    fresh();
    assert(u8id_check(CYRILLIC) == U8ID_EOK); // nothing remembered yet
    fresh();
    assert(u8id_check("abc") == U8ID_EOK);
    assert(u8id_check(CYRILLIC) == U8ID_ERR_SCRIPTS); // Latin is
    assert(u8id_check("_" CYRILLIC) == U8ID_ERR_SCRIPTS);
#ifdef CTL_U8ID_LIBU8IDENT_C
    assert(u8id_check(GREEK) == U8ID_ERR_CONFUS);
#else
    assert(u8id_check(GREEK) == U8ID_ERR_SCRIPTS);
#endif
    assert(u8id_check("_1") == U8ID_EOK);
    assert(u8id_check("abc") == U8ID_EOK);
    assert(u8id_check(THAI) == U8ID_EOK); // Latin and one other
    assert(u8id_check(DEVANAGARI) == U8ID_ERR_SCRIPTS);
    assert(u8id_check("a" THAI) == U8ID_EOK);

    // init remembers as check does
    fresh();
    {
        u8id a = u8id_init(CYRILLIC);
        u8id b = u8id_init("abc");
        u8id c = u8id_init_n("abc", 3);
        is(&a, CYRILLIC);
        invalid(&b, U8ID_ERR_SCRIPTS);
        invalid(&c, U8ID_ERR_SCRIPTS);
        assert(!u8id_assign(&b, "abc"));
        assert(u8id_assign(&b, CYRILLIC));
        assert(u8id_equal(&a, &b));
        assert(!u8id_append(&b, "x"));
        assert(u8id_append(&b, "_9"));
        is(&b, CYRILLIC "_9");
        u8id_free(&a);
        u8id_free(&b);
        u8id_free(&c);
    }
#ifndef CTL_U8ID_LIBU8IDENT_C
    fresh();
    assert(u8id_check(GREEK) == U8ID_EOK);
    assert(u8id_check("abc") == U8ID_ERR_SCRIPTS);
    assert(u8id_check(CYRILLIC) == U8ID_ERR_SCRIPTS);
#endif

    // only the scripts of accepted identifiers are remembered
    fresh();
    assert(u8id_check("p" CYR_A "ypal") == U8ID_ERR_SCRIPTS);
    assert(u8id_check(CYRILLIC) == U8ID_EOK);
    fresh();
    assert(u8id_check("9" CYR_A) == U8ID_ERR_XID);
    assert(u8id_check("abc") == U8ID_EOK);

    // a fresh context, and switched to it
    fresh();
    assert(u8id_check("abc") == U8ID_EOK);
    c1 = u8id_new_ctx();
    assert(c1 != 0);
    assert(u8id_check(CYRILLIC) == U8ID_EOK);
    assert(u8id_check("abc") == U8ID_ERR_SCRIPTS);
    c2 = u8id_new_ctx();
    assert(c2 != 0 && c2 != c1);
    assert(u8id_check(THAI) == U8ID_EOK);
    assert(u8id_check(CYRILLIC) == U8ID_ERR_SCRIPTS);
    assert(u8id_check("abc") == U8ID_EOK);

    // no such context: false and still in c2
    assert(!u8id_set_ctx(c2 + 97));
    assert(!u8id_free_ctx(c2 + 97));
    assert(u8id_check(DEVANAGARI) == U8ID_ERR_SCRIPTS);
    assert(u8id_set_ctx(c2));
    assert(u8id_check(THAI) == U8ID_EOK);

    assert(u8id_free_ctx(c2));
    assert(!u8id_set_ctx(c2));
    assert(!u8id_free_ctx(c2));
    assert(u8id_set_ctx(c1));
    assert(u8id_check("abc") == U8ID_ERR_SCRIPTS);
    assert(u8id_check(CYRILLIC) == U8ID_EOK);
    assert(u8id_set_ctx(0)); // the default context
    assert(u8id_check(CYRILLIC) == U8ID_ERR_SCRIPTS);
    assert(u8id_check("abc") == U8ID_EOK);
    // and back
    back = u8id_set_ctx(c1);
    assert(back);
    if (back)
    {
        assert(u8id_check("abc") == U8ID_ERR_SCRIPTS);
        assert(u8id_check(CYRILLIC) == U8ID_EOK);
        assert(u8id_set_ctx(0));
    }
    c3 = u8id_new_ctx();
    assert(c3 != 0);
    assert(c3 != c1);                      // c1 was not deleted
    assert(u8id_check(GREEK) == U8ID_EOK); // without remembered scripts
    assert(u8id_free_ctx(c3));
    assert(!u8id_set_ctx(c3));
    if (c3 != c1)
    {
        back = u8id_set_ctx(c1);
        assert(back);
        assert(u8id_free_ctx(c1));
    }
    assert(!u8id_set_ctx(c1));
    assert(u8id_set_ctx(0));
    assert(u8id_check(CYRILLIC) == U8ID_ERR_SCRIPTS);
    assert(u8id_check("abc") == U8ID_EOK);
}

static void test_profile(void)
{
    u8id_ctx_t c, d;
    // deletes all contexts
    fresh();
    assert(u8id_check("abc") == U8ID_EOK);
    c = u8id_new_ctx();
    assert(u8id_check(CYRILLIC) == U8ID_EOK);
    assert(u8id_set_profile(4));
    assert(!u8id_set_ctx(c));
    assert(!u8id_free_ctx(c));
    assert(u8id_check(GREEK) == U8ID_EOK); // the default context forgot Latin
    c = u8id_new_ctx();
    assert(c != 0);
    assert(u8id_check("abc") == U8ID_EOK); // and c is not the old one
    assert(u8id_free_ctx(c));

    c = u8id_new_ctx();
    assert(u8id_check(CYRILLIC) == U8ID_EOK);
    d = u8id_new_ctx();
    assert(d != 0 && d != c);
    assert(u8id_check("abc") == U8ID_EOK);

    // an unknown profile: false and no change
    {
        static const int unknown[] = {0, -1, -4, 9, 44, INT_MAX, INT_MIN};
        for (size_t i = 0; i < LEN(unknown); i++)
        {
            assert(!u8id_set_profile(unknown[i]));
            assert(u8id_check(CYRILLIC) == U8ID_ERR_SCRIPTS); // still in d
            assert(u8id_check("a" THAI) == U8ID_EOK);         // still profile 4
            assert(u8id_set_ctx(d));
        }
    }

#ifdef CTL_U8ID_LIBU8IDENT_C
    // only its one profile
    {
        static const int others[] = {1, 2, 3, 5, 6, 7};
        for (size_t i = 0; i < LEN(others); i++)
        {
            assert(!u8id_set_profile(others[i]));
            assert(u8id_check(CYRILLIC) == U8ID_ERR_SCRIPTS);
            assert(u8id_check("a" THAI) == U8ID_EOK);
            assert(u8id_set_ctx(d));
        }
    }
    assert(u8id_free_ctx(d));
    assert(u8id_free_ctx(c));
#else
    // 2 is Single Script
    assert(u8id_free_ctx(d));
    assert(u8id_free_ctx(c));
    assert(u8id_set_profile(2));
    assert(!u8id_set_ctx(d));
    assert(u8id_check("a" THAI) == U8ID_ERR_SCRIPTS);
    assert(u8id_check("abc") == U8ID_EOK);
    assert(u8id_check(THAI) == U8ID_ERR_SCRIPTS);
    c = u8id_new_ctx();
    assert(u8id_check(THAI) == U8ID_EOK);
    assert(!u8id_set_profile(0)); // no change: neither profile nor contexts
    assert(u8id_check("abc") == U8ID_ERR_SCRIPTS);
    assert(u8id_set_ctx(c));
    {
        u8id a = u8id_init(CAFE_NFD); // the options are the same with all profiles
        assert(u8id_error(&a) == U8ID_ERR_SCRIPTS);
        u8id_free(&a);
        d = u8id_new_ctx();
        a = u8id_init(CAFE_NFD);
        is(&a, CAFE_NFC);
        assert(u8id_normalized(&a));
        assert(u8id_check("\xC2\xAA") == U8ID_ERR_XID);
        assert(u8id_check("_x") == U8ID_EOK);
        u8id_free(&a);
    }
    assert(u8id_free_ctx(d));
    assert(u8id_free_ctx(c));
    // 5 is Minimally Restrictive: any Recommended scripts
    assert(u8id_set_profile(5));
    assert(u8id_check("a" CYRILLIC) == U8ID_EOK);
    assert(u8id_check(GREEK THAI) == U8ID_EOK);
    assert(u8id_check("9a") == U8ID_ERR_XID);
    assert(u8id_check("a\xFF") == U8ID_ERR_ENCODING);
    for (int profile = 1; profile <= 6; profile++)
    {
        assert(u8id_set_profile(profile));
        assert(u8id_check("_abc9") == U8ID_EOK);
        assert(u8id_check("") == U8ID_ERR_ENCODING);
    }
#endif
    fresh();
    assert(u8id_check("a" THAI) == U8ID_EOK);
    assert(u8id_check("a" CYRILLIC) == U8ID_ERR_SCRIPTS);
}

// --- Normalization and comparison

static void test_normalization(void)
{
    static const struct
    {
        const char *input, *nfc;
        size_t length;
    } forms[] = {
        {CAFE_NFD, CAFE_NFC, 4},
        {"e" ACUTE, E_ACUTE, 1},
        {"A\xCC\x8A", "\xC3\x85", 1},                         // U+00C5
        {"o\xCC\x88x", "\xC3\xB6x", 2},                       // U+00F6
        {"u\xCC\x88\xCC\xA3", "\xE1\xBB\xA5\xCC\x88", 2},     // reordered: U+1EE5 U+0308
        {"_e" ACUTE "_" E_ACUTE "9", "_" E_ACUTE "_" E_ACUTE "9", 5},
        {"e" ACUTE "e" ACUTE "e" ACUTE "e" ACUTE, E_ACUTE E_ACUTE E_ACUTE E_ACUTE, 4},
        {"a" THAI "e" ACUTE, "a" THAI E_ACUTE, 3},
    };
    for (size_t i = 0; i < LEN(forms); i++)
    {
        u8id a, b, c;
        fresh();
        assert(u8id_check(forms[i].input) == U8ID_EOK_NORM);
        assert(u8id_check(forms[i].nfc) == U8ID_EOK);
        a = u8id_init(forms[i].input);
        b = u8id_init(forms[i].nfc);
        c = u8id_init_n(forms[i].input, strlen(forms[i].input));
        // stored as NFC, and tells that it differs from the input
        is(&a, forms[i].nfc);
        is(&c, forms[i].nfc);
        assert(u8id_error(&a) == U8ID_EOK_NORM && u8id_error(&c) == U8ID_EOK_NORM);
        assert(u8id_normalized(&a) && u8id_normalized(&c));
        assert(u8id_length(&a) == forms[i].length);
        is(&b, forms[i].nfc);
        assert(u8id_error(&b) == U8ID_EOK);
        assert(!u8id_normalized(&b));
        // the same identifier: the same bytes
        assert(u8id_equal(&a, &b) && u8id_equal(&b, &a) && u8id_equal(&a, &c));
        assert(u8id_key_compare(&a, &b) == 0 && u8id_key_compare(&b, &a) == 0);
        assert(u8id_hash(&a) == u8id_hash(&b) && u8id_hash(&a) == u8id_hash(&c));
        // by bytes: the input is another string
        assert(u8id_compare(&a, forms[i].nfc) == 0);
        assert(u8id_compare(&a, forms[i].input) != 0);
        assert(u8id_compare(&b, forms[i].input) != 0);
        assert(u8str_is_normalized((u8str *)u8id_str(&a), U8STR_NFC));
        assert(u8str_equal((u8str *)u8id_str(&a), (u8str *)u8id_str(&b)));
        u8id_free(&a);
        u8id_free(&b);
        u8id_free(&c);
    }
}

static int sign(int i)
{
    return (i > 0) - (i < 0);
}

static void test_observers(void)
{
    // some equal, in NFC
    static const char *const texts[] = {
        "a",      "ab",   "abc",  "abd",      "abc",        "b",       "_",
        "Z",      "z",    "Cafe", CAFE_NFC,   "Cafz",       E_ACUTE,   "a" THAI,
        HAN,      "A",    "a_",   "a0",       CAFE_NFC,     CYRILLIC,  "ab" E_ACUTE,
    };
    u8id ids[LEN(texts)];
    u8id none, none2;
    for (size_t i = 0; i < LEN(texts); i++)
    {
        fresh();
        ids[i] = u8id_init(texts[i]);
        is(&ids[i], texts[i]);
    }
    for (size_t i = 0; i < LEN(texts); i++)
        for (size_t j = 0; j < LEN(texts); j++)
        {
            u8id *a = &ids[i], *b = &ids[j];
            const int expected = sign(strcmp(texts[i], texts[j])); // by unsigned bytes
            assert(sign(u8id_key_compare(a, b)) == expected);
            assert(sign(u8id_key_compare(b, a)) == -expected);
            assert(sign(u8id_compare(a, texts[j])) == expected);
            assert(sign(u8id_compare(a, u8id_c_str(b))) == expected);
            assert(!!u8id_equal(a, b) == (expected == 0));
            if (expected == 0)
                assert(u8id_hash(a) == u8id_hash(b));
            assert((i == j) <= !!u8id_equal(a, b));
        }
    assert(u8id_compare(&ids[2], "ab") > 0); // a prefix is less
    assert(u8id_compare(&ids[2], "abcd") < 0);
    assert(u8id_compare(&ids[2], "") > 0);
    assert(u8id_compare(&ids[8], E_ACUTE) < 0); // z, U+00E9

    // not by canonical equivalence: but the stored identifiers are in NFC
    {
        u8id a;
        fresh();
        a = u8id_init(CAFE_NFD);
        assert(u8id_equal(&a, &ids[10]));
        assert(u8id_key_compare(&a, &ids[10]) == 0);
        assert(u8id_hash(&a) == u8id_hash(&ids[10]));
        assert(u8id_compare(&a, CAFE_NFD) > 0); // U+00E9 after e
        assert(u8id_key_compare(&a, &ids[9]) > 0);
        u8id_free(&a);
    }

    // the invalid ones are all the empty identifier
    fresh();
    none = u8id_init("9");
    none2 = u8id_init("\xFF");
    invalid(&none, U8ID_ERR_XID);
    invalid(&none2, U8ID_ERR_ENCODING);
    assert(u8id_equal(&none, &none2));
    assert(u8id_key_compare(&none, &none2) == 0);
    assert(u8id_hash(&none) == u8id_hash(&none2));
    for (size_t i = 0; i < LEN(texts); i++)
    {
        assert(!u8id_equal(&none, &ids[i]) && !u8id_equal(&ids[i], &none));
        assert(u8id_key_compare(&none, &ids[i]) < 0);
        assert(u8id_key_compare(&ids[i], &none) > 0);
        u8id_free(&ids[i]);
    }
    u8id_free(&none);
    u8id_free(&none2);
}

// --- Invalid input: the empty identifier with the reason. Nothing asserts.

static void test_invalid(void)
{
    static const struct
    {
        const char *input;
        enum u8id_errors error;
    } bad[] = {
        {"", U8ID_ERR_ENCODING},
        {"\xC3", U8ID_ERR_ENCODING},
        {"9a", U8ID_ERR_XID},
        {"a b", U8ID_ERR_XID},
        {"$", U8ID_ERR_XID},
        {"p" CYR_A "ypal", U8ID_ERR_SCRIPTS},
        {THAI DEVANAGARI, U8ID_ERR_SCRIPTS},
#ifdef CTL_U8ID_LIBU8IDENT_C
        {"a" GREEK, U8ID_ERR_CONFUS},
#else
        {ACUTE, U8ID_ERR_COMBINE},
#endif
    };
    for (size_t i = 0; i < LEN(bad); i++)
    {
        u8id a, b, c;
        size_t count = 0;
        rejected(bad[i].input, bad[i].error);
        fresh();
        a = u8id_init(bad[i].input);
        invalid(&a, bad[i].error);
        for (u8id_it it = u8id_begin(&a); !u8str_it_done(&it); u8str_it_next(&it))
            count++;
        assert(count == 0);
        // copies keep the reason
        b = u8id_copy(&a);
        invalid(&b, bad[i].error);
        assert(u8id_equal(&a, &b));
        c = u8id_init("ok");
        u8id_swap(&a, &c);
        is(&a, "ok");
        invalid(&c, bad[i].error);
        // and an invalid one becomes valid by a valid change only
        assert(!u8id_assign(&c, bad[i].input));
        invalid(&c, bad[i].error);
        if (bad[i].input[0])
        {
            assert(!u8id_append(&c, bad[i].input));
            invalid(&c, bad[i].error);
        }
        assert(u8id_assign(&c, "ok"));
        assert(u8id_equal(&a, &c));
        u8id_free(&a);
        u8id_free(&b);
        u8id_free(&c);
    }
}

static void test_error_str(void)
{
    static const enum u8id_errors errors[] = {
        U8ID_EOK,          U8ID_EOK_NORM,     U8ID_ERR_XID,     U8ID_ERR_SCRIPT,
        U8ID_ERR_SCRIPTS,  U8ID_ERR_ENCODING, U8ID_ERR_COMBINE, U8ID_ERR_CONFUS,
        U8ID_EOK_WARN_CONFUS, U8ID_EOK_NORM_WARN_CONFUS,
    };
    assert(U8ID_EOK == 0 && U8ID_EOK_NORM == 1 && U8ID_ERR_XID == -1 && U8ID_ERR_SCRIPT == -2);
    assert(U8ID_ERR_SCRIPTS == -3 && U8ID_ERR_ENCODING == -4 && U8ID_ERR_COMBINE == -5 && U8ID_ERR_CONFUS == -6);
    for (size_t i = 0; i < LEN(errors); i++)
    {
        const char *s = u8id_error_str(errors[i]);
        assert(s && strlen(s) > 3);
        for (const char *p = s; *p; p++)
            assert(*p >= ' ' && *p <= '~');
        for (size_t j = 0; j < i; j++)
            assert(strcmp(s, u8id_error_str(errors[j])) != 0);
    }
    assert(u8id_error_str((enum u8id_errors)-99) != NULL); // any value
    {
        u8id a;
        fresh();
        a = u8id_init("9");
        assert(strcmp(u8id_error_str(u8id_error(&a)), u8id_error_str(U8ID_ERR_XID)) == 0);
        u8id_free(&a);
    }
}

// --- Modifiers: every change is checked, a rejected one changes nothing

static void test_assign(void)
{
    static const char *const bad[] = {"", "9x", "a b", "\xC3", "a\xED\xA0\x80", "x" CYR_A, THAI DEVANAGARI, RUNIC};
    u8id a;
    fresh();
    a = u8id_init("abc");
    for (size_t i = 0; i < LEN(bad); i++)
    {
        assert(!u8id_assign(&a, bad[i]));
        is(&a, "abc");
        assert(u8id_error(&a) == U8ID_EOK);
    }
    assert(u8id_assign(&a, "xyz_1"));
    is(&a, "xyz_1");
    assert(u8id_assign(&a, "a" THAI));
    is(&a, "a" THAI);
    assert(u8id_length(&a) == 2);
    assert(u8id_assign(&a, u8id_c_str(&a))); // itself
    is(&a, "a" THAI);
    assert(u8id_assign(&a, u8id_c_str(&a) + 1)); // a part of itself
    is(&a, THAI);
    assert(u8id_assign(&a, "q"));
    is(&a, "q");
    // the state of the unchanged identifier is kept too
    assert(u8id_assign(&a, CAFE_NFD));
    is(&a, CAFE_NFC);
    assert(u8id_error(&a) == U8ID_EOK_NORM && u8id_normalized(&a));
    for (size_t i = 0; i < LEN(bad); i++)
    {
        assert(!u8id_assign(&a, bad[i]));
        is(&a, CAFE_NFC);
        assert(u8id_error(&a) == U8ID_EOK_NORM && u8id_normalized(&a));
    }
    assert(u8id_assign(&a, CAFE_NFC));
    is(&a, CAFE_NFC);
    assert(u8id_error(&a) == U8ID_EOK && !u8id_normalized(&a));
    u8id_free(&a);

    // an invalid one keeps its reason
    fresh();
    a = u8id_init("9a");
    invalid(&a, U8ID_ERR_XID);
    for (size_t i = 0; i < LEN(bad); i++)
    {
        assert(!u8id_assign(&a, bad[i]));
        invalid(&a, U8ID_ERR_XID);
    }
    assert(u8id_assign(&a, "a9"));
    is(&a, "a9");
    assert(u8id_error(&a) == U8ID_EOK);
    u8id_free(&a);
}

static void test_append(void)
{
    static const char *const bad[] = {
        " ", " x", "$", "-", "\xC3", "\x80", "\xF4\x90\x80\x80", CYR_A, ("x" CYRILLIC), RUNIC,
    };
    u8id a;
    fresh();
    a = u8id_init("abc");
    assert(u8id_append(&a, "9")); // not an identifier alone
    is(&a, "abc9");
    assert(u8id_append(&a, "_"));
    assert(u8id_append(&a, "0123456789"));
    is(&a, "abc9_0123456789");
    assert(u8id_append(&a, "xyz"));
    is(&a, "abc9_0123456789xyz");
    assert(u8id_length(&a) == 18);
    for (size_t i = 0; i < LEN(bad); i++)
    {
        assert(!u8id_append(&a, bad[i]));
        is(&a, "abc9_0123456789xyz");
        assert(u8id_error(&a) == U8ID_EOK);
    }
    assert(u8id_append(&a, "")); // nothing: still valid
    is(&a, "abc9_0123456789xyz");
    assert(u8id_assign(&a, "ab"));
    assert(u8id_append(&a, u8id_c_str(&a))); // itself
    is(&a, "abab");
    assert(u8id_append(&a, u8id_c_str(&a) + 3)); // a part of itself
    is(&a, "ababb");
    assert(u8id_append(&a, u8id_c_str(&a) + 5)); // its end
    is(&a, "ababb");
    assert(u8id_append(&a, THAI)); // Latin and one other
    is(&a, "ababb" THAI);
    assert(!u8id_append(&a, DEVANAGARI));
    is(&a, "ababb" THAI);
    assert(u8id_append(&a, E_ACUTE));
    is(&a, "ababb" THAI E_ACUTE);
    assert(u8id_length(&a) == 7);
    u8id_free(&a);

    // marks
    fresh();
    a = u8id_init("Cafe");
    assert(u8id_append(&a, ACUTE)); // the whole result is normalized
    is(&a, CAFE_NFC);
    assert(u8id_length(&a) == 4);
    assert(u8id_error(&a) == U8ID_EOK_NORM && u8id_normalized(&a));
    assert(!u8id_append(&a, " "));
    is(&a, CAFE_NFC);
    assert(u8id_error(&a) == U8ID_EOK_NORM && u8id_normalized(&a));
    assert(u8id_append(&a, "s")); // now it was in NFC
    is(&a, CAFE_NFC "s");
    assert(u8id_error(&a) == U8ID_EOK && !u8id_normalized(&a));
    assert(u8id_append(&a, "x" ACUTE));
    is(&a, CAFE_NFC "sx" ACUTE);
    assert(!u8id_append(&a, ARABIC_FATHA)); // no matching base
    is(&a, CAFE_NFC "sx" ACUTE);
    assert(u8id_assign(&a, THAI));
    assert(u8id_append(&a, THAI_MAI_EK));
    is(&a, THAI THAI_MAI_EK);
    assert(u8id_length(&a) == 2);
    u8id_free(&a);

    // to an invalid identifier: the whole result is the appended string
    fresh();
    a = u8id_init("9a");
    invalid(&a, U8ID_ERR_XID);
    assert(!u8id_append(&a, "")); // the empty string is not an identifier
    invalid(&a, U8ID_ERR_XID);
    assert(!u8id_append(&a, "9"));
    invalid(&a, U8ID_ERR_XID);
    assert(!u8id_append(&a, u8id_c_str(&a)));
    invalid(&a, U8ID_ERR_XID);
    for (size_t i = 0; i < LEN(bad); i++)
    {
        if (strcmp(bad[i], CYR_A) == 0 || strcmp(bad[i], "-") == 0)
            continue; // more than nothing
        assert(!u8id_append(&a, bad[i]));
        invalid(&a, U8ID_ERR_XID);
    }
    assert(u8id_append(&a, "abc"));
    is(&a, "abc");
    assert(u8id_error(&a) == U8ID_EOK);
    assert(u8id_append(&a, "9"));
    is(&a, "abc9");
    u8id_free(&a);

    // grows
    fresh();
    a = u8id_init("_");
    for (size_t i = 1; i <= 300; i++)
    {
        assert(u8id_append(&a, i % 3 ? "x9" : E_ACUTE));
        assert(u8id_valid(&a));
        assert(u8id_size(&a) == 1 + 2 * i);
        assert(u8id_c_str(&a)[u8id_size(&a)] == '\0');
    }
    assert(u8id_length(&a) == 1 + 2 * 200 + 100);
    assert(u8id_front(&a) == '_' && u8id_back(&a) == 0xE9);
    u8id_free(&a);
}

static void test_copy_swap_clear(void)
{
    u8id a, b, c;
    fresh();
    a = u8id_init("abc");
    b = u8id_copy(&a);
    is(&b, "abc");
    assert(u8id_c_str(&a) != u8id_c_str(&b)); // its own bytes
    assert(u8id_equal(&a, &b) && u8id_hash(&a) == u8id_hash(&b));
    assert(u8id_append(&b, "d"));
    is(&a, "abc");
    is(&b, "abcd");
    assert(!u8id_equal(&a, &b));
    u8id_free(&b);

    // a copy is not checked again
    fresh();
    assert(u8id_check(CYRILLIC) == U8ID_EOK);
    assert(u8id_check("abc") == U8ID_ERR_SCRIPTS);
    b = u8id_copy(&a);
    is(&b, "abc");
    assert(u8id_error(&b) == U8ID_EOK);
    assert(u8id_check(CYRILLIC) == U8ID_EOK);

    // swap, with the state
    fresh();
    assert(u8id_assign(&b, "x" THAI));
    c = u8id_init("9");
    u8id_swap(&a, &b);
    is(&a, "x" THAI);
    is(&b, "abc");
    u8id_swap(&a, &c);
    invalid(&a, U8ID_ERR_XID);
    is(&c, "x" THAI);
    u8id_swap(&a, &a);
    invalid(&a, U8ID_ERR_XID);
    u8id_swap(&c, &c);
    is(&c, "x" THAI);
    assert(u8id_assign(&a, CAFE_NFD));
    u8id_swap(&a, &b);
    is(&b, CAFE_NFC);
    assert(u8id_normalized(&b) && !u8id_normalized(&a));
    u8id_free(&c);
    c = u8id_copy(&b);
    is(&c, CAFE_NFC);
    assert(u8id_normalized(&c) && u8id_error(&c) == U8ID_EOK_NORM);

    // clear
    u8id_clear(&b);
    invalid(&b, U8ID_ERR_ENCODING);
    u8id_clear(&b);
    invalid(&b, U8ID_ERR_ENCODING);
    assert(!u8id_append(&b, ""));
    assert(!u8id_append(&b, "1"));
    invalid(&b, U8ID_ERR_ENCODING);
    assert(u8id_append(&b, "b1"));
    is(&b, "b1");
    u8id_clear(&b);
    assert(u8id_assign(&b, "b2"));
    is(&b, "b2");
    u8id_free(&a);
    a = u8id_init("$");
    u8id_clear(&a); // of an invalid one
    invalid(&a, U8ID_ERR_ENCODING);
    {
        u8id d = u8id_copy(&a);
        invalid(&d, U8ID_ERR_ENCODING);
        u8id_free(&d);
    }
    u8id_free(&a);
    u8id_free(&b);
    u8id_free(&c);
}

// --- Element access and iterators: code points, at byte offsets

static void test_access(void)
{
    // 1, 2, 3 and 4 bytes
    static const char text[] = "a" E_ACUTE HAN HAN_B "_9" KATAKANA;
    static const char32_t cps[] = {0x61, 0xE9, 0x65E5, 0x2070E, 0x5F, 0x39, 0x30A2};
    static const size_t offsets[] = {0, 1, 3, 6, 10, 11, 12};
    const size_t n = LEN(cps);
    u8id a, b;
    u8id_it it, end;
    size_t i;
    fresh();
    a = u8id_init(text);
    is(&a, text);
    assert(u8id_size(&a) == 15 && u8id_size(&a) == sizeof text - 1);
    assert(u8id_length(&a) == n);
    assert(!u8id_empty(&a));
    assert(u8id_front(&a) == 0x61);
    assert(u8id_back(&a) == 0x30A2);
    for (i = 0; i < n; i++)
        assert(u8id_at(&a, offsets[i]) == cps[i]);

    // the bytes
    assert(strcmp(u8id_c_str(&a), text) == 0);
    assert(memcmp(u8id_data(&a), text, sizeof text) == 0);
    assert(u8id_data(&a)[u8id_size(&a)] == 0);
    // as u8string
    assert(u8id_str(&a)->size == u8id_size(&a));
    assert(u8str_length((u8str *)u8id_str(&a)) == n);
    assert(u8str_compare((u8str *)u8id_str(&a), text) == 0);
    assert((const char8_t *)u8id_str(&a)->vector == u8id_data(&a));
    {
        u8str s = u8str_copy((u8str *)u8id_str(&a)); // to change it: on a copy
        u8str_append(&s, " !");
        assert(s.size == u8id_size(&a) + 2);
        is(&a, text);
        u8str_free(&s);
    }

    // forwards
    i = 0;
    end = u8id_end(&a);
    assert(u8str_it_done(&end));
    assert(u8str_it_index(&end) == u8id_size(&a));
    for (it = u8id_begin(&a); !u8str_it_done(&it); u8str_it_next(&it), i++)
    {
        assert(i < n);
        assert(u8str_it_cp(&it) == cps[i]);
        assert(u8str_it_index(&it) == offsets[i]);
        assert(u8id_at(&a, u8str_it_index(&it)) == cps[i]);
    }
    assert(i == n);
    assert(u8str_it_index(&it) == u8str_it_index(&end));
    // and backwards
    while (i--)
    {
        u8str_it_prev(&it);
        assert(!u8str_it_done(&it));
        assert(u8str_it_cp(&it) == cps[i]);
        assert(u8str_it_index(&it) == offsets[i]);
    }
    assert(u8str_it_index(&it) == 0);

    // a single code point
    fresh();
    b = u8id_init(HAN_B);
    is(&b, HAN_B);
    assert(u8id_size(&b) == 4 && u8id_length(&b) == 1);
    assert(u8id_front(&b) == 0x2070E && u8id_back(&b) == 0x2070E && u8id_at(&b, 0) == 0x2070E);
    it = u8id_begin(&b);
    assert(!u8str_it_done(&it) && u8str_it_cp(&it) == 0x2070E);
    u8str_it_next(&it);
    assert(u8str_it_done(&it) && u8str_it_index(&it) == 4);
    u8id_free(&b);

    // of the stored form, not of the input
    fresh();
    b = u8id_init("x" CAFE_NFD);
    assert(u8id_size(&b) == 6 && u8id_length(&b) == 5);
    assert(u8id_back(&b) == 0xE9);
    assert(u8id_at(&b, 4) == 0xE9);
    it = u8id_end(&b);
    u8str_it_prev(&it);
    assert(u8str_it_cp(&it) == 0xE9 && u8str_it_index(&it) == 4);
    u8id_free(&b);
    u8id_free(&a);
}

// --- init_n: n bytes, which need not be terminated

static void test_init_n(void)
{
    u8id a;
    fresh();
    a = u8id_init_n("abcdef", 3);
    is(&a, "abc");
    u8id_free(&a);
    a = u8id_init_n("abc def", 3); // what follows does not count
    is(&a, "abc");
    u8id_free(&a);
    a = u8id_init_n("abc" CYR_A, 3);
    is(&a, "abc");
    u8id_free(&a);
    a = u8id_init_n(CAFE_NFC "e" ACUTE " ", 5);
    is(&a, CAFE_NFC);
    assert(u8id_error(&a) == U8ID_EOK);
    u8id_free(&a);
    a = u8id_init_n("abc def", 4);
    invalid(&a, U8ID_ERR_XID);
    u8id_free(&a);
    a = u8id_init_n("abc", 0); // empty
    invalid(&a, U8ID_ERR_ENCODING);
    u8id_free(&a);
    a = u8id_init_n(CAFE_NFC, 4); // cuts a character
    invalid(&a, U8ID_ERR_ENCODING);
    u8id_free(&a);
    a = u8id_init_n(HAN_B, 3);
    invalid(&a, U8ID_ERR_ENCODING);
    u8id_free(&a);
    a = u8id_init_n("abc\xFF", 3);
    is(&a, "abc");
    u8id_free(&a);
    {
        // without any terminator
        char *bytes = (char *)malloc(3);
        assert(bytes);
        memcpy(bytes, "x_9", 3);
        a = u8id_init_n(bytes, 3);
        is(&a, "x_9");
        u8id_free(&a);
        a = u8id_init_n(bytes, 2);
        is(&a, "x_");
        u8id_free(&a);
        free(bytes);
    }
    // only the n bytes are normalized
    fresh();
    a = u8id_init_n(CAFE_NFD, 6);
    is(&a, CAFE_NFC);
    assert(u8id_normalized(&a));
    u8id_free(&a);
    a = u8id_init_n(CAFE_NFD "xyz", 6);
    assert(u8id_size(&a) == 5 && memcmp(u8id_c_str(&a), CAFE_NFC, 6) == 0);
    u8id_free(&a);
    a = u8id_init_n("e" ACUTE "e", 3);
    assert(u8id_size(&a) == 2 && memcmp(u8id_c_str(&a), E_ACUTE, 3) == 0);
    u8id_free(&a);
    a = u8id_init_n("e" ACUTE " ", 3);
    assert(u8id_valid(&a) && u8id_size(&a) == 2 && memcmp(u8id_c_str(&a), E_ACUTE, 3) == 0);
    u8id_free(&a);

    // A NUL byte is ill-formed
    {
        static const struct
        {
            const char *bytes;
            size_t n;
        } nuls[] = {{"\0", 1}, {"a\0", 2}, {"\0a", 2}, {"a\0b", 3}, {"abc\0\0", 5}, {"9\0", 2}, {CAFE_NFD "\0", 7}};
        for (size_t i = 0; i < LEN(nuls); i++)
        {
            fresh();
            a = u8id_init_n(nuls[i].bytes, nuls[i].n);
            invalid(&a, U8ID_ERR_ENCODING);
            u8id_free(&a);
        }
        a = u8id_init_n("a\0b", 1); // before it
        is(&a, "a");
        u8id_free(&a);
        a = u8id_init("a\0b"); // the C string ends there
        is(&a, "a");
        u8id_free(&a);
    }
}

// Ill-formed UTF-8 of every kind is rejected, where ever it is
static void test_ill_formed(void)
{
    static const char *const ill[] = {
        // truncated
        "\xC3",
        "\xDF",
        "\xE6",
        "\xE6\x97",
        "\xF0",
        "\xF0\xA0",
        "\xF0\xA0\x80",
        "\xF4\x8F\xBF",
        // overlong
        "\xC0\x80",
        "\xC0\xAF",
        "\xC1\xA1",
        "\xC1\xBF",
        "\xE0\x80\xA1",
        "\xE0\x9F\xBF",
        "\xF0\x80\x80\xA1",
        "\xF0\x8F\xBF\xBF",
        // surrogates
        "\xED\xA0\x80",
        "\xED\xAF\xBF",
        "\xED\xB0\x80",
        "\xED\xBF\xBF",
        "\xED\xA0\xBD\xED\xB8\x80", // a pair, CESU-8
        // above U+10FFFF
        "\xF4\x90\x80\x80",
        "\xF4\xBF\xBF\xBF",
        "\xF5\x80\x80\x80",
        "\xF7\xBF\xBF\xBF",
        "\xF8\x88\x80\x80\x80",
        "\xFC\x84\x80\x80\x80\x80",
        // stray continuation bytes
        "\x80",
        "\xBF",
        "\xA9",
        "\x80\x80",
        E_ACUTE "\xA9",
        HAN "\x80",
        // never valid
        "\xFE",
        "\xFF",
        "\xFE\xFF",
    };
    char buf[32];
    u8id a, b;
    fresh();
    b = u8id_init("ok");
    for (size_t i = 0; i < LEN(ill); i++)
    {
        static const char *const prefixes[] = {"", "a", "_9", E_ACUTE, "9", " "};
        static const char *const suffixes[] = {"", "b", "_", E_ACUTE, "\xFF", " "};
        for (size_t p = 0; p < LEN(prefixes); p++)
            for (size_t s = 0; s < LEN(suffixes); s++)
            {
                size_t n;
                strcpy(buf, prefixes[p]);
                strcat(buf, ill[i]);
                strcat(buf, suffixes[s]);
                n = strlen(buf);
                assert(u8id_check(buf) == U8ID_ERR_ENCODING);
                a = u8id_init(buf);
                invalid(&a, U8ID_ERR_ENCODING);
                u8id_free(&a);
                a = u8id_init_n(buf, n);
                invalid(&a, U8ID_ERR_ENCODING);
                assert(!u8id_assign(&a, buf));
                assert(!u8id_append(&a, buf));
                invalid(&a, U8ID_ERR_ENCODING);
                u8id_free(&a);
                assert(!u8id_assign(&b, buf));
                assert(!u8id_append(&b, buf));
                is(&b, "ok");
            }
    }
    // and nothing of it was remembered
    assert(u8id_check("abc") == U8ID_EOK);
    assert(u8id_check(THAI) == U8ID_EOK);
    u8id_free(&b);

    // every single byte: only the ASCII letters and _
    fresh();
    for (int c = 0; c < 256; c++)
    {
        const char byte[2] = {(char)c, '\0'};
        const bool start = (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || c == '_';
        a = u8id_init_n(byte, 1);
        if (start)
            assert(u8id_valid(&a) && u8id_size(&a) == 1 && u8id_front(&a) == (char32_t)c);
        else
            invalid(&a, c == 0 || c >= 0x80 ? U8ID_ERR_ENCODING : U8ID_ERR_XID);
        u8id_free(&a);
    }

    // every prefix of a well-formed character which is not one itself
    {
        static const char text[] = "a" E_ACUTE HAN HAN_B;
        for (size_t n = 0; n <= sizeof text - 1; n++)
        {
            const bool boundary = n == 1 || n == 3 || n == 6 || n == 10;
            fresh();
            a = u8id_init_n(text, n);
            if (boundary)
                assert(u8id_valid(&a) && u8id_size(&a) == n && memcmp(u8id_c_str(&a), text, n) == 0);
            else
                invalid(&a, U8ID_ERR_ENCODING);
            u8id_free(&a);
        }
    }
}

static void test_long(void)
{
    enum
    {
        N = 5000,
        M = 2000,
        S = 256
    };
    char *ascii = (char *)malloc(N + 1);
    char *nfd = (char *)malloc(3 * M + 4);
    char *nfc = (char *)malloc(2 * M + 3);
    u8id a, b;
    size_t count = 0;
    assert(ascii && nfd && nfc);
    for (size_t i = 0; i < N; i++)
        ascii[i] = (char)((i % 2 ? 'a' : 'A') + i % 26);
    ascii[N] = '\0';
    fresh();
    assert(u8id_check(ascii) == U8ID_EOK);
    a = u8id_init(ascii);
    is(&a, ascii);
    assert(u8id_size(&a) == N && u8id_length(&a) == N);
    assert(u8id_error(&a) == U8ID_EOK);
    for (u8id_it it = u8id_begin(&a); !u8str_it_done(&it); u8str_it_next(&it))
    {
        assert(u8str_it_cp(&it) == (char32_t)ascii[count]);
        count++;
    }
    assert(count == N);
    b = u8id_init_n(ascii, N - 1);
    assert(u8id_size(&b) == N - 1);
    assert(u8id_key_compare(&b, &a) < 0);
    assert(u8id_append(&b, ascii + N - 1));
    assert(u8id_equal(&a, &b) && u8id_hash(&a) == u8id_hash(&b));
    assert(u8id_append(&b, ascii)); // twice as long
    assert(u8id_size(&b) == 2 * N);
    assert(memcmp(u8id_c_str(&b), ascii, N) == 0 && strcmp(u8id_c_str(&b) + N, ascii) == 0);
    assert(!u8id_append(&b, " "));
    assert(u8id_size(&b) == 2 * N);
    u8id_free(&a);
    u8id_free(&b);

    // 513 bytes in NFC
    memset(nfd, 'n', 513);
    nfd[513] = '\0';
    fresh();
    assert(u8id_check(nfd) == U8ID_EOK);
    a = u8id_init(nfd);
    is(&a, nfd);
    assert(u8id_size(&a) == 513 && u8id_length(&a) == 513);
    assert(u8id_error(&a) == U8ID_EOK && !u8id_normalized(&a));
    u8id_free(&a);

    // 2000 times e, U+0301: U+00E9 in NFC
    for (size_t i = 0; i < M; i++)
    {
        memcpy(nfd + 3 * i, "e" ACUTE, 3);
        memcpy(nfc + 2 * i, E_ACUTE, 2);
    }
    nfd[3 * M] = '\0';
    nfc[2 * M] = '\0';
    fresh();
    a = u8id_init(nfc);
    is(&a, nfc);
    assert(u8id_size(&a) == 2 * M && u8id_length(&a) == M);
    assert(u8id_error(&a) == U8ID_EOK);
    assert(u8id_front(&a) == 0xE9 && u8id_back(&a) == 0xE9 && u8id_at(&a, 2 * M - 2) == 0xE9);
    fresh();
    b = u8id_init(nfd);
    // 4 marks at most per base character, not in the identifier
    assert(u8id_valid(&b) && u8id_normalized(&b));
    assert(u8id_size(&b) == 2 * M && u8id_length(&b) == M);
    assert(u8id_equal(&a, &b) && u8id_hash(&a) == u8id_hash(&b));
    assert(u8id_check(nfd) == U8ID_EOK_NORM);
    u8id_free(&b);
    // the same with only its last character decomposed
    strcpy(nfd, nfc);
    strcpy(nfd + 2 * M - 2, "e" ACUTE);
    fresh();
    assert(u8id_check(nfd) == U8ID_EOK_NORM);
    b = u8id_init(nfd);
    is(&b, nfc);
    assert(u8id_error(&b) == U8ID_EOK_NORM && u8id_normalized(&b));
    assert(u8id_size(&b) == 2 * M && u8id_length(&b) == M);
    assert(u8id_equal(&a, &b) && u8id_hash(&a) == u8id_hash(&b));
    // and appended to a long one
    assert(u8id_assign(&b, nfc));
    assert(!u8id_normalized(&b));
    assert(u8id_append(&b, "e"));
    assert(u8id_append(&b, ACUTE));
    assert(u8id_normalized(&b));
    assert(u8id_size(&b) == 2 * M + 2 && u8id_length(&b) == M + 1 && u8id_back(&b) == 0xE9);
    assert(memcmp(u8id_c_str(&b), nfc, 2 * M) == 0);
    u8id_free(&b);
    // 513 bytes, 512 in NFC: libu8ident normalizes up to 512 bytes itself
    memcpy(nfd, nfc, 2 * S - 2);
    strcpy(nfd + 2 * S - 2, "e" ACUTE);
    u8id_free(&a);
    fresh();
    a = u8id_init_n(nfc, 2 * S);
    assert(u8id_check(nfd) == U8ID_EOK_NORM);
    b = u8id_init(nfd);
    assert(u8id_error(&b) == U8ID_EOK_NORM && u8id_normalized(&b));
    assert(u8id_size(&b) == 512 && u8id_length(&b) == S);
    assert(u8id_equal(&a, &b) && u8id_hash(&a) == u8id_hash(&b));
    assert(u8id_assign(&b, "e"));
    assert(u8id_append(&b, nfc + 2 * M - 2 * (S - 2)));
    assert(u8id_append(&b, "e"));
    assert(u8id_append(&b, ACUTE));
    assert(u8id_size(&b) == 2 * S - 1 && u8id_length(&b) == S);
    assert(u8id_front(&b) == 'e' && u8id_back(&b) == 0xE9);
    assert(u8id_normalized(&b));
    u8id_free(&a);
    u8id_free(&b);
    free(ascii);
    free(nfd);
    free(nfc);
}

// Without any u8id_set_profile the first check selects the default profile 4.
// Must run first: the profile is global state.
static void test_default_profile(void)
{
    u8id a;
    assert(u8id_check("_x") == U8ID_EOK);
    assert(u8id_check("a" THAI) == U8ID_EOK); // not with the profiles 2 and 3
    assert(u8id_check(CYRILLIC) == U8ID_ERR_SCRIPTS);
    assert(u8id_check(RUNIC) == U8ID_ERR_SCRIPT);
    a = u8id_init(CAFE_NFD);
    is(&a, CAFE_NFC);
    u8id_free(&a);
}

// The state of libu8ident is shared by the whole program: another source file
// may include <ctl/u8string.h> with CTL_U8STR_LIBU8IDENT, and normalize to
// another form than NFC. That resets the library and marks the profile, as here.
#if !defined CTL_U8STR_LIBU8IDENT && !defined CTL_U8ID_CUSTOM && !defined CTL_U8ID_LIBU8IDENT_C
static void test_shared_state(void)
{
    u8id a;
    assert(u8id_set_profile(2));
    assert(u8id_check("a" THAI) == U8ID_ERR_SCRIPTS);
    assert(ctl_u8ident_profile_ == 2 && ctl_u8ident_norm_ == (int)U8ID_NFC);
    assert(u8ident_init(U8ID_PROFILE_DEFAULT, U8ID_NFD, 0) == 0);
    ctl_u8ident_norm_ = (int)U8ID_NFD;
    ctl_u8ident_profile_ = -ctl_u8ident_profile_;
    // the next check selects profile 2, NFC and the Allowed characters again
    assert(u8id_check("a" THAI) == U8ID_ERR_SCRIPTS);
    assert(ctl_u8ident_profile_ == 2 && ctl_u8ident_norm_ == (int)U8ID_NFC);
    assert(u8id_check("\xC2\xAA") == U8ID_ERR_XID);
    assert(u8id_check(CAFE_NFD) == U8ID_EOK_NORM);
    a = u8id_init(CAFE_NFD);
    is(&a, CAFE_NFC);
    assert(u8id_normalized(&a));
    u8id_free(&a);
    assert(u8id_set_profile(4));
    assert(u8id_check("a" THAI) == U8ID_EOK);
}
#endif

// u8string normalizes with libu8ident too: to another form than NFC it
// initializes the library again. u8ident then selects its profile again.
#ifdef CTL_U8STR_LIBU8IDENT
static void test_u8string_backend(void)
{
    u8str s;
    u8id a;
    u8id_ctx_t c;
    fresh();
    assert(u8id_check("_x") == U8ID_EOK);
    c = u8id_new_ctx();
    assert(c != 0);
    s = u8str_init(CAFE_NFC);
    u8str_normalize(&s, U8STR_NFD);
    assert(s.size == 6 && memcmp(s.vector, CAFE_NFD, 7) == 0);
    // profile 4, NFC and the Allowed characters
    assert(u8id_check("_x") == U8ID_EOK);
    assert(u8id_check("\xC2\xAA") == U8ID_ERR_XID);
    assert(u8id_check("a" THAI) == U8ID_EOK);
    a = u8id_init(CAFE_NFD);
    is(&a, CAFE_NFC);
    assert(u8id_normalized(&a));
    u8id_free(&a);
    assert(u8id_check(CYRILLIC) == U8ID_ERR_SCRIPTS);
    // but the contexts are deleted
    assert(!u8id_set_ctx(c));
    assert(!u8id_free_ctx(c));
    u8str_free(&s);

    // a selected profile stays
    assert(u8id_set_profile(2));
    assert(u8id_check("a" THAI) == U8ID_ERR_SCRIPTS);
    a = u8id_init("abc");
    s = u8str_init("\xC3\x85ngstr\xC3\xB6m");
    u8str_normalize(&s, U8STR_NFD);
    assert(s.size == 12);
    assert(u8id_check("_x") == U8ID_EOK);
    assert(u8id_check("a" THAI) == U8ID_ERR_SCRIPTS); // single script
    assert(u8id_check("\xC2\xAA") == U8ID_ERR_XID);
    assert(u8id_check(CAFE_NFD) == U8ID_EOK_NORM);
    is(&a, "abc"); // the identifiers are not touched
    // back and forth
    u8str_normalize(&s, U8STR_NFC);
    assert(s.size == 10);
    assert(u8id_check("_x") == U8ID_EOK);
    u8str_normalize(&s, U8STR_NFKD);
    assert(u8id_check("a" THAI) == U8ID_ERR_SCRIPTS);
    assert(u8id_append(&a, "e" ACUTE));
    is(&a, "abc" E_ACUTE);
    // equal of u8string is by canonical equivalence, of u8ident by bytes
    u8str_assign(&s, "abce" ACUTE);
    assert(u8str_equal(&s, (u8str *)u8id_str(&a)));
    assert(u8id_compare(&a, "abce" ACUTE) != 0);
    assert(u8id_check("_x") == U8ID_EOK);
    assert(u8id_check("a" THAI) == U8ID_ERR_SCRIPTS);
    u8str_free(&s);
    u8id_free(&a);

    assert(u8id_set_profile(4));
    assert(u8id_check("a" THAI) == U8ID_EOK);
    s = u8str_init(CAFE_NFC);
    u8str_normalize(&s, U8STR_NFD);
    assert(u8id_check("a" THAI) == U8ID_EOK);
    assert(u8id_check("_x") == U8ID_EOK);
    u8str_free(&s);
}
#endif

int main(void)
{
    test_default_profile();
    test_synopsis();
    test_rule_encoding();
    test_rule_xid();
    test_rule_script();
    test_rule_scripts();
    test_rule_combine();
    test_contexts();
    test_profile();
    test_normalization();
    test_observers();
    test_invalid();
    test_error_str();
    test_assign();
    test_append();
    test_copy_swap_clear();
    test_access();
    test_init_n();
    test_ill_formed();
    test_long();
#ifdef CTL_U8STR_LIBU8IDENT
    test_u8string_backend();
#endif
#if !defined CTL_U8STR_LIBU8IDENT && !defined CTL_U8ID_CUSTOM && !defined CTL_U8ID_LIBU8IDENT_C
    test_shared_state();
#endif
#ifndef CTL_U8ID_CUSTOM
    u8ident_free();
#endif
    TEST_PASS(__FILE__);
    return 0;
}
