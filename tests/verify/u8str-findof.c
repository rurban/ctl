/* u8str: the _of searches take a set of code points, not of bytes */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp = NONDET_UINT(0xE3); // U+00E3 shares the lead byte of U+00DF
    ASSUME(cp < 0x10000);
    const char32_t want = verify_scalar(cp);
    const char *set = "a\xC3\x9F"; // 'a' and U+00DF
    const bool in = want == 'a' || want == 0xDF;
    u8str s = u8str_init("a");
    u8str_push_back(&s, cp);
    u8str_push_back(&s, 'b');
    const size_t size = s.size;

    assert(u8str_find_first_of(&s, set) == 0);
    assert(u8str_find_last_of(&s, set) == (in ? 1 : 0));
    assert(u8str_find_first_not_of(&s, set) == (in ? size - 1 : 1));
    assert(u8str_find_last_not_of(&s, set) == size - 1);
    // the empty set
    assert(u8str_find_first_of(&s, "") == U8STR_NPOS);
    assert(u8str_find_last_of(&s, "") == U8STR_NPOS);
    assert(u8str_find_first_not_of(&s, "") == 0);
    assert(u8str_find_last_not_of(&s, "") == size - 1);
    // nothing else
    u8str_pop_back(&s);
    u8str_pop_back(&s);
    assert(u8str_find_first_not_of(&s, set) == U8STR_NPOS);
    assert(u8str_find_last_not_of(&s, set) == U8STR_NPOS);
    u8str_free(&s);
    return 0;
}
