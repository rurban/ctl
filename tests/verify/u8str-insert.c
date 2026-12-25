/* u8str: insert of any code point at any boundary, erase undoes it */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp1 = NONDET_UINT(0xDF);
    const char32_t cp = NONDET_UINT(0x20AC);
    const size_t pos = NONDET_UINT(1);
    const char32_t want = verify_scalar(cp);
    const size_t len = verify_cplen(want);
    ASSUME(cp1 < 0x800);
    u8str s = u8str_init("a");
    u8str_push_back(&s, cp1);
    u8str orig = u8str_copy(&s);
    assert(u8str_equal_bytes(&s, &orig));
    assert(orig.vector != s.vector);
    ASSUME(u8str_is_char_boundary(&s, pos));

    u8str_insert(&s, pos, cp);
    verify_invariants(&s);
    assert(s.size == orig.size + len);
    assert(u8str_at(&s, pos) == want);
    assert(u8str_is_char_boundary(&s, pos + len));
    // the bytes before and after are untouched
    assert(memcmp(s.vector, orig.vector, pos) == 0);
    assert(memcmp(s.vector + pos + len, orig.vector + pos, orig.size - pos) == 0);
    assert(!u8str_equal_bytes(&s, &orig));

    u8str_erase(&s, pos);
    verify_invariants(&s);
    assert(u8str_equal_bytes(&s, &orig));
    u8str_free(&s);
    u8str_free(&orig);
    return 0;
}
