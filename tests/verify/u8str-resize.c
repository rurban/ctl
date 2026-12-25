/* u8str: resize shortens at a boundary, or grows by whole code points */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp = NONDET_UINT(0x20AC);
    const size_t n = NONDET_UINT(9);
    const char32_t want = verify_scalar(cp);
    const size_t len = verify_cplen(want);
    u8str s = u8str_init("a\xC3\x9F");
    ASSUME(n <= 3 + 2 * len);
    if (n <= 3)
        ASSUME(u8str_is_char_boundary(&s, n)); // 0, 1 or 3
    else
        ASSUME((n - 3) % len == 0);

    u8str_resize(&s, n, cp);
    verify_invariants(&s);
    assert(u8str_size(&s) == n);
    assert(memcmp(s.vector, "a\xC3\x9F", n < 3 ? n : 3) == 0);
    if (n > 3)
    {
        assert(u8str_at(&s, 3) == want);
        assert(u8str_back(&s) == want);
        u8str_pop_back(&s);
        assert(s.size == n - len);
    }
    u8str_free(&s);
    return 0;
}
