/* u8str: push_back of any char32_t, at/front/back/pop_back round trip */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp = NONDET_UINT(0x1F600);
    // not a scalar value, or U+0000: stored as U+FFFD
    const char32_t want = verify_scalar(cp);
    u8str s = u8str_init("a");
    u8str_push_back(&s, cp);
    verify_invariants(&s);
    assert(u8str_size(&s) == 1 + verify_cplen(want));
    assert(u8str_length(&s) == 2);
    assert(u8str_front(&s) == 'a');
    assert(u8str_at(&s, 0) == 'a');
    assert(u8str_at(&s, 1) == want);
    assert(u8str_back(&s) == want);
    u8str_pop_back(&s);
    verify_invariants(&s);
    assert(s.size == 1 && s.vector[0] == 'a');
    assert(u8str_back(&s) == 'a');
    u8str_pop_back(&s);
    verify_invariants(&s);
    assert(u8str_empty(&s) && u8str_length(&s) == 0);
    u8str_free(&s);
    return 0;
}
