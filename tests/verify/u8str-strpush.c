/* u8str: str_push_back appends another u8str and frees it */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp1 = NONDET_UINT(0xDF);
    const char32_t cp2 = NONDET_UINT(0x1F600);
    const char32_t want1 = verify_scalar(cp1);
    const char32_t want2 = verify_scalar(cp2);
    u8str s = u8str_init("");
    u8str t = u8str_init("");
    u8str_push_back(&s, cp1);
    u8str_push_back(&t, cp2);
    u8str_str_push_back(&s, t); // frees t
    verify_invariants(&s);
    assert(s.size == verify_cplen(want1) + verify_cplen(want2));
    assert(u8str_front(&s) == want1);
    assert(u8str_back(&s) == want2);
    assert(u8str_at(&s, verify_cplen(want1)) == want2);
    // the empty string
    u8str_str_push_back(&s, u8str_init(""));
    verify_invariants(&s);
    assert(s.size == verify_cplen(want1) + verify_cplen(want2));
    u8str_free(&s);
    return 0;
}
