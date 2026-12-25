/* u8str: find, rfind, find_cp, count around any code point of the BMP */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp = NONDET_UINT(0xDF);
    ASSUME(cp < 0x10000);
    const char32_t want = verify_scalar(cp);
    u8str s = u8str_init("a");
    u8str_push_back(&s, cp);
    u8str_push_back(&s, 'a');
    const size_t size = s.size;

    assert(u8str_find_cp(&s, cp) == (want == 'a' ? 0 : 1));
    assert(u8str_find_cp(&s, 'a') == 0);
    assert(u8str_count(&s, cp) == (want == 'a' ? 3 : 1));
    assert(u8str_count(&s, 'a') == (want == 'a' ? 3 : 2));
    assert(u8str_find(&s, "a") == 0);
    assert(u8str_rfind(&s, "a") == size - 1);
    assert(u8str_find(&s, "b") == (want == 'b' ? 1 : U8STR_NPOS));
    assert(u8str_rfind(&s, "b") == (want == 'b' ? 1 : U8STR_NPOS));
    // the empty needle
    assert(u8str_find(&s, "") == 0);
    assert(u8str_rfind(&s, "") == size);
    // itself
    assert(u8str_find(&s, u8str_c_str(&s)) == 0);
    assert(u8str_rfind(&s, u8str_c_str(&s)) == 0);
    u8str_free(&s);
    return 0;
}
