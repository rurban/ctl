/* u8str: the order of key_compare is the code point order, for any two code
   points */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp1 = NONDET_UINT(0xFFFF);
    const char32_t cp2 = NONDET_UINT(0x10000);
    const char32_t want1 = verify_scalar(cp1);
    const char32_t want2 = verify_scalar(cp2);
    u8str a = u8str_init("");
    u8str b = u8str_init("");
    u8str_push_back(&a, cp1);
    u8str_push_back(&b, cp2);

    const int cmp = u8str_key_compare(&a, &b);
    assert(cmp == (want1 < want2 ? -1 : want1 > want2));
    assert(u8str_compare_bytes(&a, &b) == cmp);
    assert(u8str_equal_bytes(&a, &b) == (want1 == want2));
    u8str_free(&a);
    u8str_free(&b);
    return 0;
}
