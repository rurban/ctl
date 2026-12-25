/* u8str: key_compare is antisymmetric and reflexive, the empty string sorts
   first, for any two code points */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp1 = NONDET_UINT(0x1F600);
    const char32_t cp2 = NONDET_UINT(0x1F600);
    const char32_t want1 = verify_scalar(cp1);
    const char32_t want2 = verify_scalar(cp2);
    u8str a = u8str_init("");
    u8str b = u8str_init("");
    u8str_push_back(&a, cp1);
    u8str_push_back(&b, cp2);

    assert(u8str_key_compare(&a, &b) == -u8str_key_compare(&b, &a));
    assert(u8str_key_compare(&a, &a) == 0);
    assert(u8str_equal(&a, &b) == (want1 == want2));
    assert(u8str_compare(&a, "") > 0);
    u8str_free(&a);
    u8str_free(&b);
    return 0;
}
