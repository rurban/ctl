/* u8str: a pure ASCII string is in every normalization form and never
   reaches the backend */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    buf[0] = NONDET_CHAR('A');
    buf[1] = NONDET_CHAR('z');
    ASSUME(buf[0] > 0 && buf[1] > 0);
    u8str a = u8str_init(buf);
    u8str b = u8str_init("Az");
    assert(u8str_is_normalized(&a, U8STR_NFC));
    assert(u8str_is_normalized(&a, U8STR_NFKD));
    assert(u8str_is_normalized(&a, U8STR_FCC));
    u8str_normalize(&a, U8STR_NFD);
    u8str_normalize(&a, U8STR_NFKC);
    assert(a.size == 2 && a.vector[0] == (char8_t)buf[0] && a.vector[1] == (char8_t)buf[1]);
    assert(u8str_equal(&a, &b) == (buf[0] == 'A' && buf[1] == 'z'));
    assert(u8str_equal(&a, &b) == u8str_equal_bytes(&a, &b));
    assert(u8str_key_compare(&a, &b) == u8str_compare_bytes(&a, &b));
    if (u8str_equal(&a, &b))
        assert(u8str_hash(&a) == u8str_hash(&b));
    assert(verify_norm_calls == 0);
    u8str_free(&a);
    u8str_free(&b);
    return 0;
}
