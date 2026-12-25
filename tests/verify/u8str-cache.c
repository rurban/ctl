/* u8str: the NFC form is cached until the string is modified */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[4] = {0x41, (char)0xCC, 0, 0};
    buf[2] = NONDET_CHAR((char)0x8B);
    ASSUME((unsigned char)buf[2] >= 0x80 && (unsigned char)buf[2] <= 0xBF);
    const bool pair = (unsigned char)buf[2] == 0x8A;
    u8str s = u8str_init(buf);
    assert(u8str_is_normalized(&s, U8STR_NFC) == !pair);
    assert(verify_norm_calls == 1);
    assert(u8str_equal(&s, &s));
    assert(u8str_is_normalized(&s, U8STR_NFC) == !pair);
    assert(verify_norm_calls == 1);

    // a modification drops the cache. "A" is ASCII: no backend call
    u8str_pop_back(&s);
    assert(s.nfc == NULL);
    assert(u8str_is_normalized(&s, U8STR_NFC));
    assert(verify_norm_calls == 1);
    u8str_push_back(&s, 0x30A);
    assert(!u8str_is_normalized(&s, U8STR_NFC));
    assert(verify_norm_calls == 2);
    u8str_free(&s);
    return 0;
}
