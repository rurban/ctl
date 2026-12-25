/* u8str: normalize NFD, then NFC is the round trip of an NFC string */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[3] = {(char)0xC3, 0, 0};
    buf[1] = NONDET_CHAR((char)0x85);
    ASSUME((unsigned char)buf[1] >= 0x80 && (unsigned char)buf[1] <= 0xBF);
    const bool pair = (unsigned char)buf[1] == 0x85;
    u8str s = u8str_init(buf);
    u8str_normalize(&s, U8STR_NFD);
    verify_invariants(&s);
    if (pair)
        assert(s.size == 3 && s.vector[0] == 0x41 && s.vector[1] == 0xCC && s.vector[2] == 0x8A);
    else
        assert(s.size == 2 && s.vector[0] == 0xC3 && s.vector[1] == (char8_t)buf[1]);
    u8str_normalize(&s, U8STR_NFC);
    verify_invariants(&s);
    assert(s.size == 2 && s.vector[0] == 0xC3 && s.vector[1] == (char8_t)buf[1]);
    u8str_normalize(&s, U8STR_NORM_NONE);
    assert(s.size == 2 && s.vector[0] == 0xC3 && s.vector[1] == (char8_t)buf[1]);
    u8str_free(&s);
    return 0;
}
