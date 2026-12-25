/* u8str: normalize NFC rewrites the stored bytes, with one backend call */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[4] = {0x41, (char)0xCC, 0, 0};
    buf[2] = NONDET_CHAR((char)0x8A);
    ASSUME((unsigned char)buf[2] >= 0x80 && (unsigned char)buf[2] <= 0xBF);
    const bool pair = (unsigned char)buf[2] == 0x8A;
    u8str s = u8str_init(buf);
    u8str_normalize(&s, U8STR_NFC);
    verify_invariants(&s);
    assert(verify_norm_calls == 1);
    if (pair)
        assert(s.size == 2 && s.vector[0] == 0xC3 && s.vector[1] == 0x85);
    else
        assert(s.size == 3 && s.vector[0] == 0x41 && s.vector[1] == 0xCC && s.vector[2] == (char8_t)buf[2]);
    // known to be NFC now
    assert(u8str_is_normalized(&s, U8STR_NFC));
    assert(verify_norm_calls == 1);
    u8str_free(&s);
    return 0;
}
