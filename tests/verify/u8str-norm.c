/* u8str: normalized NFC with the model backend; the stored bytes do not
   change */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    // 'A' + U+0300..U+033F. With U+030A it composes to U+00C5.
    char buf[4] = {0x41, (char)0xCC, 0, 0};
    buf[2] = NONDET_CHAR((char)0x8A);
    ASSUME((unsigned char)buf[2] >= 0x80 && (unsigned char)buf[2] <= 0xBF);
    const bool pair = (unsigned char)buf[2] == 0x8A;
    u8str s = u8str_init(buf);
    u8str c = u8str_normalized(&s, U8STR_NFC);
    verify_invariants(&c);
    if (pair)
        assert(c.size == 2 && c.vector[0] == 0xC3 && c.vector[1] == 0x85);
    else
        assert(c.size == 3 && c.vector[0] == 0x41 && c.vector[1] == 0xCC && c.vector[2] == (char8_t)buf[2]);
    assert(s.size == 3 && s.vector[0] == 0x41 && s.vector[1] == 0xCC && s.vector[2] == (char8_t)buf[2]);
    u8str_free(&s);
    u8str_free(&c);
    return 0;
}
