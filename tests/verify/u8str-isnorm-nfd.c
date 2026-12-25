/* u8str: is_normalized of a composed string */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    // U+00C0..U+00FF. U+00C5 decomposes to 'A' + U+030A.
    char buf[3] = {(char)0xC3, 0, 0};
    buf[1] = NONDET_CHAR((char)0x85);
    ASSUME((unsigned char)buf[1] >= 0x80 && (unsigned char)buf[1] <= 0xBF);
    const bool pair = (unsigned char)buf[1] == 0x85;
    u8str s = u8str_init(buf);
    assert(u8str_is_normalized(&s, U8STR_NFD) == !pair);
    assert(u8str_is_normalized(&s, U8STR_NFC));
    assert(s.size == 2 && s.vector[0] == 0xC3 && s.vector[1] == (char8_t)buf[1]);
    u8str_free(&s);
    return 0;
}
