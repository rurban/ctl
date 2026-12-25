/* u8str: is_normalized of a decomposed string */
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
    assert(u8str_is_normalized(&s, U8STR_NFC) == !pair);
    assert(u8str_is_normalized(&s, U8STR_NFD));
    assert(u8str_is_normalized(&s, U8STR_NORM_NONE));
    assert(s.size == 3 && s.vector[0] == 0x41 && s.vector[1] == 0xCC && s.vector[2] == (char8_t)buf[2]);
    u8str_free(&s);
    return 0;
}
