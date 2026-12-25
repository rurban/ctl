/* u8str: find and rfind of any of U+00C0..U+00FF: a match is a code point
   between two boundaries */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[3] = {(char)0xC3, 0, 0};
    buf[1] = NONDET_CHAR((char)0x9F);
    ASSUME((unsigned char)buf[1] >= 0x80 && (unsigned char)buf[1] <= 0xBF);
    u8str s = u8str_init("a\xC3\x9F" "a");
    const size_t first = u8str_find(&s, buf);
    const size_t last = u8str_rfind(&s, buf);
    if ((unsigned char)buf[1] == 0x9F)
    {
        assert(first == 1 && last == 1);
        assert(u8str_is_char_boundary(&s, first));
        assert(u8str_is_char_boundary(&s, first + 2));
    }
    else
        assert(first == U8STR_NPOS && last == U8STR_NPOS);
    u8str_free(&s);
    return 0;
}
