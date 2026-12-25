/* u8str: find and rfind of any ASCII character, and of any other single
   byte: that is repaired to U+FFFD and not found inside a code point */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char ascii[2] = {0, 0};
    char byte[2] = {0, 0};
    ascii[0] = NONDET_CHAR('a');
    byte[0] = NONDET_CHAR((char)0x9F);
    ASSUME(ascii[0] > 0);
    ASSUME((unsigned char)byte[0] >= 0x80);
    u8str s = u8str_init("a\xC3\x9F" "a");
    assert(u8str_find(&s, ascii) == (ascii[0] == 'a' ? 0 : U8STR_NPOS));
    assert(u8str_rfind(&s, ascii) == (ascii[0] == 'a' ? 3 : U8STR_NPOS));
    assert(u8str_find(&s, byte) == U8STR_NPOS);
    assert(u8str_rfind(&s, byte) == U8STR_NPOS);
    // but the U+FFFD is found
    u8str_append(&s, byte);
    assert(s.size == 7);
    assert(u8str_find(&s, byte) == 4);
    u8str_free(&s);
    return 0;
}
