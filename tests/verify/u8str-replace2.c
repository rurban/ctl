/* u8str: replace of a code point by any of U+00C0..U+00FF, and by an invalid
   byte and any ASCII character, repaired */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[3] = {(char)0xC3, 0, 0};
    buf[1] = NONDET_CHAR((char)0xA9);
    ASSUME((unsigned char)buf[1] >= 0x80 && (unsigned char)buf[1] <= 0xBF);
    u8str s = u8str_init("a\xC3\x9F" "b");
    u8str_replace(&s, 1, 2, buf);
    verify_invariants(&s);
    assert(s.size == 4);
    assert(s.vector[0] == 'a' && s.vector[1] == 0xC3 && s.vector[2] == (char8_t)buf[1] && s.vector[3] == 'b');

    buf[0] = (char)0xFF;
    buf[1] = NONDET_CHAR('x');
    ASSUME(buf[1] > 0);
    u8str_replace(&s, 1, 2, buf);
    verify_invariants(&s);
    assert(s.size == 6);
    assert(s.vector[0] == 'a' && u8str_at(&s, 1) == 0xFFFD);
    assert(s.vector[4] == (char8_t)buf[1] && s.vector[5] == 'b');
    u8str_free(&s);
    return 0;
}
