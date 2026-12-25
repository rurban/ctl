/* u8str: insert_str at any boundary of any of U+00C0..U+00FF, and of an
   invalid byte and any ASCII character, repaired */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const unsigned char orig[] = {'a', 0xC3, 0x9F, 0};
    char buf[3] = {(char)0xC3, 0, 0};
    buf[1] = NONDET_CHAR((char)0xA9);
    ASSUME((unsigned char)buf[1] >= 0x80 && (unsigned char)buf[1] <= 0xBF);
    const size_t pos = NONDET_UINT(1);
    u8str s = u8str_init((const char *)orig);
    ASSUME(u8str_is_char_boundary(&s, pos)); // 0, 1 or 3

    u8str_insert_str(&s, pos, buf);
    verify_invariants(&s);
    assert(s.size == 5);
    assert(s.vector[pos] == 0xC3 && s.vector[pos + 1] == (char8_t)buf[1]);
    verify_bytes(s.vector, orig, pos);
    verify_bytes(s.vector + pos + 2, orig + pos, 3 - pos);

    buf[0] = (char)0xFF;
    buf[1] = NONDET_CHAR('x');
    ASSUME(buf[1] > 0);
    u8str_insert_str(&s, pos, buf);
    verify_invariants(&s);
    assert(s.size == 9);
    assert(u8str_at(&s, pos) == 0xFFFD && s.vector[pos + 3] == (char8_t)buf[1]);
    assert(s.vector[pos + 4] == 0xC3);
    verify_bytes(s.vector, orig, pos);
    // the empty string
    u8str_insert_str(&s, pos, "");
    assert(s.size == 9);
    u8str_free(&s);
    return 0;
}
