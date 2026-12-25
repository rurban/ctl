/* u8str: replace of any range between two boundaries, clamped to the end */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const unsigned char orig[] = {'a', 0xC3, 0x9F, 'b', 0};
    const unsigned char by[] = {0xE2, 0x82, 0xAC, 0}; // U+20AC
    const size_t pos = NONDET_UINT(1);
    const size_t count = NONDET_UINT(2);
    u8str s = u8str_init((const char *)orig);
    ASSUME(u8str_is_char_boundary(&s, pos)); // 0, 1, 3 or 4
    ASSUME(count >= 4 - pos || u8str_is_char_boundary(&s, pos + count));
    const size_t n = count < 4 - pos ? count : 4 - pos;

    u8str_replace(&s, pos, count, (const char *)by);
    verify_invariants(&s);
    assert(s.size == 4 - n + 3);
    assert(u8str_at(&s, pos) == 0x20AC);
    verify_bytes(s.vector, orig, pos);
    verify_bytes(s.vector + pos + 3, orig + pos + n, 4 - pos - n);
    u8str_free(&s);
    return 0;
}
