/* u8str: init_n of any 3 bytes is well-formed: the same bytes, or repaired */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[3];
    buf[0] = NONDET_CHAR('a');
    buf[1] = NONDET_CHAR((char)0xC3);
    buf[2] = NONDET_CHAR((char)0x9F);
    const bool valid = verify_wellformed((const unsigned char *)buf, 3);
    u8str s = u8str_init_n(buf, 3);
    verify_invariants(&s);
    // 1 to 3 code points, each of 1 to 3 bytes: a 4-byte one needs 4 bytes
    assert(u8str_size(&s) >= 1 && u8str_size(&s) <= 9);
    assert(!u8str_empty(&s));
    assert(u8str_capacity(&s) >= u8str_size(&s));
    assert(u8str_data(&s) == s.vector);
    assert(u8str_c_str(&s) == (const char *)s.vector);
    if (valid) // stored as is
        assert(s.size == 3 && memcmp(s.vector, buf, 3) == 0);
    else // at least one U+FFFD
        assert(s.size >= 3 && u8str_find_cp(&s, 0xFFFD) != U8STR_NPOS);
    // the first byte survives, if it can start the string
    if ((unsigned char)buf[0] < 0x80 && buf[0] != 0)
        assert(u8str_front(&s) == (char32_t)buf[0]);
    u8str_free(&s);
    assert(s.vector == NULL && s.size == 0);
    return 0;
}
