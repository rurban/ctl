/* u8str: equal and hash by canonical equivalence, equal_bytes by the stored
   bytes, which do not change */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[4] = {0x41, (char)0xCC, 0, 0};
    buf[2] = NONDET_CHAR((char)0x8A);
    ASSUME((unsigned char)buf[2] >= 0x80 && (unsigned char)buf[2] <= 0xBF);
    const bool pair = (unsigned char)buf[2] == 0x8A;
    u8str a = u8str_init("\xC3\x85"); // U+00C5
    u8str b = u8str_init(buf);

    assert(u8str_equal(&a, &b) == pair);
    assert(u8str_equal(&b, &a) == pair);
    assert(u8str_equal(&b, &b));
    assert(!u8str_equal_bytes(&a, &b));
    if (pair)
        assert(u8str_hash(&a) == u8str_hash(&b));
    assert(a.size == 2 && a.vector[0] == 0xC3 && a.vector[1] == 0x85);
    assert(b.size == 3 && b.vector[0] == 0x41 && b.vector[1] == 0xCC && b.vector[2] == (char8_t)buf[2]);
    u8str_free(&a);
    u8str_free(&b);
    return 0;
}
