/* u8str: normalized NFD and NORM_NONE with the model backend */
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
    u8str d = u8str_normalized(&s, U8STR_NFD);
    verify_invariants(&d);
    if (pair)
        assert(d.size == 3 && d.vector[0] == 0x41 && d.vector[1] == 0xCC && d.vector[2] == 0x8A);
    else
        assert(d.size == 2 && d.vector[0] == 0xC3 && d.vector[1] == (char8_t)buf[1]);
    u8str n = u8str_normalized(&s, U8STR_NORM_NONE);
    assert(n.vector != s.vector);
    assert(u8str_equal_bytes(&n, &s));
    assert(s.size == 2 && s.vector[0] == 0xC3 && s.vector[1] == (char8_t)buf[1]);
    u8str_free(&s);
    u8str_free(&d);
    u8str_free(&n);
    return 0;
}
