/* u8str: append of any 2 bytes appends them repaired */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned char want[7];
    buf[0] = NONDET_CHAR('x');
    buf[1] = NONDET_CHAR((char)0x80); // x, then a stray continuation byte
    const size_t n = verify_repair2(buf, want);
    u8str s = u8str_init("\xC3\x9F");
    u8str_append(&s, buf);
    verify_invariants(&s);
    assert(s.size == 2 + n);
    assert(s.vector[0] == 0xC3 && s.vector[1] == 0x9F);
    verify_bytes(s.vector + 2, want, n);
    u8str_free(&s);
    return 0;
}
