/* u8str: init of any 2 bytes stores them, or U+FFFD for each maximal
   ill-formed subpart, as an independent model of the repair */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned char want[7];
    buf[0] = NONDET_CHAR((char)0xE2);
    buf[1] = NONDET_CHAR((char)0x82); // a truncated U+20AC: one U+FFFD
    const size_t n = verify_repair2(buf, want);
    u8str s = u8str_init(buf);
    verify_invariants(&s);
    assert(u8str_size(&s) == n);
    verify_bytes(s.vector, want, n);
    assert(u8str_is_valid_utf8(buf) == (n == strlen(buf) && memcmp(want, buf, n) == 0));
    u8str_free(&s);
    return 0;
}
