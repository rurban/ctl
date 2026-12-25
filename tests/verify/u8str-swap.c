/* u8str: swap, and assign of any 2 bytes */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned char want[7];
    buf[0] = NONDET_CHAR((char)0xC3);
    buf[1] = NONDET_CHAR((char)0x9F);
    const char32_t cp = NONDET_UINT(0x20AC);
    const size_t n = verify_repair2(buf, want);
    u8str s = u8str_init("a");
    u8str t = u8str_init("");
    u8str_push_back(&t, cp);
    const size_t len = t.size;

    u8str_swap(&s, &t);
    verify_invariants(&s);
    verify_invariants(&t);
    assert(s.size == len && u8str_front(&s) == verify_scalar(cp));
    assert(t.size == 1 && t.vector[0] == 'a');

    u8str_assign(&s, buf);
    verify_invariants(&s);
    assert(s.size == n);
    verify_bytes(s.vector, want, n);
    u8str_assign(&t, "");
    verify_invariants(&t);
    assert(u8str_empty(&t));
    u8str_free(&s);
    u8str_free(&t);
    return 0;
}
