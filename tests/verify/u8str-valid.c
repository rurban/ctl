/* u8str: is_valid_utf8 agrees with an independent checker, utf8_length with
   the length of the repaired string */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[4] = {0, 0, 0, 0};
    buf[0] = NONDET_CHAR((char)0xE2);
    buf[1] = NONDET_CHAR((char)0x82);
    buf[2] = NONDET_CHAR('x'); // a truncated U+20AC, then x
    const size_t n = strlen(buf);
    const bool valid = verify_wellformed((const unsigned char *)buf, n);
    assert(u8str_is_valid_utf8(buf) == valid);
    const size_t length = u8str_utf8_length(buf);
    assert(length <= n);
    assert((length == 0) == (n == 0));
    u8str s = u8str_init(buf);
    verify_invariants(&s);
    assert(u8str_empty(&s) == (n == 0));
    if (valid)
        assert(s.size == n && memcmp(s.vector, buf, n) == 0);
    else // a maximal subpart of k bytes became the 3 bytes of U+FFFD
        assert(s.size >= 3 && s.size + 2 >= n && s.size <= 3 * n);
    // each code point has 1 to 3 bytes here
    assert(s.size >= length && s.size <= 3 * length);
    // u8str_length loops over the bytes: up to the unwind bound
    if (s.size <= 5)
        assert(u8str_length(&s) == length);
    u8str_free(&s);
    return 0;
}
