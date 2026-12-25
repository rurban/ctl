/* u8str: erase_n of any range between two boundaries, clamped to the end */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp = NONDET_UINT(0x20AC);
    const size_t pos = NONDET_UINT(1);
    const size_t count = NONDET_UINT(3);
    u8str s = u8str_init("a");
    u8str_push_back(&s, cp);
    u8str_push_back(&s, 'b');
    u8str orig = u8str_copy(&s);
    const size_t size = s.size;
    ASSUME(u8str_is_char_boundary(&s, pos));
    ASSUME(count >= size - pos || u8str_is_char_boundary(&s, pos + count));
    const size_t n = count < size - pos ? count : size - pos;

    u8str_erase_n(&s, pos, count);
    verify_invariants(&s);
    assert(s.size == size - n);
    verify_bytes(s.vector, orig.vector, pos);
    verify_bytes(s.vector + pos, orig.vector + pos + n, size - pos - n);
    u8str_free(&s);
    u8str_free(&orig);
    return 0;
}
