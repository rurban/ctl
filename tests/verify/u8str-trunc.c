/* u8str: truncate at any boundary, nothing at or above the size */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp = NONDET_UINT(0x1F600);
    const size_t n = NONDET_UINT(1);
    u8str s = u8str_init("a");
    u8str_push_back(&s, cp);
    u8str_push_back(&s, 'b');
    u8str orig = u8str_copy(&s);
    const size_t size = s.size;
    ASSUME(n >= size || u8str_is_char_boundary(&s, n)); // 0, 1, size - 1

    u8str_truncate(&s, n);
    verify_invariants(&s);
    assert(s.size == (n < size ? n : size));
    verify_bytes(s.vector, orig.vector, s.size);
    assert(s.capacity == orig.capacity);
    u8str_truncate(&s, 0);
    verify_invariants(&s);
    assert(u8str_empty(&s));
    u8str_free(&s);
    u8str_free(&orig);
    return 0;
}
