/* u8str: reserve, shrink_to_fit, clear, capacity, max_size keep the contents
   and the terminating NUL */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp = NONDET_UINT(0x20AC);
    const size_t n = NONDET_UINT(20);
    ASSUME(n <= 40);
    u8str s = u8str_init("");
    assert(u8str_empty(&s) && u8str_capacity(&s) >= 15);
    verify_invariants(&s);
    u8str_push_back(&s, cp);
    u8str orig = u8str_copy(&s);

    u8str_reserve(&s, n);
    verify_invariants(&s);
    assert(u8str_capacity(&s) >= n && u8str_capacity(&s) >= 15);
    assert(u8str_capacity(&s) <= u8str_max_size());
    assert(u8str_equal_bytes(&s, &orig));

    u8str_shrink_to_fit(&s);
    verify_invariants(&s);
    assert(u8str_capacity(&s) == u8str_size(&s));
    assert(u8str_equal_bytes(&s, &orig));

    // grows again
    u8str_push_back(&s, cp);
    verify_invariants(&s);
    assert(s.size == 2 * orig.size);
    assert(memcmp(s.vector, orig.vector, orig.size) == 0);
    assert(memcmp(s.vector + orig.size, orig.vector, orig.size) == 0);

    const size_t capacity = u8str_capacity(&s);
    u8str_clear(&s);
    verify_invariants(&s);
    assert(u8str_empty(&s) && u8str_capacity(&s) == capacity);
    u8str_shrink_to_fit(&s);
    verify_invariants(&s);
    assert(u8str_capacity(&s) == 0);
    u8str_push_back(&s, 'a');
    verify_invariants(&s);
    assert(s.size == 1 && s.vector[0] == 'a');
    u8str_free(&s);
    u8str_free(&orig);
    return 0;
}
