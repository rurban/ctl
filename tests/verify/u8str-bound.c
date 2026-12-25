/* u8str: is_char_boundary, floor_char_boundary, ceil_char_boundary at any
   position of 'a' + any code point */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp = NONDET_UINT(0x20AC);
    const size_t pos = NONDET_UINT(2);
    const size_t len = verify_cplen(verify_scalar(cp));
    u8str s = u8str_init("a");
    u8str_push_back(&s, cp);
    const size_t size = s.size;
    assert(size == 1 + len);
    const size_t lo = u8str_floor_char_boundary(&s, pos);
    const size_t hi = u8str_ceil_char_boundary(&s, pos);
    assert(u8str_is_char_boundary(&s, lo));
    assert(u8str_is_char_boundary(&s, hi));
    assert(lo <= hi && hi <= size);
    if (pos <= size)
    {
        const bool boundary = pos == 0 || pos == 1 || pos == size;
        assert(u8str_is_char_boundary(&s, pos) == boundary);
        assert(lo <= pos && pos <= hi);
        if (boundary)
            assert(lo == pos && hi == pos);
        else // inside the code point
            assert(lo == 1 && hi == size);
    }
    else // clamped
    {
        assert(!u8str_is_char_boundary(&s, pos));
        assert(lo == size && hi == size);
    }
    assert(!u8str_is_char_boundary(&s, U8STR_NPOS));
    u8str_free(&s);
    return 0;
}
