/* u8str: the iterator visits each code point once, forwards and backwards */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char32_t cp = NONDET_UINT(0x1F600);
    const char32_t want = verify_scalar(cp);
    const size_t len = verify_cplen(want);
    size_t n = 0;
    u8str s = u8str_init("a");
    u8str_push_back(&s, cp);
    u8str_push_back(&s, 'b');
    u8str_foreach(&s, i)
    {
        const size_t pos = u8str_it_index(&i);
        assert(u8str_is_char_boundary(&s, pos));
        assert(u8str_it_cp(&i) == u8str_at(&s, pos));
        assert(i.ref == s.vector + pos);
        n++;
    }
    assert(n == 3);

    u8str_it it = u8str_begin(&s);
    assert(!u8str_it_done(&it));
    assert(u8str_it_index(&it) == 0 && u8str_it_cp(&it) == 'a');
    u8str_it_next(&it);
    assert(u8str_it_index(&it) == 1 && u8str_it_cp(&it) == want);
    u8str_it_next(&it);
    assert(u8str_it_index(&it) == 1 + len && u8str_it_cp(&it) == 'b');
    u8str_it_next(&it);
    assert(u8str_it_done(&it));
    assert(u8str_it_index(&it) == s.size);

    u8str_it end = u8str_end(&s);
    assert(u8str_it_done(&end));
    assert(end.ref == it.ref);
    u8str_it_prev(&end);
    assert(u8str_it_index(&end) == 1 + len && u8str_it_cp(&end) == 'b');
    u8str_it_prev(&end);
    assert(u8str_it_index(&end) == 1 && u8str_it_cp(&end) == want);
    u8str_it_prev(&end);
    assert(u8str_it_index(&end) == 0 && u8str_it_cp(&end) == 'a');
    u8str_free(&s);
    return 0;
}
