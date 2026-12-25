/* u8str: a text argument may be the string itself or a part of it */
#include "verify.h"
#include "u8str.h"

int main(void)
{
    char c = NONDET_CHAR('b');
    ASSUME(c > 0);
    char buf[3] = {(char)0xC3, (char)0xA5, 0}; // U+00E5
    u8str s = u8str_init(buf);
    u8str_push_back(&s, (char32_t)c);
    u8str_shrink_to_fit(&s); // the append has to realloc
    // append the own suffix from the boundary 2
    u8str_append(&s, u8str_c_str(&s) + 2);
    assert(s.size == 4);
    assert(u8str_front(&s) == 0xE5);
    assert(u8str_at(&s, 2) == (char32_t)c && u8str_back(&s) == (char32_t)c);
    verify_invariants(&s);
    // replace the first code point by the own tail
    u8str_replace(&s, 0, 2, u8str_c_str(&s) + 3);
    assert(s.size == 3 && u8str_front(&s) == (char32_t)c);
    // insert the own start at a boundary
    u8str_truncate(&s, 1);
    u8str_push_back(&s, 0xE5);
    u8str_insert_str(&s, 1, u8str_c_str(&s) + 1);
    assert(s.size == 5 && u8str_at(&s, 1) == 0xE5 && u8str_back(&s) == 0xE5);
    verify_invariants(&s);
    u8str_free(&s);
    return 0;
}
