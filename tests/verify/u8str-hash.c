/* u8str: canonically equivalent strings hash equal, also after a
   modification */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    const char c = NONDET_CHAR('x');
    ASSUME(c > 0);
    u8str a = u8str_init("\xC3\x85");  // U+00C5
    u8str b = u8str_init("A\xCC\x8A"); // 'A' U+030A
    assert(u8str_hash(&a) == u8str_hash(&b));
    u8str_push_back(&a, (char32_t)c);
    u8str_push_back(&b, (char32_t)c);
    assert(u8str_hash(&a) == u8str_hash(&b));
    assert(!u8str_equal_bytes(&a, &b));
    assert(u8str_size(&a) == 3 && u8str_size(&b) == 4);
    u8str_free(&a);
    u8str_free(&b);
    return 0;
}
