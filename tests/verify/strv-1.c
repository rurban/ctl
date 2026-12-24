/* strv: find/rfind/find_first_of/substr stay in bounds */
#include "verify.h"

#include "ctl/strv.h"

int main(void)
{
    char buf[5] = {'a', 'b', 'a', 'c', 0};
    buf[1] = NONDET_CHAR('b');
    const unsigned off = NONDET_UINT(1);
    ASSUME(off <= 4);
    strv s = strv_init_n(buf, 4);
    strv a = strv_init("a");
    strv cs = strv_init("c");
    assert(strv_find(&s, &a) == 0);
    size_t r = strv_rfind(&s, &a);
    assert(r == 2 || (r == 1 && buf[1] == 'a'));
    assert(strv_find_first_of(&s, &cs) <= 3);
    strv sub = strv_substr(&s, off, STRV_NPOS);
    assert(sub.size == 4 - off);
    assert(sub.size == 0 || sub.data[0] == buf[off]);
    return 0;
}
