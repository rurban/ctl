/* strv: find_last_of find_first_not_of find_last_not_of */
#include "verify.h"

#include "ctl/strv.h"

int main(void)
{
    char buf[5] = {'x', 'a', 'x', 'b', 0};
    buf[2] = NONDET_CHAR('x');
    ASSUME(buf[2] == 'x' || buf[2] == 'a');
    strv s = strv_init_n(buf, 4);
    strv a = strv_init("a");
    strv x = strv_init("x");
    strv xa = strv_init("xab");
    assert(strv_find_last_of(&s, &a) == (buf[2] == 'a' ? 2u : 1u));
    assert(strv_find_first_not_of(&s, &x) == 1);
    assert(strv_find_last_not_of(&s, &x) == 3);
    assert(strv_find_first_not_of(&s, &xa) == STRV_NPOS);
    assert(strv_find_last_not_of(&s, &xa) == STRV_NPOS);
    strv b = strv_init("b");
    assert(strv_find_last_not_of(&s, &b) == 2);
    return 0;
}
