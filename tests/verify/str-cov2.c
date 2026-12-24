/* string: rfind, find_first_of, find_last_of, find_first_not_of, find_last_not_of,
   find_first_of_range */
#include "verify.h"

#include "ctl/string.h"

int main(void)
{
    const char c = NONDET_CHAR('b');
    ASSUME(c >= 'a' && c <= 'c');
    char buf[5] = {'a', c, 'a', c, 0};
    str s = str_init(buf);
    assert(str_rfind(&s, "a") == (c == 'a' ? 3 : 2));
    char cs[2] = {c, 0};
    assert(str_rfind(&s, cs) == 3);
    assert(str_find_first_of(&s, "xc") == (c == 'c' ? 1 : SIZE_MAX));
    assert(str_find_last_of(&s, "ab") == (c == 'c' ? 2 : 3));
    assert(str_find_first_not_of(&s, "a") == (c == 'a' ? SIZE_MAX : 1));
    assert(str_find_last_not_of(&s, cs) == (c == 'a' ? SIZE_MAX : 2));
    str set = str_init("xc");
    str_it r1 = str_it_begin(&s);
    str_it r2 = str_it_begin(&set);
    bool found = str_find_first_of_range(&r1, &r2);
    assert(found == (c == 'c'));
    if (found)
        assert(str_it_index(&r1) == 1);
    str_free(&s);
    str_free(&set);
    return 0;
}
