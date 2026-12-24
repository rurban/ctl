/* string: append, find, substr, compare, erase_if */
#include "verify.h"

#include "ctl/string.h"

static int is_x(char *c)
{
    return *c == 'x';
}

int main(void)
{
    const char c = NONDET_CHAR('a');
    ASSUME(c >= 'a' && c <= 'z' && c != 'x');
    str s = str_init("ab");
    str_push_back(&s, c);
    str_append(&s, "x");
    assert(s.size == 4);
    assert(s.vector[s.size] == '\0');
    assert(str_find(&s, "x") == 3 || c == 'x');
    str t = str_substr(&s, 0, 2);
    assert(str_compare(&t, "ab") == 0);
    assert(str_erase_if(&s, is_x) == 1);
    assert(s.size == 3 && *str_back(&s) == c);
    str_free(&t);
    str_free(&s);
    return 0;
}
