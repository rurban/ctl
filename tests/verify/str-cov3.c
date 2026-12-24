/* string: insert_str, replace */
#include "verify.h"

#include "ctl/string.h"

int main(void)
{
    const char c = NONDET_CHAR('b');
    ASSUME(c >= 'a' && c <= 'c');
    char ins[2] = {c, 0};
    str s = str_init("ad");
    str_insert_str(&s, 1, ins);
    assert(s.size == 3 && s.vector[0] == 'a' && s.vector[1] == c && s.vector[2] == 'd');
    assert(s.vector[3] == '\0');
    str_replace(&s, 1, 1, "xy");
    assert(s.size == 4 && strcmp(s.vector, "axyd") == 0);
    str_replace(&s, 2, 9, ins);
    assert(s.size == 3 && s.vector[0] == 'a' && s.vector[1] == 'x' && s.vector[2] == c && s.vector[3] == 0);
    str_free(&s);
    return 0;
}
