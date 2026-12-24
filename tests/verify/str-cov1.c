/* string: begin, end, c_str, count, equal, key_compare, char_compare, char_equal */
#include "verify.h"

#include "ctl/string.h"

int main(void)
{
    const char c = NONDET_CHAR('b');
    ASSUME(c >= 'a' && c <= 'c');
    char buf[4] = {'a', c, 'a', 0};
    str s = str_init(buf);
    assert(str_begin(&s) == s.vector && str_end(&s) == s.vector + 3);
    assert(strcmp(str_c_str(&s), buf) == 0);
    assert(str_count(&s, 'a') == (c == 'a' ? 3 : 2));
    str t = str_init("aba");
    assert(str_equal(&s, &t) == (c == 'b'));
    int k = str_key_compare(&s, &t);
    assert(c == 'b' ? k == 0 : (c < 'b' ? k < 0 : k > 0));
    char a = 'a', b = 'b';
    assert(str_char_compare(&a, &b) && !str_char_compare(&b, &a));
    assert(str_char_equal(&a, &a) && !str_char_equal(&a, &b));
    str_free(&s);
    str_free(&t);
    return 0;
}
