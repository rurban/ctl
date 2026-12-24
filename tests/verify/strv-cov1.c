/* strv: empty size data at front back begin end compare equal swap copy starts_with ends_with */
#include "verify.h"

#include "ctl/strv.h"

int main(void)
{
    char buf[4] = {'a', 'b', 'c', 0};
    buf[1] = NONDET_CHAR('b');
    ASSUME(buf[1] >= 'a' && buf[1] <= 'd');
    strv s = strv_init_n(buf, 3);
    strv e = strv_init("");
    assert(strv_empty(&e) && !strv_empty(&s) && strv_size(&s) == 3);
    assert(strv_data(&s) == buf && strv_begin(&s) == buf && strv_end(&s) == buf + 3);
    assert(strv_at(&s, 1) == buf[1] && strv_front(&s) == 'a' && strv_back(&s) == 'c');
    strv ab = strv_init("ab");
    int c = strv_compare(&s, &ab);
    assert(buf[1] < 'b' ? c < 0 : c > 0);
    assert(strv_compare(&ab, &e) > 0 && strv_compare(&e, &e) == 0);
    assert(strv_equal(&s, &s) && !strv_equal(&s, &ab));
    assert(strv_starts_with(&s, &ab) == (buf[1] == 'b'));
    strv bc = strv_init("bc");
    assert(strv_ends_with(&s, &bc) == (buf[1] == 'b'));
    char out[3] = {0, 0, 0};
    assert(strv_copy(&s, out, 5, 1) == 2 && out[0] == buf[1] && out[1] == 'c');
    strv_swap(&s, &ab);
    assert(ab.size == 3 && s.size == 2 && s.data[0] == 'a' && ab.data == buf);
    return 0;
}
