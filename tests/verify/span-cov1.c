/* span: empty data at begin end first last */
#include "verify.h"

#define T int
#include "ctl/span.h"

int main(void)
{
    int v[4];
    const int x = NONDET_INT(3);
    const unsigned n = NONDET_UINT(2);
    ASSUME(x >= -8 && x <= 8 && n <= 4);
    for (int i = 0; i < 4; i++)
        v[i] = x + i;
    span_int s = span_int_init(v, 4);
    assert(!span_int_empty(&s) && span_int_data(&s) == v);
    assert(*span_int_at(&s, 2) == x + 2);
    assert(span_int_end(&s) - span_int_begin(&s) == 4);
    span_int f = span_int_first(&s, n);
    assert(f.size == n && span_int_data(&f) == v);
    assert(span_int_empty(&f) == (n == 0));
    span_int l = span_int_last(&s, n);
    assert(l.size == n && span_int_begin(&l) == v + 4 - n && span_int_end(&l) == v + 4);
    if (n)
        assert(*span_int_at(&l, 0) == x + 4 - (int)n);
    return 0;
}
