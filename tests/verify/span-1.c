/* span: at/front/back/subspan within bounds */
#include "verify.h"

#define T int
#include "ctl/span.h"

int main(void)
{
    int values[4] = {1, 2, 3, 4};
    const unsigned off = NONDET_UINT(1);
    const unsigned cnt = NONDET_UINT(2);
    ASSUME(off <= 4 && cnt <= 4 - off);
    span_int s = span_int_init(values, 4);
    assert(*span_int_front(&s) == 1 && *span_int_back(&s) == 4);
    span_int sub = span_int_subspan(&s, off, cnt);
    assert(sub.size == cnt);
    if (cnt)
        assert(*span_int_front(&sub) == values[off]);
    return 0;
}
