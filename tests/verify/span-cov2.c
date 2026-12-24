/* span: size, size_bytes of a nondet subspan */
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
    assert(span_int_size(&s) == 4 && span_int_size_bytes(&s) == 4 * sizeof(int));
    span_int sub = span_int_subspan(&s, off, cnt);
    assert(span_int_size(&sub) == cnt);
    assert(span_int_size_bytes(&sub) == cnt * sizeof(int));
    return 0;
}
