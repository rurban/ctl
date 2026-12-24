/* hive: erase_if unique */
#include "verify.h"

#define CTL_HIVE_BLOCK 2
#define POD
#define T int
#include "ctl/hive.h"

static int neg(int *x)
{
    return *x < 0;
}

int main(void)
{
    int a = NONDET_INT(1);
    int b = NONDET_INT(-2);
    ASSUME(a >= -4 && a <= 4 && b >= -4 && b <= 4);
    hive_int h = hive_int_init();
    hive_int_insert(&h, a);
    hive_int_insert(&h, a);
    hive_int_insert(&h, b);
    size_t u = hive_int_unique(&h);
    assert(u == (a == b ? 2u : 1u) && h.size == 3 - u);
    size_t nneg = (a < 0) + (a != b && b < 0);
    assert(hive_int_erase_if(&h, neg) == nneg && h.size == 3 - u - nneg);
    hive_int_free(&h);
    return 0;
}
