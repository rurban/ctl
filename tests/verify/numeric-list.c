/* numeric.h on list (node iterators): accumulate, inner_product,
   partial_sum, exclusive_scan */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include "ctl/list.h"

static int minus(int *a, int *b)
{
    return *a - *b;
}

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    const int z = NONDET_INT(5);
    const int init = NONDET_INT(1);
    ASSUME(x > -8 && x < 8 && y > -8 && y < 8 && z > -8 && z < 8 && init > -8 && init < 8);
    list_int l = list_int_init();
    list_int_push_back(&l, x);
    list_int_push_back(&l, y);
    list_int_push_back(&l, z);

    assert(list_int_accumulate(&l, init, minus) == init - x - y - z);
    assert(list_int_inner_product(&l, &l, init, NULL, NULL) == init + x * x + y * y + z * z);
    list_int_partial_sum(&l, NULL);
    assert(*list_int_front(&l) == x && *list_int_back(&l) == x + y + z);
    list_int_exclusive_scan(&l, init, minus);
    // input now x, x+y, x+y+z
    list_int_it it = list_int_begin(&l);
    assert(*it.ref == init);
    list_int_it_next(&it);
    assert(*it.ref == init - x);
    list_int_it_next(&it);
    assert(*it.ref == init - x - (x + y));
    list_int_free(&l);
    return 0;
}
