/* hive: assign assign_range remove_if */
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
    int c = NONDET_INT(3);
    ASSUME(a >= -4 && a <= 4 && b >= -4 && b <= 4 && c >= -4 && c <= 4);
    hive_int h = hive_int_init();
    hive_int_assign(&h, 2, a);
    assert(h.size == 2 && *hive_int_begin(&h).ref == a);
    int arr[3] = {a, b, c};
    hive_int_assign_range(&h, arr, arr + 3);
    assert(h.size == 3 && *hive_int_begin(&h).ref == a);
    size_t nneg = (a < 0) + (b < 0) + (c < 0);
    assert(hive_int_remove_if(&h, neg) == nneg && h.size == 3 - nneg);
    for (hive_int_it it = hive_int_begin(&h); !hive_int_it_done(&it); hive_int_it_next(&it))
        assert(*it.ref >= 0);
    hive_int_free(&h);
    return 0;
}
