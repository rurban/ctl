/* forward_list: merge, merge_range, broken_merge */
#include "verify.h"

#define POD
#define T int
#include "ctl/forward_list.h"

static int has(slist_int *l, const int *v, size_t n)
{
    if (slist_int_size(l) != n)
        return 0;
    size_t i = 0;
    foreach (slist_int, l, it)
        if (*it.ref != v[i++])
            return 0;
    return 1;
}

int main(void)
{
    const int x = NONDET_INT(1);
    const int y = NONDET_INT(2);
    const int z = NONDET_INT(3);
    ASSUME(x >= 0 && x < y && y < z && z <= 8);
    int av[] = {x, z};
    int bv[] = {y};
    int e3[] = {x, y, z};
    slist_int a = slist_int_init(), b = slist_int_init();
    slist_int_assign_range(&a, av, av + 2);
    slist_int_assign_range(&b, bv, bv + 1);

    slist_int_it r1 = slist_int_begin(&a);
    slist_int_it r2 = slist_int_begin(&b);
    slist_int m = slist_int_merge_range(&r1, &r2);
    assert(has(&m, e3, 3));
    slist_int_free(&m);

    slist_int_merge(&a, &b);
    assert(has(&a, e3, 3) && slist_int_empty(&b));

    int bm[] = {y, z + 1};
    slist_int_assign_range(&b, bm, bm + 2);
    slist_int_assign_range(&a, av, av + 2);
    slist_int_broken_merge(&a, &b);
    int e4[] = {x, y, z, z + 1};
    assert(has(&a, e4, 4) && slist_int_empty(&b));

    slist_int_free(&a);
    slist_int_free(&b);
    return 0;
}
