/* forward_list: difference_range, symmetric_difference_range */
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
    /* a = {x, y, z} but only the range [x, y] is used; b = {y, z} */
    int av[] = {x, y, z};
    int bv[] = {y, z};
    slist_int a = slist_int_init(), b = slist_int_init();
    slist_int_assign_range(&a, av, av + 3);
    slist_int_assign_range(&b, bv, bv + 2);
    slist_int_it last = slist_int_begin(&a);
    slist_int_it_advance(&last, 2);

#define RANGES                                                                                                         \
    slist_int_it r1 = slist_int_begin(&a);                                                                             \
    slist_int_it l1 = last;                                                                                            \
    slist_int_it_range(&r1, &l1);                                                                                      \
    slist_int_it r2 = slist_int_begin(&b)
    {
        RANGES;
        slist_int d = slist_int_difference_range(&r1, &r2);
        assert(has(&d, &x, 1));
        slist_int_free(&d);
    }
    {
        RANGES;
        slist_int s = slist_int_symmetric_difference_range(&r1, &r2);
        int es[] = {x, z};
        assert(has(&s, es, 2));
        slist_int_free(&s);
    }
    slist_int_free(&a);
    slist_int_free(&b);
    return 0;
}
