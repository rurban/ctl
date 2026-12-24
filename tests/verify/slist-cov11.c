/* forward_list: fast_sort, stable_sort, sort_range */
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
    int e3[] = {x, y, z};
    slist_int a = slist_int_init(), b = slist_int_init();
    int un[] = {z, x, y};
    slist_int_assign_range(&a, un, un + 3);
    slist_int_stable_sort(&a);
    assert(has(&a, e3, 3));
    slist_int_assign_range(&a, un, un + 3);
    slist_int_fast_sort(&a);
    assert(has(&a, e3, 3));

    /* sort_range on [z, x) of {y, z, x, y-1}... sort the middle 2 */
    int sr[] = {y, z, x, 9};
    slist_int_assign_range(&a, sr, sr + 4);
    slist_int_it first = slist_int_begin(&a);
    slist_int_it_advance(&first, 1);
    slist_int_it last = first;
    slist_int_it_advance(&last, 2);
    slist_int_it_range(&first, &last);
    slist_int_sort_range(&first);
    int es[] = {y, x, z, 9};
    assert(has(&a, es, 4));

    slist_int_free(&a);
    slist_int_free(&b);
    return 0;
}
