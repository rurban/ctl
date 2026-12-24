/* forward_list: union, intersection */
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
    int av[] = {x, y};
    int bv[] = {y, z};
    slist_int a = slist_int_init(), b = slist_int_init();
    slist_int_assign_range(&a, av, av + 2);
    slist_int_assign_range(&b, bv, bv + 2);

    slist_int u = slist_int_union(&a, &b);
    int eu[] = {x, y, z};
    assert(has(&u, eu, 3));
    slist_int i = slist_int_intersection(&a, &b);
    assert(has(&i, &y, 1));
    slist_int_free(&a);
    slist_int_free(&b);
    slist_int_free(&u);
    slist_int_free(&i);
    return 0;
}
