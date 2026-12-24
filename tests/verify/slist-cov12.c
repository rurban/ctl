/* forward_list: difference, symmetric_difference, equal */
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

    slist_int d = slist_int_difference(&a, &b);
    assert(has(&d, &x, 1));
    slist_int s = slist_int_symmetric_difference(&a, &b);
    int es[] = {x, z};
    assert(has(&s, es, 2));

    slist_int c = slist_int_copy(&a);
    assert(slist_int_equal(&a, &c));
    assert(!slist_int_equal(&a, &b));
    slist_int_pop_front(&c);
    assert(!slist_int_equal(&a, &c));

    slist_int_free(&a);
    slist_int_free(&b);
    slist_int_free(&c);
    slist_int_free(&d);
    slist_int_free(&s);
    return 0;
}
