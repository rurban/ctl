/* forward_list: copy_range, copy_front_range, shuffle */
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
    const int z = NONDET_INT(4);
    ASSUME(x >= 0 && x <= 8 && y >= 0 && y <= 8 && z >= 0 && z <= 8);
    int av[] = {x, y};
    slist_int a = slist_int_init(), b = slist_int_init();
    slist_int_assign_range(&a, av, av + 2);
    slist_int_push_front(&b, z);

    slist_int_it r = slist_int_begin(&a);
    assert(slist_int_copy_range(&r, &b) == &b);
    int e1[] = {z, x, y};
    assert(has(&b, e1, 3));
    r = slist_int_begin(&a);
    slist_int_copy_front_range(&r, &b);
    int e2[] = {y, x, z, x, y};
    assert(has(&b, e2, 5));

    slist_int_push_front(&a, z);
    slist_int_shuffle(&a);
    assert(slist_int_size(&a) == 3 && !slist_int_has_cycle(&a));
    int sum = 0, cx = 0;
    foreach (slist_int, &a, it)
    {
        sum += *it.ref;
        cx += *it.ref == x;
    }
    assert(sum == x + y + z);
    assert(cx == (x == y) + (x == z) + 1);

    slist_int_free(&a);
    slist_int_free(&b);
    return 0;
}
