/* forward_list: iter_swap, reverse_range, move_range */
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
    ASSUME(x >= -8 && x <= 8 && y >= -8 && y <= 8 && z >= -8 && z <= 8);
    int av[] = {x, y, z};
    slist_int a = slist_int_init(), b = slist_int_init();
    slist_int_assign_range(&a, av + 1, av + 3);
    slist_int_push_front(&b, x);
    /* a = {y, z}, b = {x} */
    /* iter_swap swaps the two nodes, the iters keep their positions */
    slist_int_it i1 = slist_int_begin(&b);
    slist_int_it i2 = slist_int_begin(&a);
    slist_int_iter_swap(&i1, &i2);
    int e5[] = {x, z};
    assert(has(&b, &y, 1) && has(&a, e5, 2) && *i1.ref == y && *i2.ref == x);

    /* reverse_range the first 2 of {x, y, z} */
    slist_int_assign_range(&a, av, av + 3);
    slist_int_it first = slist_int_begin(&a);
    slist_int_it last = first;
    slist_int_it_advance(&last, 2);
    slist_int_it_range(&first, &last);
    slist_int_reverse_range(&first);
    int e6[] = {y, x, z};
    assert(has(&a, e6, 3) && *first.ref == y);

    /* move_range the last 2 of a to the end of b */
    first = slist_int_begin(&a);
    slist_int_it_advance(&first, 1);
    last = slist_int_end(&a);
    slist_int_it_range(&first, &last);
    slist_int *out = slist_int_move_range(&first, &b);
    assert(out == &b);
    int e7[] = {y, x, z};
    assert(has(&a, &y, 1) && has(&b, e7, 3));

    slist_int_free(&a);
    slist_int_free(&b);
    return 0;
}
