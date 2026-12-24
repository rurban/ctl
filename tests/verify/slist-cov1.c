/* forward_list: assign, assign_range, assign_generic, tail, end, find, init_from */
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
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    ASSUME(x >= -8 && x <= 8 && y >= -8 && y <= 8 && x != y);
    slist_int a = slist_int_init();
    slist_int_assign(&a, 2, x);
    int e1[] = {x, x};
    assert(has(&a, e1, 2));
    slist_int_assign(&a, 1, y);
    assert(has(&a, &y, 1));
    int arr[] = {y, x, y};
    slist_int_assign_range(&a, arr, arr + 3);
    assert(has(&a, arr, 3));
    assert(slist_int_tail(&a)->value == y);

    slist_int b = slist_int_init_from(&a);
    assert(slist_int_empty(&b) && slist_int_tail(&b) == NULL);
    slist_int_it r = slist_int_begin(&a);
    slist_int_assign_generic(&b, &r);
    assert(has(&b, arr, 3));

    slist_int_it f = slist_int_find(&b, x);
    assert(f.node && *f.ref == x && f.node == b.head->next);
    slist_int_it e = slist_int_end(&b);
    assert(e.node == NULL);
    f = slist_int_find(&b, x + 100);
    assert(f.node == e.node);

    slist_int_free(&a);
    slist_int_free(&b);
    return 0;
}
