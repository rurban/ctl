/* forward_list: disconnect, connect_before, connect_after, transfer_before, transfer_after */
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
    slist_int_assign_range(&a, av, av + 3);

    slist_int_node *n = a.head->next; /* y */
    slist_int_disconnect(&a, n);
    int e1[] = {x, z};
    assert(has(&a, e1, 2) && n->next == NULL);
    slist_int_connect_before(&a, a.head->next, n);
    assert(has(&a, av, 3));
    n = a.head; /* x */
    slist_int_disconnect(&a, n);
    slist_int_connect_after(&a, a.head->next, n);
    int e2[] = {y, z, x};
    assert(has(&a, e2, 3));

    /* transfer x to empty b, then z before it */
    slist_int_transfer_before(&b, &a, b.head, a.head->next->next);
    assert(has(&b, &x, 1));
    slist_int_transfer_before(&b, &a, b.head, a.head->next);
    int e3[] = {z, x};
    assert(has(&b, e3, 2) && has(&a, &y, 1));
    slist_int_transfer_after(&a, &b, a.head, b.head);
    int e4[] = {y, z};
    assert(has(&a, e4, 2) && has(&b, &x, 1));

    slist_int_free(&a);
    slist_int_free(&b);
    return 0;
}
