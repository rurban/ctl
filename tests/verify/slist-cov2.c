/* forward_list: remove, erase, remove_if, unique_range, erase_after, erase_range, insert_range, insert_generic, has_cycle */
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

static int is_neg(int *v)
{
    return *v < 0;
}

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(5);
    ASSUME(x >= 0 && x <= 8 && y >= 0 && y <= 8 && x != y);
    slist_int a = slist_int_init();
    int arr[] = {x, x, y, x};
    slist_int_assign_range(&a, arr, arr + 4);
    assert(!slist_int_has_cycle(&a));

    /* unique_range over the first 3 nodes: {x,x,y} -> {x,y} */
    slist_int_it first = slist_int_begin(&a);
    slist_int_it last = first;
    slist_int_it_advance(&last, 3);
    slist_int_it_range(&first, &last);
    slist_int_it u = slist_int_unique_range(&first);
    assert(u.node == last.node);
    int e1[] = {x, y, x};
    assert(has(&a, e1, 3));

    assert(slist_int_remove(&a, x) == 2);
    assert(has(&a, &y, 1));
    int v = y;
    assert(slist_int_erase(&a, &v) == 1);
    assert(slist_int_empty(&a));

    /* insert_range at before_begin, then after a node */
    int src[] = {x, -1, y};
    slist_int b = slist_int_init();
    slist_int_assign_range(&b, src, src + 3);
    slist_int_it pos = slist_int_end(&a);
    pos.container = &a;
    slist_int_it r = slist_int_begin(&b);
    slist_int_insert_range(&pos, &r);
    assert(has(&a, src, 3));
    pos = slist_int_begin(&a);
    r = slist_int_begin(&b);
    slist_int_it_advance(&r, 2);
    slist_int_insert_generic(&pos, &r);
    int e2[] = {x, y, -1, y};
    assert(has(&a, e2, 4));

    assert(slist_int_remove_if(&a, is_neg) == 1);
    int e3[] = {x, y, y};
    assert(has(&a, e3, 3));

    /* erase_after head node */
    slist_int_erase_after(&a, a.head);
    int e4[] = {x, y};
    assert(has(&a, e4, 2));
    /* erase_after NULL erases head */
    slist_int_erase_after(&a, NULL);
    assert(has(&a, &y, 1));

    /* erase_range keeps range->node, erases up to end */
    slist_int_assign_range(&b, arr, arr + 4);
    first = slist_int_begin(&b);
    last = first;
    slist_int_it_advance(&last, 3);
    slist_int_it_range(&first, &last);
    slist_int_erase_range(&first);
    int e5[] = {x, x};
    assert(has(&b, e5, 2));

    /* make a cycle, detect, break it */
    b.head->next->next = b.head;
    assert(slist_int_has_cycle(&b));
    assert(slist_int_length(&b) == 0);
    b.head->next->next = NULL;
    assert(!slist_int_has_cycle(&b));

    slist_int_free(&a);
    slist_int_free(&b);
    return 0;
}
