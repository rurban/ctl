/* forward_list: emplace_front, pop_front, resize, copy, swap, clear, size, length */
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
    ASSUME(x >= -8 && x <= 8 && y >= -8 && y <= 8);
    slist_int b = slist_int_init();
    slist_int_push_front(&b, x);
    slist_int_emplace_front(&b, (int *)&y);
    int e1[] = {y, x};
    assert(has(&b, e1, 2) && slist_int_length(&b) == 2);
    slist_int_pop_front(&b);
    assert(has(&b, &x, 1) && slist_int_length(&b) == 1);

    slist_int_resize(&b, 3, 7);
    int e2[] = {x, 7, 7};
    assert(has(&b, e2, 3) && slist_int_length(&b) == 3);
    slist_int_resize(&b, 1, 0);
    assert(has(&b, &x, 1));

    slist_int_push_front(&b, y);
    slist_int c = slist_int_copy(&b);
    assert(has(&c, e1, 2));
    slist_int a = slist_int_init();
    slist_int_swap(&a, &c);
    assert(has(&a, e1, 2) && slist_int_empty(&c));

    slist_int_clear(&a);
    assert(slist_int_empty(&a) && slist_int_size(&a) == 0 && slist_int_length(&a) == 0);
    slist_int_free(&a);
    slist_int_free(&b);
    slist_int_free(&c);
    return 0;
}
