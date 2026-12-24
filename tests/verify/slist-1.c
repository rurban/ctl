/* forward_list: push_front, insert_after, reverse, sort, unique, remove,
   splice_after, erase_if */
#include "verify.h"

#define POD
#define T int
#include "ctl/forward_list.h"

static int is_neg(int *v)
{
    return *v < 0;
}

int main(void)
{
    const int a1 = NONDET_INT(3);
    const int a2 = NONDET_INT(1);
    const int a3 = NONDET_INT(2);
    ASSUME(a1 > 0 && a2 > 0 && a3 > 0 && a1 < 100 && a2 < 100 && a3 < 100);
    slist_int a = slist_int_init();
    slist_int_push_front(&a, a1);
    slist_int_push_front(&a, a2);
    slist_int_it it = slist_int_begin(&a);
    slist_int_insert_after(&it, a3);
    assert(*slist_int_front(&a) == a2);
    slist_int_sort(&a);
    int prev = *slist_int_front(&a);
    foreach (slist_int, &a, i)
    {
        assert(prev <= *i.ref);
        prev = *i.ref;
    }
    slist_int b = slist_int_init();
    slist_int_push_front(&b, -a1);
    slist_int_splice_after(&a, NULL, &b);
    assert(slist_int_empty(&b));
    assert(*slist_int_front(&a) == -a1);
    assert(slist_int_erase_if(&a, is_neg) == 1);
    slist_int_unique(&a);
    slist_int_reverse(&a);
    int n1 = 0;
    foreach (slist_int, &a, i)
        n1 += *i.ref == a1;
    assert(n1 == 1);
    slist_int_free(&a);
    slist_int_free(&b);
    return 0;
}
