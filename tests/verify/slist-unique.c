/* forward_list unique: runs of 3+ equal values collapse to one */
#include "verify.h"

#define POD
#define T int
#include "ctl/forward_list.h"

int main(void)
{
    const int a = NONDET_INT(1);
    const int b = NONDET_INT(2);
    ASSUME(a != b);
    slist_int l = slist_int_init();
    // front to back: b a a a b b
    slist_int_push_front(&l, b);
    slist_int_push_front(&l, b);
    slist_int_push_front(&l, a);
    slist_int_push_front(&l, a);
    slist_int_push_front(&l, a);
    slist_int_push_front(&l, b);
    slist_int_unique(&l);
    slist_int_it it = slist_int_begin(&l);
    assert(*it.ref == b);
    slist_int_it_next(&it);
    assert(*it.ref == a);
    slist_int_it_next(&it);
    assert(*it.ref == b);
    slist_int_it_next(&it);
    assert(slist_int_it_done(&it));
    slist_int_free(&l);
    return 0;
}
