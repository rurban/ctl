/* btree_set front, back, end, equal_range with 3 values */
#include "verify.h"

#define BTSET_MAX_KEYS 3
#define POD
#define T int
#include "ctl/btree_set.h"

static int compare3(int *l, int *r)
{
    return (*l > *r) - (*l < *r);
}

int main(void)
{
    const int a1 = NONDET_INT(3);
    const int a2 = NONDET_INT(1);
    const int a3 = NONDET_INT(2);
    ASSUME(a1 >= 0 && a1 < 8 && a2 >= 0 && a2 < 8 && a3 >= 0 && a3 < 8);
    ASSUME(a1 != a2 && a1 != a3 && a2 != a3);
    btset_int a = btset_int_init(compare3);
    btset_int_insert(&a, a1);
    btset_int_insert(&a, a2);
    btset_int_insert(&a, a3);
    const int lo = a1 < a2 ? (a1 < a3 ? a1 : a3) : (a2 < a3 ? a2 : a3);
    const int hi = a1 > a2 ? (a1 > a3 ? a1 : a3) : (a2 > a3 ? a2 : a3);
    assert(*btset_int_front(&a) == lo && *btset_int_back(&a) == hi);
    btset_int_it e = btset_int_end(&a);
    assert(btset_int_it_done(&e) && e.ref == NULL);
    btset_int_it l, u;
    btset_int_equal_range(&a, a3, &l, &u);
    assert(*l.ref == a3 && btset_int_it_distance(&l, &u) == 1);
    btset_int_equal_range(&a, 9, &l, &u);
    assert(btset_int_it_done(&l) && btset_int_it_done(&u));
    btset_int_free(&a);
    return 0;
}
