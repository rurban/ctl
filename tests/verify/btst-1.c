/* btree_set: insert, find, lower_bound, erase, merge */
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
    ASSUME(a1 != a2 && a1 != a3 && a2 != a3);
    ASSUME(a1 >= 0 && a1 < 8 && a2 >= 0 && a2 < 8 && a3 >= 0 && a3 < 8);
    btset_int a = btset_int_init(compare3);
    btset_int_insert(&a, a1);
    btset_int_insert(&a, a2);
    btset_int_insert(&a, a3);
    btset_int_insert(&a, a1);
    assert(a.size == 3);
    for (size_t i = 1; i < a.size; i++)
        assert(*btset_int_at(&a, i - 1) < *btset_int_at(&a, i));
    assert(btset_int_contains(&a, a2));
    assert(*btset_int_lower_bound(&a, a3).ref == a3);
    assert(btset_int_erase(&a, a3));
    assert(!btset_int_contains(&a, a3));
    btset_int b = btset_int_init(compare3);
    btset_int_insert(&b, a3);
    btset_int m = btset_int_merge(&a, &b);
    assert(m.size == 3 && a.size == 2 && b.size == 1);
    btset_int_free(&m);
    btset_int_free(&b);
    btset_int_free(&a);
    return 0;
}
