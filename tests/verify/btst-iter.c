/* btree_set iterator: node+slot traversal across splits (BTSET_MAX_KEYS 3,
   4 values give a root with children): next, prev, find, equal_range,
   advance, distance, front, back */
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
    const int a3 = NONDET_INT(4);
    const int a4 = NONDET_INT(2);
    ASSUME(a1 != a2 && a1 != a3 && a1 != a4 && a2 != a3 && a2 != a4 && a3 != a4);
    ASSUME(a1 >= 0 && a1 < 8 && a2 >= 0 && a2 < 8 && a3 >= 0 && a3 < 8 && a4 >= 0 && a4 < 8);
    btset_int a = btset_int_init(compare3);
    btset_int_insert(&a, a1);
    btset_int_insert(&a, a2);
    btset_int_insert(&a, a3);
    btset_int_insert(&a, a4);
    assert(a.size == 4 && !a.root->leaf);

    // forward: strictly ascending, 4 values
    int n = 0;
    int *prev = NULL;
    foreach (btset_int, &a, it)
    {
        assert(!prev || *prev < *it.ref);
        prev = it.ref;
        n++;
    }
    assert(n == 4 && prev == btset_int_back(&a));

    // backward from end visits the same values in reverse
    btset_int_it it = btset_int_end(&a);
    btset_int_it_prev(&it);
    assert(it.ref == btset_int_back(&a));
    btset_int_it_prev(&it);
    btset_int_it_prev(&it);
    btset_int_it_prev(&it);
    assert(it.ref == btset_int_front(&a));
    btset_int_it_prev(&it);
    assert(btset_int_it_done(&it));

    btset_int_it f = btset_int_find(&a, a3);
    assert(f.ref && *f.ref == a3);
    btset_int_it b = btset_int_begin(&a);
    btset_int_it_advance(&b, btset_int_it_index(&f));
    assert(b.ref == f.ref);
    btset_int_it lo, hi;
    btset_int_equal_range(&a, a4, &lo, &hi);
    assert(*lo.ref == a4 && btset_int_it_distance(&lo, &hi) == 1);
    btset_int_it e = btset_int_end(&a);
    btset_int_it s = btset_int_begin(&a);
    assert(btset_int_it_distance(&s, &e) == 4);
    btset_int_free(&a);
    return 0;
}
