/* btree_set: 4 distinct values in any insert order split the root
   (BTSET_MAX_KEYS 3); front and back are the min and max */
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
    const int a1 = NONDET_INT(2);
    const int a2 = NONDET_INT(0);
    const int a3 = NONDET_INT(3);
    const int a4 = NONDET_INT(1);
    ASSUME(a1 >= 0 && a1 < 4 && a2 >= 0 && a2 < 4 && a3 >= 0 && a3 < 4 && a4 >= 0 && a4 < 4);
    ASSUME(a1 != a2 && a1 != a3 && a1 != a4 && a2 != a3 && a2 != a4 && a3 != a4);
    btset_int a = btset_int_init(compare3);
    btset_int_insert(&a, a1);
    btset_int_insert(&a, a2);
    btset_int_insert(&a, a3);
    btset_int_insert(&a, a4);
    assert(a.size == 4 && !a.root->leaf);
    assert(*btset_int_front(&a) == 0 && *btset_int_back(&a) == 3);
    btset_int_free(&a);
    return 0;
}
