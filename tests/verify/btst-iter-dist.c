/* btree_set iterator on a tree with children (BTSET_MAX_KEYS 3, 4 values
   inserted as 3 1 4 2): distance from begin to end
   (split so each part fits VERIFY_TIMEOUT; nondet insert orders: btst-ins4) */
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
    const int k = NONDET_INT(2);
    ASSUME(k >= 0 && k <= 5);
    btset_int a = btset_int_init(compare3);
    btset_int_insert(&a, 3);
    btset_int_insert(&a, 1);
    btset_int_insert(&a, 4);
    btset_int_insert(&a, 2);
    assert(a.size == 4 && !a.root->leaf);
    const int in = k >= 1 && k <= 4;
    (void)in;
    btset_int_it e = btset_int_end(&a);
    btset_int_it s = btset_int_begin(&a);
    assert(btset_int_it_distance(&s, &e) == 4);
    btset_int_free(&a);
    return 0;
}
