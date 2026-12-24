/* btree_set iterator on a tree with children (BTSET_MAX_KEYS 3, 4 values
   inserted as 3 1 4 2): equal_range and its distance for the keys 1 2 3
   (leaf, leaf, root; 0 4 5: btst-iter-range2)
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
    btset_int a = btset_int_init(compare3);
    btset_int_insert(&a, 3);
    btset_int_insert(&a, 1);
    btset_int_insert(&a, 4);
    btset_int_insert(&a, 2);
    assert(a.size == 4 && !a.root->leaf);
    for (int k = 1; k <= 3; k++)
    {
        btset_int_it lo, hi;
        btset_int_equal_range(&a, k, &lo, &hi);
        assert(btset_int_it_distance(&lo, &hi) == 1 && *lo.ref == k);
    }
    btset_int_free(&a);
    return 0;
}
