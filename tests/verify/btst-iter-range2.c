/* btree_set iterator on a tree with children (BTSET_MAX_KEYS 3, 4 values
   inserted as 3 1 4 2): equal_range and its distance for the keys 0 4 5
   (1 2 3: btst-iter-range)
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
    static const int keys[] = {0, 4, 5};
    for (int i = 0; i < 3; i++)
    {
        const int k = keys[i];
        const int in = k == 4;
        btset_int_it lo, hi;
        btset_int_equal_range(&a, k, &lo, &hi);
        assert(btset_int_it_distance(&lo, &hi) == in);
        if (in)
            assert(*lo.ref == k);
    }
    btset_int_free(&a);
    return 0;
}
