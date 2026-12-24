/* btree_set iterator on a tree with children (BTSET_MAX_KEYS 3, 4 values
   inserted as 3 1 4 2): prev from end down to before begin, front, back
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
    btset_int_it it = btset_int_end(&a);
    for (int n = 4; n >= 1; n--)
    {
        btset_int_it_prev(&it);
        assert(!btset_int_it_done(&it) && *it.ref == n);
    }
    btset_int_it_prev(&it);
    assert(btset_int_it_done(&it));
    assert(*btset_int_front(&a) == 1 && *btset_int_back(&a) == 4);
    btset_int_free(&a);
    return 0;
}
