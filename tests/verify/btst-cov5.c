/* btree_set: transform, transform_range, transform_it_range */
#include "verify.h"

#define BTSET_MAX_KEYS 3
#define POD
#define T int
#include "ctl/btree_set.h"

static int compare3(int *l, int *r)
{
    return (*l > *r) - (*l < *r);
}

static int neg(int *v)
{
    return -*v;
}
static int add(int *a, int *b)
{
    return *a + *b;
}

int main(void)
{
    const int x = NONDET_INT(2);
    ASSUME(x >= 1 && x < 8);
    btset_int a = btset_int_init(compare3);
    btset_int_insert(&a, 0);
    btset_int_insert(&a, x);
    btset_int t = btset_int_transform(&a, neg);
    assert(t.size == 2 && *btset_int_front(&t) == -x && *btset_int_back(&t) == 0);
    assert(a.size == 2 && *btset_int_back(&a) == x); // unchanged
    btset_int d = btset_int_init(compare3);
    btset_int_it r = btset_int_begin(&a);
    btset_int_transform_range(&r, btset_int_begin(&d), neg);
    assert(btset_int_equal(&d, &t));
    btset_int s = btset_int_init(compare3);
    r = btset_int_begin(&a);
    btset_int_it pos = btset_int_begin(&a);
    btset_int_transform_it_range(&r, &pos, btset_int_begin(&s), add);
    assert(s.size == 2 && *btset_int_front(&s) == 0 && *btset_int_back(&s) == 2 * x);
    btset_int_free(&s);
    btset_int_free(&d);
    btset_int_free(&t);
    btset_int_free(&a);
    return 0;
}
