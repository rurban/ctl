/* btree_set: emplace, emplace_hint, count, find, find_value, upper_bound, less, equivalent, extract, erase_if */
#include "verify.h"

#define BTSET_MAX_KEYS 3
#define POD
#define T int
#include "ctl/btree_set.h"

static int compare3(int *l, int *r)
{
    return (*l > *r) - (*l < *r);
}
static int is_odd(int *v)
{
    return *v & 1;
}

int main(void)
{
    const int a1 = NONDET_INT(3);
    ASSUME(a1 >= 0 && a1 < 8);
    btset_int a = btset_int_init(compare3);
    int v = 2;
    btset_int_it it = btset_int_emplace(&a, &v);
    assert(*it.ref == 2);
    v = 4;
    it = btset_int_emplace_hint(&it, &v);
    assert(*it.ref == 4 && a.size == 2);
    int x = 2, y = 4;
    assert(btset_int_less(&a, &x, &y) && !btset_int_less(&a, &y, &x));
    assert(btset_int_equivalent(&a, &x, &x) && !btset_int_equivalent(&a, &x, &y));
    assert(btset_int_count(&a, a1) == (size_t)(a1 == 2 || a1 == 4));
    assert((btset_int_find_value(&a, a1) != NULL) == (a1 == 2 || a1 == 4));
    it = btset_int_find(&a, a1);
    assert((it.ref != NULL) == (a1 == 2 || a1 == 4));
    it = btset_int_upper_bound(&a, a1);
    if (a1 < 2)
        assert(*it.ref == 2);
    else if (a1 < 4)
        assert(*it.ref == 4);
    else
        assert(it.ref == NULL);
    bool found = false;
    int got = btset_int_extract(&a, 2, &found);
    assert(found && got == 2 && a.size == 1);
    btset_int_insert(&a, 3);
    btset_int_insert(&a, 5);
    assert(btset_int_erase_if(&a, is_odd) == 2 && a.size == 1 && btset_int_contains(&a, 4));
    btset_int_free(&a);
    return 0;
}
