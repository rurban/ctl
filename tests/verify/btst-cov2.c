/* btree_set: init_from, copy, insert_range, swap, clear */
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
    ASSUME(a1 >= 0 && a1 < 8);
    btset_int a = btset_int_init(compare3);
    btset_int_insert(&a, 1);
    btset_int_insert(&a, a1);
    const size_t n = a1 == 1 ? 1 : 2;
    btset_int b = btset_int_init_from(&a);
    assert(b.size == 0 && b.compare == a.compare);
    btset_int_insert(&b, 5);
    btset_int_it r = btset_int_begin(&a);
    btset_int_insert_range(&b, &r);
    assert(b.size == n + (a1 != 5) && btset_int_contains(&b, a1));
    btset_int c = btset_int_copy(&a);
    assert(c.size == n && btset_int_contains(&c, 1) && btset_int_contains(&c, a1));
    btset_int_swap(&b, &c);
    assert(c.size == n + (a1 != 5) && b.size == n && btset_int_contains(&c, 5));
    btset_int_clear(&c);
    assert(c.size == 0 && !btset_int_contains(&c, 5));
    btset_int_free(&a);
    btset_int_free(&b);
    btset_int_free(&c);
    return 0;
}
