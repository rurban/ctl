/* hive: empty size capacity max_size reserve emplace emplace_hint begin end iter_at find count implicit_copy clear shrink_to_fit */
#include "verify.h"

#define CTL_HIVE_BLOCK 2
#define POD
#define T int
#include "ctl/hive.h"

int main(void)
{
    int a = NONDET_INT(1);
    int b = NONDET_INT(2);
    ASSUME(a != b);
    hive_int h = hive_int_init();
    assert(hive_int_empty(&h) && hive_int_size(&h) == 0 && hive_int_capacity(&h) == 0);
    assert(hive_int_max_size() >= 4);
    hive_int_reserve(&h, 3);
    assert(hive_int_capacity(&h) == 4);
    hive_int_it i1 = hive_int_emplace(&h, &a);
    assert(*i1.ref == a);
    hive_int_it i2 = hive_int_emplace_hint(&i1, &b);
    assert(*i2.ref == b);
    int c = hive_int_implicit_copy(&a);
    assert(c == a);
    hive_int_emplace(&h, &c);
    assert(hive_int_size(&h) == 3 && !hive_int_empty(&h));
    assert(hive_int_count(&h, a) == 2 && hive_int_count(&h, b) == 1);
    hive_int_it f = hive_int_find(&h, b);
    assert(f.ref == i2.ref);
    hive_int_it at = hive_int_iter_at(&h, i1.block, i1.index);
    assert(at.ref == i1.ref);
    int n = 0;
    hive_int_it e = hive_int_end(&h);
    assert(hive_int_it_done(&e));
    for (hive_int_it it = hive_int_begin(&h); !hive_int_it_done(&it); hive_int_it_next(&it))
        n++;
    assert(n == 3);
    hive_int_clear(&h);
    assert(hive_int_empty(&h) && hive_int_capacity(&h) == 0);
    hive_int_insert(&h, a);
    hive_int_insert(&h, a);
    hive_int_insert(&h, b);
    hive_int_it x = hive_int_find(&h, b);
    hive_int_erase_it(&x);
    assert(hive_int_capacity(&h) == 4);
    hive_int_shrink_to_fit(&h);
    assert(hive_int_capacity(&h) == 2 && hive_int_size(&h) == 2);
    hive_int_free(&h);
    return 0;
}
