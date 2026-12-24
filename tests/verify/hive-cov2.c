/* hive: init_from copy equal swap splice insert_range */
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
    hive_int_insert(&h, a);
    hive_int_insert(&h, b);
    hive_int g = hive_int_init_from(&h);
    assert(hive_int_empty(&g) && g.compare == h.compare);
    hive_int c = hive_int_copy(&h);
    assert(hive_int_equal(&c, &h));
    hive_int_insert(&g, b);
    assert(!hive_int_equal(&g, &h));
    hive_int_swap(&g, &c);
    assert(g.size == 2 && c.size == 1);
    hive_int_splice(&c, &g);
    assert(c.size == 3 && g.size == 0 && hive_int_count(&c, b) == 2);
    hive_int_it r = hive_int_begin(&h);
    hive_int_insert_range(&g, &r);
    assert(hive_int_equal(&g, &h));
    hive_int_it r2 = hive_int_begin(&h);
    hive_int_insert_range(&h, &r2);
    assert(h.size == 4 && hive_int_count(&h, a) == 2 && hive_int_count(&h, b) == 2);
    hive_int_free(&h);
    hive_int_free(&g);
    hive_int_free(&c);
    return 0;
}
