/* hive: insert, erase_it keeps other addresses stable, slot reuse */
#include "verify.h"

#define CTL_HIVE_BLOCK 4
#define POD
#define T int
#include "ctl/hive.h"

int main(void)
{
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(2);
    const int a3 = NONDET_INT(3);
    ASSUME(a1 != a2 && a1 != a3 && a2 != a3);
    hive_int h = hive_int_init();
    hive_int_it i1 = hive_int_insert(&h, a1);
    hive_int_it i2 = hive_int_insert(&h, a2);
    int *p1 = i1.ref;
    hive_int_insert(&h, a3);
    assert(h.size == 3);
    hive_int_erase_it(&i2);
    assert(h.size == 2);
    assert(*p1 == a1);
    assert(!hive_int_contains(&h, a2));
    assert(hive_int_contains(&h, a3));
    hive_int_insert(&h, a2);
    assert(h.size == 3 && *p1 == a1);
    hive_int_free(&h);
    return 0;
}
