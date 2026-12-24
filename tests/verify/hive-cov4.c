/* hive: sort */
#include "verify.h"

#define CTL_HIVE_BLOCK 2
#define POD
#define T int
#include "ctl/hive.h"

int main(void)
{
    int a = NONDET_INT(3);
    int b = NONDET_INT(-2);
    int c = NONDET_INT(1);
    ASSUME(a >= -4 && a <= 4 && b >= -4 && b <= 4 && c >= -4 && c <= 4);
    hive_int h = hive_int_init();
    hive_int_insert(&h, a);
    hive_int_insert(&h, b);
    hive_int_insert(&h, c);
    hive_int_sort(&h);
    hive_int_it it = hive_int_begin(&h);
    int x = *it.ref;
    hive_int_it_next(&it);
    int y = *it.ref;
    hive_int_it_next(&it);
    int z = *it.ref;
    assert(x <= y && y <= z);
    assert(x + y + z == a + b + c);
    assert(hive_int_count(&h, a) >= 1 && hive_int_count(&h, b) >= 1 && hive_int_count(&h, c) >= 1);
    hive_int_free(&h);
    return 0;
}
