/* hashmap: insert keeps, insert_or_assign overwrites, find, erase, extract, at */
#include "verify.h"

#define POD
#define TK int
#define T int
#include "ctl/hashmap.h"

int main(void)
{
    const int k1 = NONDET_INT(1);
    const int k2 = NONDET_INT(2);
    ASSUME(k1 != k2 && k1 >= 0 && k1 < 8 && k2 >= 0 && k2 < 8);
    hmap_int_int m = hmap_int_int_init();
    assert(hmap_int_int_insert(&m, k1, 10));
    assert(hmap_int_int_insert(&m, k2, 20));
    assert(!hmap_int_int_insert(&m, k1, 11));
    assert(m.size == 2 && *hmap_int_int_at(&m, k1) == 10);
    assert(!hmap_int_int_insert_or_assign(&m, k1, 11));
    assert(m.size == 2 && *hmap_int_int_at(&m, k1) == 11);
    int v = 0;
    assert(hmap_int_int_extract(&m, k2, &v) && v == 20);
    assert(!hmap_int_int_contains(&m, k2));
    assert(hmap_int_int_erase(&m, k1));
    assert(m.size == 0);
    hmap_int_int_free(&m);
    return 0;
}
