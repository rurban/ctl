/* hmap: emplace, find, begin, end, equal_range */
#include "verify.h"

#define POD
#define TK int
#define T int
#include "ctl/hashmap.h"


int main(void)
{
    const int k1 = NONDET_INT(1);
    ASSUME(k1 >= 0 && k1 < 4);
    const int k2 = k1 + 4;
    hmap_int_int m = hmap_int_int_init();
    int v1 = 11, v2 = 20;
    hmap_int_int_it it = hmap_int_int_emplace(&m, k1, &v1);
    assert(*hmap_int_int_it_ref(&it) == 11 && *hmap_int_int_it_key(&it) == k1);
    hmap_int_int_emplace(&m, k2, &v2);
    assert(*hmap_int_int_find(&m, k2) == 20 && hmap_int_int_find(&m, 9) == NULL);
    hmap_int_int_it e = hmap_int_int_end(&m);
    hmap_int_int_it i = hmap_int_int_begin(&m);
    int sum = *hmap_int_int_it_ref(&i);
    hmap_int_int_it_next(&i);
    sum += *hmap_int_int_it_ref(&i);
    hmap_int_int_it_next(&i);
    assert(sum == 31 && i.entry == e.entry);
    hmap_int_int_it lo, hi;
    hmap_int_int_equal_range(&m, k1, &lo, &hi);
    assert(*hmap_int_int_it_ref(&lo) == 11 && lo.entry != hi.entry);
    hmap_int_int_equal_range(&m, 9, &lo, &hi);
    assert(lo.entry == e.entry && hi.entry == e.entry);
    hmap_int_int_free(&m);
    return 0;
}
