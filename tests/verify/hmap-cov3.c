/* hmap: copy, equal, erase_if, clear */
#include "verify.h"

#define POD
#define TK int
#define T int
#include "ctl/hashmap.h"

static int is_odd_val(int *k, int *v) { (void)k; return *v & 1; }

int main(void)
{
    const int k1 = NONDET_INT(1);
    ASSUME(k1 >= 0 && k1 < 4);
    const int k2 = k1 + 4;
    hmap_int_int m = hmap_int_int_init();
    hmap_int_int_insert(&m, k1, 11);
    hmap_int_int_insert(&m, k2, 20);
    hmap_int_int c = hmap_int_int_copy(&m);
    assert(hmap_int_int_equal(&c, &m));
    assert(hmap_int_int_erase_if(&c, is_odd_val) == 1);
    assert(c.size == 1 && !hmap_int_int_contains(&c, k1));
    assert(!hmap_int_int_equal(&c, &m));
    hmap_int_int_clear(&m);
    assert(m.size == 0 && hmap_int_int_find(&m, k2) == NULL);
    hmap_int_int_free(&c);
    hmap_int_int_free(&m);
    return 0;
}
