/* hmap: init_from, assign, insert_range, merge, rehash, reserve, init_with */
#include "verify.h"

#define POD
#define TK int
#define T int
#include "ctl/hashmap.h"


static size_t int_hash(int *k) { return (size_t)(unsigned)*k; }
static int int_equal(int *a, int *b) { return *a == *b; }

int main(void)
{
    const int k1 = NONDET_INT(1);
    const int k2 = NONDET_INT(2);
    ASSUME(k1 != k2 && k1 >= 0 && k1 < 8 && k2 >= 0 && k2 < 8);
    hmap_int_int a = hmap_int_int_init_with(int_hash, int_equal);
    hmap_int_int_insert(&a, k1, 1);
    hmap_int_int b = hmap_int_int_init_from(&a);
    assert(b.size == 0 && b.hash == a.hash && b.max_load_factor == a.max_load_factor);
    hmap_int_int_insert(&b, k1, 5);
    hmap_int_int_insert(&b, k2, 2);
    // merge moves only k2, the duplicate k1 stays in b
    hmap_int_int_merge(&a, &b);
    assert(a.size == 2 && *hmap_int_int_at(&a, k1) == 1 && *hmap_int_int_at(&a, k2) == 2);
    assert(b.size == 1 && *hmap_int_int_at(&b, k1) == 5);
    // insert_range keeps existing keys
    hmap_int_int_it r = hmap_int_int_begin(&b);
    hmap_int_int_insert_range(&a, &r);
    assert(a.size == 2 && *hmap_int_int_at(&a, k1) == 1);
    assert(hmap_int_int_reserve(&a, 10));
    assert(a.capacity * a.max_load_factor >= 10);
    assert(hmap_int_int_rehash(&b, 16) && b.capacity >= 16);
    assert(*hmap_int_int_at(&a, k2) == 2 && *hmap_int_int_at(&b, k1) == 5);
    hmap_int_int_assign(&b, &a);
    assert(b.size == 2 && *hmap_int_int_at(&b, k2) == 2);
    hmap_int_int_free(&a);
    hmap_int_int_free(&b);
    return 0;
}
