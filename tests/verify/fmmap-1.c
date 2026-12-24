/* flat_multimap: duplicate keys keep insertion order, count, equal_range,
   positional at, erase removes all equal keys */
#include "verify.h"

typedef struct
{
    int key;
    int value;
} kv;

static int kv_less(kv *a, kv *b)
{
    return a->key < b->key;
}

static kv pair(int key, int value)
{
    kv p = {key, value};
    return p;
}

#define POD
#define NOT_INTEGRAL
#define T kv
#include "ctl/flat_multimap.h"

int main(void)
{
    const int k1 = NONDET_INT(2);
    const int k2 = NONDET_INT(1);
    ASSUME(k1 != k2);
    fmmap_kv m = fmmap_kv_init(kv_less);
    fmmap_kv_insert(&m, pair(k1, 10));
    fmmap_kv_insert(&m, pair(k2, 20));
    fmmap_kv_insert(&m, pair(k1, 11));
    fmmap_kv_insert(&m, pair(k1, 12));
    assert(m.size == 4);
    assert(fmmap_kv_count(&m, pair(k1, 0)) == 3);
    assert(fmmap_kv_count(&m, pair(k2, 0)) == 1);
    fmmap_kv_it lo, hi;
    fmmap_kv_equal_range(&m, pair(k1, 0), &lo, &hi);
    int expect = 10;
    for (fmmap_kv_it it = lo; it.ref != hi.ref; fmmap_kv_it_next(&it))
        assert(it.ref->key == k1 && it.ref->value == expect++);
    assert(expect == 13);
    // at is positional: index 0 is the smaller key
    assert(fmmap_kv_at(&m, 0)->key == (k1 < k2 ? k1 : k2));
    assert(fmmap_kv_erase(&m, pair(k1, 0)) == 3);
    assert(m.size == 1 && m.vector[0].key == k2);
    fmmap_kv_free(&m);
    return 0;
}
