/* flat_map: insert_or_assign_found (new key and overwrite of existing key) */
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
#include "ctl/flat_map.h"

int main(void)
{
    const int k1 = NONDET_INT(1);
    const int k2 = NONDET_INT(2);
    ASSUME(k1 >= 0 && k1 < 8 && k2 >= 0 && k2 < 8);
    fmap_kv m = fmap_kv_init(kv_less);
    int found = -1;
    fmap_kv_insert_or_assign_found(&m, pair(1, 10), &found);
    assert(found == 0);
    fmap_kv_insert_or_assign_found(&m, pair(k1, 11), &found);
    assert(found == (k1 == 1) && m.size == (k1 == 1 ? 1U : 2U));
    fmap_kv_it it = fmap_kv_insert_or_assign_found(&m, pair(k2, 12), &found);
    assert(found == (k2 == 1 || k2 == k1) && it.ref->key == k2 && it.ref->value == 12);
    assert(fmap_kv_at(&m, pair(1, 0))->value == (k2 == 1 ? 12 : k1 == 1 ? 11 : 10));
    assert(m.size == 1U + (k1 != 1) + (k2 != 1 && k2 != k1));
    for (size_t i = 1; i < m.size; i++)
        assert(m.vector[i - 1].key < m.vector[i].key);
    fmap_kv_free(&m);
    return 0;
}
