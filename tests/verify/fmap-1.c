/* flat_map: unique keys, at(key), insert_or_assign, erase, extract */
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
    const int k1 = NONDET_INT(2);
    const int k2 = NONDET_INT(1);
    const int k3 = NONDET_INT(3);
    const int v = NONDET_INT(5);
    ASSUME(k1 != k2 && k1 != k3 && k2 != k3 && v > 0 && v < 100);
    fmap_kv m = fmap_kv_init(kv_less);
    fmap_kv_insert(&m, pair(k1, v));
    fmap_kv_insert(&m, pair(k2, v + 1));
    fmap_kv_insert(&m, pair(k1, v + 9)); // duplicate key ignored
    assert(m.size == 2 && fmap_kv_at(&m, pair(k1, 0))->value == v);
    fmap_kv_insert_or_assign(&m, pair(k1, v + 2));
    fmap_kv_insert_or_assign(&m, pair(k3, v + 3));
    assert(m.size == 3);
    assert(fmap_kv_at(&m, pair(k1, 0))->value == v + 2);
    assert(fmap_kv_at(&m, pair(k3, 0))->value == v + 3);
    for (size_t i = 1; i < m.size; i++)
        assert(m.vector[i - 1].key < m.vector[i].key);
    bool found = false;
    kv got = fmap_kv_extract(&m, pair(k2, 0), &found);
    assert(found && got.value == v + 1 && m.size == 2);
    assert(!fmap_kv_contains(&m, pair(k2, 0)));
    fmap_kv_erase(&m, pair(k3, 0));
    assert(m.size == 1 && fmap_kv_contains(&m, pair(k1, 0)));
    fmap_kv_free(&m);
    return 0;
}
