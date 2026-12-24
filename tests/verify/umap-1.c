/* unordered_map: insert_or_assign overwrites, at, erase */
#include "verify.h"

typedef struct
{
    int key;
    int value;
} kv;

#define POD
#define NOT_INTEGRAL
#define T kv
#include "ctl/unordered_map.h"

static size_t kv_hash(kv *p)
{
    return (size_t)(unsigned)p->key;
}

static int kv_equal(kv *a, kv *b)
{
    return a->key == b->key;
}

static kv pair(int key, int value)
{
    kv p = {key, value};
    return p;
}

int main(void)
{
    const int k1 = NONDET_INT(1);
    const int k2 = NONDET_INT(2);
    const int v = NONDET_INT(5);
    ASSUME(k1 != k2 && k1 >= 0 && k1 < 8 && k2 >= 0 && k2 < 8 && v > 0 && v < 100);
    umap_kv a = umap_kv_init(kv_hash, kv_equal);
    umap_kv_insert_or_assign(&a, pair(k1, v));
    umap_kv_insert_or_assign(&a, pair(k2, v + 1));
    int found = 0;
    umap_kv_insert_or_assign_found(&a, pair(k1, v + 2), &found);
    assert(found);
    assert(a.size == 2);
    assert(umap_kv_at(&a, pair(k1, 0))->value == v + 2);
    assert(umap_kv_at(&a, pair(k2, 0))->value == v + 1);
    umap_kv_erase(&a, pair(k2, 0));
    assert(a.size == 1 && !umap_kv_contains(&a, pair(k2, 0)));
    umap_kv_free(&a);
    return 0;
}
