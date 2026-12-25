/* unordered_map: equal compares values too, set_value_equal */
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

// values compare equal modulo 2
static int kv_value_equal(kv *a, kv *b)
{
    return a->key == b->key && (a->value & 1) == (b->value & 1);
}

int main(void)
{
    int k = 1;
    int v = NONDET_INT(2);
    ASSUME(v >= 0 && v < 4);
    umap_kv a = umap_kv_init(kv_hash, kv_equal);
    umap_kv b = umap_kv_init(kv_hash, kv_equal);
    kv p = {k, v};
    kv q = {k, v + 2};
    umap_kv_insert(&a, p);
    umap_kv_insert(&b, q);
    // no hook, POD: bytewise, so the different value makes them unequal
    assert(!umap_kv_equal(&a, &b));
    umap_kv_set_value_equal(&a, kv_value_equal);
    assert(a.value_equal == kv_value_equal);
    // same parity: equal through the hook
    assert(umap_kv_equal(&a, &b));
    umap_kv_insert_or_assign(&b, (kv){k, v + 1});
    assert(!umap_kv_equal(&a, &b));
    umap_kv_free(&a);
    umap_kv_free(&b);
    return 0;
}
