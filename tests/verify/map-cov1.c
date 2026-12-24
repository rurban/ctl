/* map: insert_or_assign_found (new key and overwrite of existing key) */
#include "verify.h"

typedef struct
{
    int key;
    int value;
} kv;

#define POD
#define NOT_INTEGRAL
#define T kv
#include "ctl/map.h"

static int kv_compare(kv *a, kv *b)
{
    return (a->key > b->key) - (a->key < b->key);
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
    ASSUME(k1 >= 0 && k1 < 8 && k2 >= 0 && k2 < 8);
    map_kv a = map_kv_init(kv_compare);
    int found = -1;
    map_kv_insert_or_assign_found(&a, pair(1, 10), &found);
    assert(found == 0);
    map_kv_insert_or_assign_found(&a, pair(k1, 11), &found);
    assert(found == (k1 == 1) && a.size == (k1 == 1 ? 1U : 2U));
    map_kv_it it = map_kv_insert_or_assign_found(&a, pair(k2, 12), &found);
    assert(found == (k2 == 1 || k2 == k1) && it.ref->key == k2 && it.ref->value == 12);
    assert(map_kv_at(&a, pair(k2, 0))->value == 12);
    assert(map_kv_at(&a, pair(1, 0))->value == (k2 == 1 ? 12 : k1 == 1 ? 11 : 10));
    assert(a.size == 1U + (k1 != 1) + (k2 != 1 && k2 != k1));
    map_kv_free(&a);
    return 0;
}
