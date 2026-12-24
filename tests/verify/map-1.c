/* map: insert_or_assign overwrites, at, contains, extract, erase */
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
    const int v = NONDET_INT(5);
    ASSUME(k1 != k2 && v > 0 && v < 100);
    map_kv a = map_kv_init(kv_compare);
    map_kv_insert_or_assign(&a, pair(k1, v));
    map_kv_insert_or_assign(&a, pair(k2, v + 1));
    map_kv_insert_or_assign(&a, pair(k1, v + 2));
    assert(a.size == 2);
    assert(map_kv_at(&a, pair(k1, 0))->value == v + 2);
    assert(map_kv_contains(&a, pair(k2, 0)));
    bool found = false;
    kv got = map_kv_extract(&a, pair(k2, 0), &found);
    assert(found && got.value == v + 1);
    assert(a.size == 1 && !map_kv_contains(&a, pair(k2, 0)));
    map_kv_erase(&a, pair(k1, 0));
    assert(a.size == 0);
    map_kv_free(&a);
    return 0;
}
