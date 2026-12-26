/* Functional tests for flat_map (C++23) and flat_multimap (C++23).
   Pure C assertion tests of the documented CTL contract.
   SPDX-License-Identifier: MIT */

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* POD key/value pair, ordered by key only */
typedef struct
{
    int key;
    int value;
} intint;
static int intint_cmp(intint *a, intint *b)
{
    return a->key < b->key;
}
static int intint_eq(intint *a, intint *b)
{
    return a->key == b->key;
}
static intint kv(int k, int v)
{
    intint p;
    p.key = k;
    p.value = v;
    return p;
}

#define POD
#define NOT_INTEGRAL
#define T intint
#include <ctl/flat_map.h>

#define POD
#define NOT_INTEGRAL
#define T intint
#include <ctl/flat_multimap.h>

static void test_flat_map(void)
{
    fmap_intint m = fmap_intint_init(intint_cmp);
    m.equal = intint_eq;
    fmap_intint_insert(&m, kv(2, 20));
    fmap_intint_insert(&m, kv(1, 10));
    fmap_intint_insert(&m, kv(2, 999)); /* duplicate key ignored */
    assert(fmap_intint_size(&m) == 2);
    fmap_intint_it f = fmap_intint_find(&m, kv(2, 0));
    assert(!fmap_intint_it_done(&f) && f.ref->value == 20);
    /* insert_or_assign overwrites the mapped value */
    fmap_intint_insert_or_assign(&m, kv(2, 222));
    f = fmap_intint_find(&m, kv(2, 0));
    assert(f.ref->value == 222 && fmap_intint_size(&m) == 2);
    /* insert_or_assign of a new key inserts */
    int found = -1;
    fmap_intint_insert_or_assign_found(&m, kv(3, 30), &found);
    assert(found == 0 && fmap_intint_size(&m) == 3);
    fmap_intint_insert_or_assign_found(&m, kv(3, 33), &found);
    assert(found == 1 && fmap_intint_size(&m) == 3);
    /* keys stay sorted */
    int pk = -1;
    foreach (fmap_intint, &m, it)
    {
        assert(it.ref->key > pk);
        pk = it.ref->key;
    }
    assert(fmap_intint_contains(&m, kv(3, 0)));
    assert(fmap_intint_count(&m, kv(2, 0)) == 1);
    assert(fmap_intint_erase(&m, kv(1, 0)) == 1);
    assert(fmap_intint_size(&m) == 2);
    fmap_intint_free(&m);
}

static void test_flat_map_methods(void)
{
    fmap_intint m = fmap_intint_init(intint_cmp);
    m.equal = intint_eq;
    fmap_intint_insert(&m, kv(1, 10));
    fmap_intint_insert(&m, kv(3, 30));
    /* at by key, writable */
    intint *p = fmap_intint_at(&m, kv(3, 0));
    assert(p && p->key == 3 && p->value == 30);
    p->value = 33;
    assert(fmap_intint_at(&m, kv(3, 0))->value == 33);
    /* emplace_hint: good hint, and a duplicate key which is ignored */
    intint e = kv(2, 20);
    fmap_intint_it pos = fmap_intint_lower_bound(&m, kv(2, 0));
    fmap_intint_it it = fmap_intint_emplace_hint(&pos, &e);
    assert(it.ref->key == 2 && it.ref->value == 20 && fmap_intint_size(&m) == 3);
    e = kv(2, 99);
    pos = fmap_intint_end(&m);
    it = fmap_intint_emplace_hint(&pos, &e);
    assert(it.ref->value == 20 && fmap_intint_size(&m) == 3);
    /* insert_range keeps existing keys */
    fmap_intint o = fmap_intint_init(intint_cmp);
    o.equal = intint_eq;
    fmap_intint_insert(&o, kv(0, 0));
    fmap_intint_insert(&o, kv(3, 999));
    fmap_intint_insert(&o, kv(5, 50));
    fmap_intint_it r = fmap_intint_begin(&o);
    fmap_intint_insert_range(&m, &r);
    assert(fmap_intint_size(&m) == 5);
    assert(fmap_intint_at(&m, kv(3, 0))->value == 33);
    assert(fmap_intint_at(&m, kv(5, 0))->value == 50);
    /* extract */
    bool found;
    intint x = fmap_intint_extract(&m, kv(1, 0), &found);
    assert(found && x.key == 1 && x.value == 10 && fmap_intint_size(&m) == 4);
    fmap_intint_extract(&m, kv(1, 0), &found);
    assert(!found);
    /* replace takes over o's storage */
    fmap_intint_replace(&m, &o);
    assert(fmap_intint_size(&m) == 3 && fmap_intint_size(&o) == 0);
    assert(fmap_intint_at(&m, kv(3, 0))->value == 999);
    assert(!fmap_intint_contains(&m, kv(2, 0)));
    fmap_intint_free(&m);
    fmap_intint_free(&o);
}

static void test_flat_multimap(void)
{
    fmmap_intint m = fmmap_intint_init(intint_cmp);
    m.equal = intint_eq;
    fmmap_intint_insert(&m, kv(1, 10));
    fmmap_intint_insert(&m, kv(1, 11));
    fmmap_intint_insert(&m, kv(2, 20));
    fmmap_intint_insert(&m, kv(1, 12));
    assert(fmmap_intint_size(&m) == 4);
    assert(fmmap_intint_count(&m, kv(1, 0)) == 3);
    // at is positional (CTL extension), not a key lookup
    assert(fmmap_intint_at(&m, 2)->value == 12 && fmmap_intint_at(&m, 3)->key == 2);
    /* equal keys keep insertion order: 10, 11, 12 */
    fmmap_intint_it lo, hi;
    fmmap_intint_equal_range(&m, kv(1, 0), &lo, &hi);
    int expect[] = {10, 11, 12}, k = 0;
    for (fmmap_intint_it it = lo; it.ref != hi.ref; fmmap_intint_it_next(&it))
        assert(it.ref->value == expect[k++]);
    assert(k == 3);
    /* keys nondecreasing overall */
    int pk = -1;
    foreach (fmmap_intint, &m, it)
    {
        assert(it.ref->key >= pk);
        pk = it.ref->key;
    }
    assert(fmmap_intint_erase(&m, kv(1, 0)) == 3);
    assert(fmmap_intint_size(&m) == 1);
    fmmap_intint_free(&m);
}

static int odd_key(intint *p)
{
    return p->key & 1;
}

static void test_flat_map_more(void)
{
    fmap_intint m = fmap_intint_init(intint_cmp);
    m.equal = intint_eq;
    for (int k = 4; k >= 0; k--)
    {
        intint e = kv(k, k * 10);
        fmap_intint_it it = fmap_intint_emplace(&m, &e);
        assert(it.ref->key == k && it.ref->value == k * 10);
    }
    intint d = kv(2, 99);
    fmap_intint_emplace(&m, &d); /* duplicate ignored */
    assert(fmap_intint_size(&m) == 5 && fmap_intint_at(&m, kv(2, 0))->value == 20);
    fmap_intint c = fmap_intint_copy(&m);
    assert(fmap_intint_size(&c) == 5 && fmap_intint_equal(&m, &c));
    c.vector[0].key = 7; /* deep copy: m untouched */
    assert(m.vector[0].key == 0 && !fmap_intint_equal(&m, &c));
    c.vector[0].key = 0;
    assert(fmap_intint_equal(&m, &c));
    assert(fmap_intint_erase_if(&c, odd_key) == 2);
    assert(fmap_intint_size(&c) == 3 && !fmap_intint_equal(&m, &c));
    assert(c.vector[0].key == 0 && c.vector[1].key == 2 && c.vector[2].key == 4);
    fmap_intint_swap(&m, &c);
    assert(fmap_intint_size(&m) == 3 && fmap_intint_size(&c) == 5);
    assert(!fmap_intint_contains(&m, kv(1, 0)) && fmap_intint_contains(&c, kv(1, 0)));
    fmap_intint_clear(&c);
    assert(fmap_intint_empty(&c));
    fmap_intint_insert(&c, kv(1, 1));
    assert(fmap_intint_size(&c) == 1);
    fmap_intint_free(&m);
    fmap_intint_free(&c);
}

static int freed;
static void intint_count_free(intint *p)
{
    (void)p;
    freed++;
}

/* insert_or_assign frees the replaced pair, and inserts a missing key sorted */
static void test_flat_map_assign(void)
{
    fmap_intint m = fmap_intint_init(intint_cmp);
    m.equal = intint_eq;
    fmap_intint_it it = fmap_intint_insert_or_assign(&m, kv(5, 50)); /* new */
    assert(it.ref->key == 5 && it.ref->value == 50 && fmap_intint_size(&m) == 1);
    it = fmap_intint_insert_or_assign(&m, kv(3, 30)); /* new, before */
    assert(it.ref->key == 3 && fmap_intint_it_index(&it) == 0 && fmap_intint_size(&m) == 2);
    m.free = intint_count_free;
    freed = 0;
    it = fmap_intint_insert_or_assign(&m, kv(5, 55));
    assert(freed == 1 && it.ref->value == 55 && fmap_intint_size(&m) == 2);
    int found = -1;
    it = fmap_intint_insert_or_assign_found(&m, kv(3, 33), &found);
    assert(freed == 2 && found == 1 && it.ref->value == 33 && fmap_intint_size(&m) == 2);
    it = fmap_intint_insert_or_assign_found(&m, kv(4, 40), &found);
    assert(freed == 2 && found == 0 && fmap_intint_it_index(&it) == 1 && fmap_intint_size(&m) == 3);
    assert(m.vector[0].key == 3 && m.vector[1].key == 4 && m.vector[2].key == 5);
    assert(fmap_intint_at(&m, kv(5, 0))->value == 55);
    m.free = NULL;
    fmap_intint_free(&m);
}

int main(void)
{
    test_flat_map_assign();
    test_flat_map();
    test_flat_multimap();
    test_flat_map_methods();
    test_flat_map_more();
    printf("%s: PASS\n", __FILE__);
    return 0;
}
