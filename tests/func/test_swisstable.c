#include <assert.h>
#include <stddef.h>
static size_t int_hash(int *key) { return (size_t)(unsigned)*key * 2654435761u; }
static int int_equal(int *left, int *right) { return *left == *right; }
static int odd_key(int *key, int *value) { (void)value; return *key & 1; }
// homes every key at slot 7 of the initial capacity 8: one wrapping probe run
static size_t last_slot_hash(int *key) { (void)key; return 7; }
#define POD
#define TK int
#define T int
#include <ctl/swisstable.h>
int main(void) {
    swiss_int_int map = swiss_int_int_init(int_hash, int_equal);
    for (int i = 0; i < 256; i++) assert(swiss_int_int_insert(&map, i, i * 2));
    assert(map.size == 256 && swiss_int_int_size(&map) == 256);
    for (int i = 0; i < 256; i++) assert(*swiss_int_int_find(&map, i) == i * 2);
    assert(!swiss_int_int_insert(&map, 4, 99));
    assert(*swiss_int_int_find(&map, 4) == 8);
    assert(!swiss_int_int_insert_or_assign(&map, 4, 99));
    assert(*swiss_int_int_find(&map, 4) == 99);
    assert(swiss_int_int_erase(&map, 4));
    assert(!swiss_int_int_contains(&map, 4));

    assert(swiss_int_int_count(&map, 4) == 0);
    assert(swiss_int_int_count(&map, 5) == 1);

    swiss_int_int_it lo, hi;
    swiss_int_int_equal_range(&map, 5, &lo, &hi);
    assert(!swiss_int_int_it_done(&lo));
    assert(*swiss_int_int_it_key(&lo) == 5);
    assert(*swiss_int_int_it_ref(&lo) == 10);
    swiss_int_int_it_next(&lo);
    assert(lo.entry == hi.entry);

    swiss_int_int_equal_range(&map, 4, &lo, &hi);
    assert(swiss_int_int_it_done(&lo));
    assert(lo.entry == hi.entry);

    size_t seen = 0;
    for (swiss_int_int_it it = swiss_int_int_begin(&map); !swiss_int_int_it_done(&it); swiss_int_int_it_next(&it))
        seen++;
    assert(seen == map.size);

    swiss_int_int_clear(&map);
    assert(map.size == 0);
    assert(swiss_int_int_empty(&map));
    assert(swiss_int_int_find(&map, 5) == NULL);

    assert(swiss_int_int_reserve(&map, 1000));
    assert(map.capacity >= 1000);
    for (int i = 0; i < 500; i++) assert(swiss_int_int_insert(&map, i, i));
    assert(map.size == 500);
    {
        size_t cap = map.capacity;
        assert(swiss_int_int_rehash(&map, 4000));
        assert(map.capacity >= 4000 && map.capacity > cap);
        assert(map.size == 500);
        for (int i = 0; i < 500; i++) assert(*swiss_int_int_find(&map, i) == i);
        cap = map.capacity;
        assert(swiss_int_int_rehash(&map, 10)); // never shrinks below size
        assert(map.capacity == cap && map.size == 500);
    }

    swiss_int_int other = swiss_int_int_init(int_hash, int_equal);
    swiss_int_int_insert(&other, 999, 999);
    swiss_int_int_swap(&map, &other);
    assert(map.size == 1);
    assert(*swiss_int_int_find(&map, 999) == 999);
    assert(other.size == 500);
    swiss_int_int_free(&other);

    assert(swiss_int_int_max_size() > 0);
    assert(map.max_load_factor > 0.74f && map.max_load_factor < 0.76f);
    float lf = swiss_int_int_load_factor(&map);
    assert(lf > 0.0f && lf <= 1.0f);

    // copy: deep copy, independent storage
    swiss_int_int cp = swiss_int_int_copy(&map);
    assert(cp.size == map.size);
    assert(*swiss_int_int_find(&cp, 999) == 999);
    assert(cp.entries != map.entries);
    assert(swiss_int_int_insert(&cp, 12345, 1));
    assert(cp.size == 2);
    assert(swiss_int_int_find(&map, 12345) == NULL);

    // assign: replace contents with a copy of another table
    swiss_int_int_assign(&map, &cp);
    assert(map.size == 2);
    assert(swiss_int_int_contains(&map, 12345));
    assert(map.entries != cp.entries);
    swiss_int_int_free(&cp);

    // custom max_load_factor drives growth
    swiss_int_int mlf = swiss_int_int_init(int_hash, int_equal);
    swiss_int_int_max_load_factor(&mlf, 0.5f);
    assert(mlf.max_load_factor == 0.5f);
    for (int i = 0; i < 4; i++) assert(swiss_int_int_insert(&mlf, i, i));
    assert(mlf.size == 4);
    assert(mlf.capacity > 8); // grew at 50% load instead of the default 75%
    assert(swiss_int_int_load_factor(&mlf) <= 0.5f);
    swiss_int_int_free(&mlf);
    swiss_int_int_free(&map);

    // init_from: empty, same policy
    swiss_int_int a = swiss_int_int_init(int_hash, int_equal);
    swiss_int_int_max_load_factor(&a, 0.6f);
    swiss_int_int b = swiss_int_int_init_from(&a);
    assert(b.size == 0 && b.hash == a.hash && b.equal == a.equal && b.max_load_factor == 0.6f);

    // insert_or_assign overwrites, emplace/emplace_hint keep the existing value
    assert(swiss_int_int_insert_or_assign(&a, 1, 10));
    assert(!swiss_int_int_insert_or_assign(&a, 1, 11));
    assert(*swiss_int_int_at(&a, 1) == 11);
    int v = 20;
    swiss_int_int_it it = swiss_int_int_emplace(&a, 2, &v);
    assert(*swiss_int_int_it_key(&it) == 2 && *swiss_int_int_it_ref(&it) == 20);
    v = 99;
    it = swiss_int_int_emplace(&a, 1, &v);
    assert(*swiss_int_int_it_ref(&it) == 11 && a.size == 2);
    v = 30;
    it = swiss_int_int_emplace_hint(&it, 3, &v);
    assert(*swiss_int_int_it_key(&it) == 3 && *swiss_int_int_at(&a, 3) == 30);

    // insert_range from another map, equal
    swiss_int_int_it r = swiss_int_int_begin(&a);
    swiss_int_int_insert_range(&b, &r);
    assert(b.size == 3 && swiss_int_int_equal(&a, &b));
    *swiss_int_int_at(&b, 2) = 21;
    assert(!swiss_int_int_equal(&a, &b));
    swiss_int_int_erase(&b, 2);
    assert(!swiss_int_int_equal(&a, &b));

    // extract
    assert(swiss_int_int_extract(&a, 3, &v) && v == 30);
    assert(!swiss_int_int_contains(&a, 3) && a.size == 2);
    assert(!swiss_int_int_extract(&a, 3, &v));

    // merge: absent keys move, duplicates stay in other
    swiss_int_int_clear(&b);
    swiss_int_int_insert(&b, 1, 100);
    swiss_int_int_insert(&b, 5, 50);
    swiss_int_int_merge(&a, &b);
    assert(a.size == 3 && *swiss_int_int_at(&a, 1) == 11 && *swiss_int_int_at(&a, 5) == 50);
    assert(b.size == 1 && *swiss_int_int_at(&b, 1) == 100);

    // erase_if
    for (int i = 10; i < 50; i++) swiss_int_int_insert(&a, i, i);
    assert(swiss_int_int_erase_if(&a, odd_key) == 22);
    assert(a.size == 21 && swiss_int_int_contains(&a, 2) && !swiss_int_int_contains(&a, 11));
    for (int i = 10; i < 50; i += 2) assert(*swiss_int_int_at(&a, i) == i);

    // end: where the iteration stops
    swiss_int_int_it end = swiss_int_int_end(&a);
    assert(swiss_int_int_it_done(&end));
    swiss_int_int_it ai = swiss_int_int_begin(&a);
    assert(ai.entry != end.entry);
    size_t aseen = 0;
    for (; !swiss_int_int_it_done(&ai); swiss_int_int_it_next(&ai)) aseen++;
    assert(aseen == a.size);
    assert(ai.entry == end.entry && ai.container == end.container);
    // empty: begin is end
    swiss_int_int_clear(&a);
    ai = swiss_int_int_begin(&a);
    end = swiss_int_int_end(&a);
    assert(ai.entry == end.entry);

    swiss_int_int_free(&a);
    swiss_int_int_free(&b);

    // erase inside a probe run wrapping the table end: 1..5 sit at slots 7,0,1,2,3
    swiss_int_int w = swiss_int_int_init(last_slot_hash, int_equal);
    for (int i = 1; i <= 5; i++) assert(swiss_int_int_insert(&w, i, i * 10));
    assert(w.capacity == 8);
    assert(swiss_int_int_erase(&w, 2));  // slot 0: 3,4,5 shift back
    assert(!swiss_int_int_contains(&w, 2) && w.size == 4);
    assert(swiss_int_int_erase(&w, 1));  // slot 7: 3 shifts back across the end
    int wv = 0;
    assert(swiss_int_int_extract(&w, 4, &wv) && wv == 40);
    assert(w.size == 2 && !swiss_int_int_contains(&w, 1) && !swiss_int_int_contains(&w, 4));
    assert(*swiss_int_int_at(&w, 3) == 30 && *swiss_int_int_at(&w, 5) == 50);
    assert(!swiss_int_int_erase(&w, 4));
    swiss_int_int_free(&w);
}
