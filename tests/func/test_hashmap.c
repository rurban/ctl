#include <assert.h>
#include <stdio.h>
#include <stddef.h>
#include <string.h>
typedef char *charp;

#define POD
#define TK int
#define T int
#include <ctl/hashmap.h>

#define POD
#define TK charp
#define T int
#include <ctl/hashmap.h>

// init_with: few hash values (many collisions), keys equal modulo 100
// (equal keys must hash equally)
static size_t mod7_hash(int *key)
{
    return (size_t)(*key % 100 % 7);
}

static int mod100_equal(int *a, int *b)
{
    return *a % 100 == *b % 100;
}

static int odd_key(int *key, int *value)
{
    (void)value;
    return *key & 1;
}

int main(void)
{
    // integral key: defaults to the stanford avalanche hash.
    hmap_int_int map = hmap_int_int_init();
    for (int i = 0; i < 256; i++)
        assert(hmap_int_int_insert(&map, i, i * 2));
    assert(map.size == 256 && hmap_int_int_size(&map) == 256);
    for (int i = 0; i < 256; i++)
        assert(*hmap_int_int_find(&map, i) == i * 2);
    assert(!hmap_int_int_insert(&map, 4, 99));
    assert(*hmap_int_int_find(&map, 4) == 8);
    assert(!hmap_int_int_insert_or_assign(&map, 4, 99));
    assert(*hmap_int_int_find(&map, 4) == 99);
    assert(hmap_int_int_erase(&map, 4));
    assert(!hmap_int_int_contains(&map, 4));

    assert(hmap_int_int_count(&map, 4) == 0);
    assert(hmap_int_int_count(&map, 5) == 1);

    hmap_int_int_it lo, hi;
    hmap_int_int_equal_range(&map, 5, &lo, &hi);
    assert(!hmap_int_int_it_done(&lo));
    assert(*hmap_int_int_it_key(&lo) == 5);
    assert(*hmap_int_int_it_ref(&lo) == 10);
    hmap_int_int_it_next(&lo);
    assert(lo.entry == hi.entry);

    hmap_int_int_equal_range(&map, 4, &lo, &hi);
    assert(hmap_int_int_it_done(&lo));
    assert(lo.entry == hi.entry);

    size_t seen = 0;
    for (hmap_int_int_it it = hmap_int_int_begin(&map); !hmap_int_int_it_done(&it); hmap_int_int_it_next(&it))
        seen++;
    assert(seen == map.size);

    hmap_int_int_clear(&map);
    assert(map.size == 0);
    assert(hmap_int_int_empty(&map));
    assert(hmap_int_int_find(&map, 5) == NULL);

    assert(hmap_int_int_reserve(&map, 1000));
    assert(map.capacity >= 1000);
    for (int i = 0; i < 500; i++)
        assert(hmap_int_int_insert(&map, i, i));
    assert(map.size == 500);
    {
        size_t cap = map.capacity;
        assert(hmap_int_int_rehash(&map, 4000));
        assert(map.capacity >= 4000 && map.capacity > cap);
        assert(map.size == 500);
        for (int i = 0; i < 500; i++)
            assert(*hmap_int_int_find(&map, i) == i);
        cap = map.capacity;
        assert(hmap_int_int_rehash(&map, 10)); // never shrinks below size
        assert(map.capacity == cap && map.size == 500);
    }

    hmap_int_int other = hmap_int_int_init();
    hmap_int_int_insert(&other, 999, 999);
    hmap_int_int_swap(&map, &other);
    assert(map.size == 1);
    assert(*hmap_int_int_find(&map, 999) == 999);
    assert(other.size == 500);
    hmap_int_int_free(&other);

    assert(hmap_int_int_max_size() > 0);
    float lf = hmap_int_int_load_factor(&map);
    assert(lf > 0.0f && lf <= 1.0f);

    hmap_int_int cp = hmap_int_int_copy(&map);
    assert(cp.size == map.size);
    assert(*hmap_int_int_find(&cp, 999) == 999);
    assert(cp.entries != map.entries);
    assert(hmap_int_int_insert(&cp, 12345, 1));
    assert(cp.size == 2);
    assert(hmap_int_int_find(&map, 12345) == NULL);

    hmap_int_int_assign(&map, &cp);
    assert(map.size == 2);
    assert(hmap_int_int_contains(&map, 12345));
    assert(map.entries != cp.entries);
    hmap_int_int_free(&cp);

    hmap_int_int mlf = hmap_int_int_init();
    hmap_int_int_max_load_factor(&mlf, 0.5f);
    assert(mlf.max_load_factor == 0.5f);
    for (int i = 0; i < 4; i++)
        assert(hmap_int_int_insert(&mlf, i, i));
    assert(mlf.size == 4);
    assert(mlf.capacity > 8); // grew at 50% load instead of the default 75%
    assert(hmap_int_int_load_factor(&mlf) <= 0.5f);
    hmap_int_int_free(&mlf);

    hmap_int_int_free(&map);

    // init_from: empty, same policy
    hmap_int_int a = hmap_int_int_init();
    hmap_int_int_max_load_factor(&a, 0.6f);
    hmap_int_int b = hmap_int_int_init_from(&a);
    assert(b.size == 0 && b.hash == a.hash && b.equal == a.equal && b.max_load_factor == 0.6f);

    // insert_or_assign overwrites, emplace/emplace_hint keep the existing value
    assert(hmap_int_int_insert_or_assign(&a, 1, 10));
    assert(!hmap_int_int_insert_or_assign(&a, 1, 11));
    assert(*hmap_int_int_at(&a, 1) == 11);
    int v = 20;
    hmap_int_int_it eit = hmap_int_int_emplace(&a, 2, &v);
    assert(*hmap_int_int_it_key(&eit) == 2 && *hmap_int_int_it_ref(&eit) == 20);
    v = 99;
    eit = hmap_int_int_emplace(&a, 1, &v);
    assert(*hmap_int_int_it_ref(&eit) == 11 && a.size == 2);
    v = 30;
    eit = hmap_int_int_emplace_hint(&eit, 3, &v);
    assert(*hmap_int_int_it_key(&eit) == 3 && *hmap_int_int_at(&a, 3) == 30);

    // insert_range from another map, equal
    hmap_int_int_it r = hmap_int_int_begin(&a);
    hmap_int_int_insert_range(&b, &r);
    assert(b.size == 3 && hmap_int_int_equal(&a, &b));
    *hmap_int_int_at(&b, 2) = 21;
    assert(!hmap_int_int_equal(&a, &b));
    hmap_int_int_erase(&b, 2);
    assert(!hmap_int_int_equal(&a, &b));

    // extract
    assert(hmap_int_int_extract(&a, 3, &v) && v == 30);
    assert(!hmap_int_int_contains(&a, 3) && a.size == 2);
    assert(!hmap_int_int_extract(&a, 3, &v));

    // merge: absent keys move, duplicates stay in other
    hmap_int_int_clear(&b);
    hmap_int_int_insert(&b, 1, 100);
    hmap_int_int_insert(&b, 5, 50);
    hmap_int_int_merge(&a, &b);
    assert(a.size == 3 && *hmap_int_int_at(&a, 1) == 11 && *hmap_int_int_at(&a, 5) == 50);
    assert(b.size == 1 && *hmap_int_int_at(&b, 1) == 100);

    // erase_if
    for (int i = 10; i < 50; i++)
        hmap_int_int_insert(&a, i, i);
    assert(hmap_int_int_erase_if(&a, odd_key) == 22);
    assert(a.size == 21 && hmap_int_int_contains(&a, 2) && !hmap_int_int_contains(&a, 11));
    for (int i = 10; i < 50; i += 2)
        assert(*hmap_int_int_at(&a, i) == i);

    hmap_int_int_free(&a);
    hmap_int_int_free(&b);

    // custom hash and equal: colliding hashes, and 5 and 105 are the same key
    hmap_int_int w = hmap_int_int_init_with(mod7_hash, mod100_equal);
    for (int i = 0; i < 100; i++)
        assert(hmap_int_int_insert(&w, i, i));
    assert(w.size == 100);
    assert(!hmap_int_int_insert(&w, 105, 7)); // keeps key 5
    assert(*hmap_int_int_find(&w, 5) == 5);
    assert(!hmap_int_int_insert_or_assign(&w, 105, 7)); // assigns key 5
    assert(w.size == 100);
    assert(*hmap_int_int_find(&w, 5) == 7);
    assert(*hmap_int_int_find(&w, 205) == 7);
    for (int i = 0; i < 100; i++)
        assert(*hmap_int_int_find(&w, i + 300) == (i == 5 ? 7 : i));
    assert(hmap_int_int_erase(&w, 342));
    assert(!hmap_int_int_contains(&w, 42) && w.size == 99);
    hmap_int_int_free(&w);

    // string key: defaults to wyhash + strcmp.
    hmap_charp_int smap = hmap_charp_int_init();
    char buf[256][16];
    for (int i = 0; i < 256; i++)
    {
        snprintf(buf[i], sizeof(buf[i]), "key%d", i);
        assert(hmap_charp_int_insert(&smap, buf[i], i));
    }
    assert(smap.size == 256);
    for (int i = 0; i < 256; i++)
        assert(*hmap_charp_int_find(&smap, buf[i]) == i);
    assert(!hmap_charp_int_insert(&smap, buf[4], 99));
    assert(*hmap_charp_int_find(&smap, buf[4]) == 4);
    assert(!hmap_charp_int_insert_or_assign(&smap, buf[4], 99));
    assert(*hmap_charp_int_find(&smap, buf[4]) == 99);
    assert(hmap_charp_int_erase(&smap, buf[4]));
    assert(!hmap_charp_int_contains(&smap, buf[4]));
    // distinct pointers, same contents: still found by value.
    char dup[16];
    strcpy(dup, buf[7]);
    assert(*hmap_charp_int_find(&smap, dup) == 7);
    assert(hmap_charp_int_count(&smap, dup) == 1);
    assert(hmap_charp_int_count(&smap, buf[4]) == 0);
    size_t sseen = 0;
    hmap_charp_int_it send = hmap_charp_int_end(&smap);
    assert(hmap_charp_int_it_done(&send));
    hmap_charp_int_it sit = hmap_charp_int_begin(&smap);
    assert(sit.entry != send.entry);
    for (; !hmap_charp_int_it_done(&sit); hmap_charp_int_it_next(&sit))
        sseen++;
    assert(sseen == smap.size);
    assert(sit.entry == send.entry && sit.container == send.container);
    hmap_charp_int_clear(&smap);
    assert(hmap_charp_int_empty(&smap));
    // empty: begin is end
    sit = hmap_charp_int_begin(&smap);
    send = hmap_charp_int_end(&smap);
    assert(sit.entry == send.entry);
    hmap_charp_int_free(&smap);
}
