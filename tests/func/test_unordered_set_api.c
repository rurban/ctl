// Deterministic tests of the unordered_set/unordered_map API parts which the
// randomized STL comparisons in test_unordered_set.cc and test_unordered_map.cc
// do not reach: bucket introspection, iterator helpers, chains of colliding
// keys with a cached hash, overlapping set operations and the map upserts.
#include "../test.h"

typedef struct
{
    int *p;
} box;

static int box_live = 0; // allocation balance: detects leaks and double frees

static box box_init(int v)
{
    box b;
    b.p = (int *)malloc(sizeof(int));
    *b.p = v;
    box_live++;
    return b;
}

static void box_free(box *b)
{
    free(b->p);
    b->p = NULL;
    box_live--;
}

static box box_copy(box *b)
{
    return box_init(*b->p);
}

// identity: bucket = value % bucket_count
static size_t box_hash(box *b)
{
    return (size_t)*b->p;
}

static int box_equal(box *a, box *b)
{
    return *a->p == *b->p;
}

typedef struct
{
    int key;
    int value;
} kv;

static size_t kv_hash(kv *a)
{
    return (size_t)a->key;
}

static int kv_equal(kv *a, kv *b)
{
    return a->key == b->key;
}

static int kv_value_equal(kv *a, kv *b)
{
    return a->value == b->value;
}

#define CTL_USET_CACHED_HASH
#define T box
#include <ctl/unordered_set.h>

#define POD
#define NOT_INTEGRAL
#define T kv
#include <ctl/unordered_map.h>

static uset_box make_set(int from, int to)
{
    uset_box s = uset_box_init(box_hash, box_equal);
    for (int i = from; i <= to; i++)
        uset_box_insert(&s, box_init(i));
    return s;
}

static bool has(uset_box *s, int v)
{
    box key = box_init(v);
    bool found = uset_box_find_node(s, key) != NULL;
    box_free(&key);
    return found;
}

static void test_buckets(void)
{
    uset_box s = uset_box_init(box_hash, box_equal);
    assert(uset_box_bucket_count(&s) == 8);
    assert(uset_box_bucket_count(&s) == s.bucket_max + 1);
    // empty, but with buckets
    uset_box_it it = uset_box_begin(&s);
    assert(uset_box_it_done(&it));

    bool found = true;
    box key = box_init(0);
    box d = uset_box_extract(&s, key, &found);
    assert(!found && d.p == NULL);

    // 0, 8 and 16 collide in bucket 0, with different hashes
    uset_box_insert(&s, box_init(0));
    uset_box_insert(&s, box_init(8));
    uset_box_insert(&s, box_init(16));
    uset_box_insert(&s, box_init(1));
    assert(s.size == 4);
    *key.p = 8;
    assert(uset_box_bucket(&s, key) == 0);
    *key.p = 1;
    assert(uset_box_bucket(&s, key) == 1);
    assert(uset_box_bucket_size(&s, 0) == 3);
    assert(uset_box_bucket_size(&s, 1) == 1);
    assert(uset_box_bucket_size(&s, 2) == 0);
    assert(uset_box_node_bucket_size(s.buckets[0]) == 3);
    assert(uset_box_node_bucket_size(s.buckets[1]) == 1);
    assert(uset_box_node_bucket_size(s.buckets[2]) == 0);
    assert(uset_box_max_bucket_count(&s) == 4);
    uset_box_max_load_factor(&s, 0.5f);
    assert(uset_box_max_bucket_count(&s) == 8);
    uset_box_max_load_factor(&s, 1.0f);

    // emplace_hint into the chain of bucket 0: new key
    uset_box_it pos = uset_box_begin(&s);
    box v = box_init(24);
    it = uset_box_emplace_hint(&pos, &v);
    assert(*it.ref->p == 24);
    assert(*pos.ref->p == 24);
    assert(s.size == 5);
    assert(uset_box_bucket_size(&s, 0) == 4);
    assert(has(&s, 24));
    // existing key: the value is freed, the stored one returned
    pos = uset_box_begin(&s);
    v = box_init(8);
    it = uset_box_emplace_hint(&pos, &v);
    assert(*it.ref->p == 8);
    assert(it.ref->p != v.p);
    assert(s.size == 5);
    // done hint: plain emplace
    pos = uset_box_end(&s);
    v = box_init(3);
    it = uset_box_emplace_hint(&pos, &v);
    assert(*it.ref->p == 3);
    assert(s.size == 6 && uset_box_bucket_size(&s, 3) == 1);

    // count consumes its key
    assert(uset_box_count(&s, box_init(16)) == 1);
    assert(uset_box_count(&s, box_init(17)) == 0);

    // extract the last node of the chain 24 -> 16 -> 8 -> 0
    assert(*s.buckets[0]->value.p == 24);
    *key.p = 0;
    d = uset_box_extract(&s, key, &found);
    assert(found && *d.p == 0);
    box_free(&d);
    assert(s.size == 5 && uset_box_bucket_size(&s, 0) == 3);
    assert(!has(&s, 0) && has(&s, 8) && has(&s, 16) && has(&s, 24));
    // and the first one, without the found flag
    *key.p = 24;
    d = uset_box_extract(&s, key, NULL);
    assert(*d.p == 24);
    box_free(&d);
    assert(s.size == 4 && *s.buckets[0]->value.p == 16);
    // missing in a non-empty set
    d = uset_box_extract(&s, key, &found);
    assert(!found && d.p == NULL);
    box_free(&key);

    // rehash to the same count changes nothing
    uset_box_node **buckets = s.buckets;
    uset_box__rehash(&s, uset_box_bucket_count(&s));
    assert(s.buckets == buckets && s.size == 4);
    uset_box_rehash(&s, uset_box_bucket_count(&s));
    assert(s.buckets == buckets && s.size == 4);

    uset_box_free(&s);
    assert(uset_box_bucket_count(&s) == 0);
    // no buckets
    it = uset_box_begin(&s);
    assert(uset_box_it_done(&it));
    assert(box_live == 0);
}

static void test_iterators(void)
{
    enum { N = 40 };
    uset_box s = make_set(1, N);
    int order[N];
    size_t n = 0;
    foreach (uset_box, &s, it)
        order[n++] = *it.ref->p;
    assert(n == N && s.size == N);

    // walk the nodes
    n = 0;
    uset_box_it first = uset_box_begin(&s);
    for (uset_box_node *node = first.node; node; node = uset_box_node_next(&s, node))
    {
        assert(n < N);
        assert(uset_box_node_ref(node) == &node->value);
        assert(*uset_box_node_ref(node)->p == order[n++]);
    }
    assert(n == N);

    // negative advance counts from the end, wherever the iterator is
    for (long i = 1; i <= N; i++)
    {
        uset_box_it it = uset_box_begin(&s);
        uset_box_it_advance(&it, 3);
        assert(*it.ref->p == order[3]);
        assert(uset_box_it_advance(&it, -i) == &it);
        assert(*it.ref->p == order[N - i]);
        assert(*uset_box_it_ref(&it)->p == order[N - i]);
    }

    uset_box_it it = uset_box_begin(&s);
    uset_box_it other = uset_box_begin(&s);
    uset_box_it_advance(&other, 7);
    // unordered: no ranges, no way back. These do nothing; call them via
    // volatile pointers, else the compiler drops the calls.
    void (*volatile advance_end)(uset_box_it *, long) = uset_box_it_advance_end;
    void (*volatile range)(uset_box_it *, uset_box_it *) = uset_box_it_range;
    void (*volatile set_end)(uset_box_it *, uset_box_it *) = uset_box_it_set_end;
    void (*volatile prev)(uset_box_it *) = uset_box_it_prev;
    advance_end(&it, 5);
    range(&it, &other);
    set_end(&it, &other);
    prev(&it);
    assert(it.node == first.node && it.buckets == first.buckets && it.ref == first.ref);
    assert(other.node != first.node);
    assert(*other.ref->p == order[7]);

    uset_box_it_set_pos(&it, &other);
    assert(it.node == other.node && it.buckets == other.buckets);
    uset_box_it_next(&it);
    assert(*it.ref->p == order[8]);
    assert(!uset_box_it_done(&it));
    uset_box_it_set_done(&it);
    assert(uset_box_it_done(&it));
    assert(uset_box_it_ref(&it) == NULL);

    box a = box_init(5), b = box_init(5);
    assert(uset_box__equal(&s, &a, &b));
    *b.p = 6;
    assert(!uset_box__equal(&s, &a, &b));
    box_free(&a);
    box_free(&b);

    uset_box_free(&s);
    assert(box_live == 0);
}

static void test_set_ops(void)
{
    uset_box a = make_set(1, 6);
    uset_box b = make_set(4, 9);

    uset_box c = uset_box_intersection(&a, &b);
    assert(c.size == 3);
    for (int i = 1; i <= 9; i++)
        assert(has(&c, i) == (i >= 4 && i <= 6));
    uset_box_free(&c);

    c = uset_box_symmetric_difference(&a, &b);
    assert(c.size == 6);
    for (int i = 1; i <= 9; i++)
        assert(has(&c, i) == (i < 4 || i > 6));
    uset_box_free(&c);

    // equal: same size, one different element
    c = make_set(1, 5);
    uset_box_insert(&c, box_init(7));
    assert(c.size == a.size);
    assert(!uset_box_equal(&a, &c));
    assert(!uset_box_equal(&c, &a));
    uset_box_free(&c);
    c = uset_box_copy(&a);
    assert(uset_box_equal(&a, &c));
    assert(!uset_box_equal(&a, &b));
    uset_box_free(&c);

    // inserting a set into itself is a no-op
    uset_box_it range = uset_box_begin(&a);
    uset_box_insert_range(&a, &range);
    assert(a.size == 6);
    for (int i = 1; i <= 6; i++)
        assert(has(&a, i));
    // from another set
    range = uset_box_begin(&b);
    uset_box_insert_range(&a, &range);
    assert(a.size == 9 && b.size == 6);
    for (int i = 1; i <= 9; i++)
        assert(has(&a, i));

    // erase all elements of b from a
    range = uset_box_begin(&b);
    uset_box_erase_generic(&a, &range);
    assert(uset_box_it_done(&range));
    assert(a.size == 3 && b.size == 6);
    for (int i = 1; i <= 9; i++)
        assert(has(&a, i) == (i <= 3));

    uset_box_free(&a);
    uset_box_free(&b);
    assert(box_live == 0);
}

static void test_map(void)
{
    umap_kv m = umap_kv_init(kv_hash, kv_equal);
    assert(umap_kv_bucket_count(&m) == 8);
    umap_kv_it it = umap_kv_insert_or_assign(&m, (kv){1, 10});
    assert(it.ref->key == 1 && it.ref->value == 10);
    assert(m.size == 1);
    it = umap_kv_insert_or_assign(&m, (kv){1, 11});
    assert(it.ref->key == 1 && it.ref->value == 11);
    assert(m.size == 1);
    assert(umap_kv_at(&m, (kv){1, 0})->value == 11);

    int found = -1;
    it = umap_kv_insert_or_assign_found(&m, (kv){2, 20}, &found);
    assert(found == 0 && it.ref->key == 2 && it.ref->value == 20);
    assert(m.size == 2);
    it = umap_kv_insert_or_assign_found(&m, (kv){2, 21}, &found);
    assert(found == 1 && it.ref->key == 2 && it.ref->value == 21);
    assert(m.size == 2);
    assert(umap_kv_at(&m, (kv){2, 0})->value == 21);
    assert(umap_kv_at(&m, (kv){1, 0})->value == 11);

    // without value_equal the pairs are compared bytewise
    umap_kv n = umap_kv_copy(&m);
    assert(m.value_equal == NULL && umap_kv_equal(&m, &n));
    umap_kv_insert_or_assign(&n, (kv){2, 22});
    assert(!umap_kv_equal(&m, &n));
    umap_kv_free(&n);

    // init_from takes over the methods, not the elements
    umap_kv_set_value_equal(&m, kv_value_equal);
    n = umap_kv_init_from(&m);
    assert(n.size == 0 && umap_kv_empty(&n));
    assert(n.hash == kv_hash && n.equal == kv_equal && n.value_equal == kv_value_equal);
    assert(!umap_kv_equal(&m, &n));
    umap_kv_insert(&n, (kv){1, 11});
    umap_kv_insert(&n, (kv){2, 22});
    assert(n.size == 2);
    // same keys, different mapped value
    assert(!umap_kv_equal(&m, &n));
    umap_kv_insert_or_assign(&n, (kv){2, 21});
    assert(umap_kv_equal(&m, &n));
    // same size, different keys
    umap_kv_erase(&n, (kv){2, 0});
    umap_kv_insert(&n, (kv){3, 21});
    assert(n.size == 2 && !umap_kv_equal(&m, &n));

    umap_kv_free(&n);
    umap_kv_free(&m);
}

int main(void)
{
    test_buckets();
    test_iterators();
    test_set_ops();
    test_map();
    return 0;
}
