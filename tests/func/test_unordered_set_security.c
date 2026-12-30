// All CTL_USET_SECURITY_COLLCOUNTING policies of unordered_set and
// unordered_map against chains of colliding keys (a constant hash).
// Built once per policy (and with CTL_USET_CACHED_HASH) by passing
// -DCTL_USET_SECURITY_COLLCOUNTING=0..5. The security action only counts here,
// see test_unordered_set_sleep.c for the default sleep.
#include "../test.h"

#ifndef CTL_USET_SECURITY_COLLCOUNTING
#define CTL_USET_SECURITY_COLLCOUNTING 2
#endif
#define MODE CTL_USET_SECURITY_COLLCOUNTING
#if MODE == 1 || MODE == 4 || MODE == 5
#define INDEXED
#endif

static int actions = 0;
#define CTL_USET_SECURITY_ACTION (actions++)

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

static size_t box_hash(box *b)
{
    (void)b;
    return 7;
}

static int box_equal(box *a, box *b)
{
    return *a->p == *b->p;
}

#ifdef INDEXED
static int box_less(box *a, box *b)
{
    return *a->p < *b->p;
}
#endif

typedef struct
{
    int key;
    int value;
} kv;

static size_t kv_hash(kv *a)
{
    (void)a;
    return 3;
}

static int kv_equal(kv *a, kv *b)
{
    return a->key == b->key;
}

#ifdef INDEXED
static int kv_less(kv *a, kv *b)
{
    return a->key < b->key;
}
#endif

#define POD
#define T int
#include <ctl/unordered_set.h>

#define T box
#include <ctl/unordered_set.h>

#define POD
#define NOT_INTEGRAL
#define T kv
#include <ctl/unordered_map.h>

static size_t zero_hash(int *a)
{
    (void)a;
    return 0;
}

static int is_mul3(int *a)
{
    return *a % 3 == 0;
}

static int box_is_even(box *b)
{
    return *b->p % 2 == 0;
}

// a full chain walk reaches the threshold
#define N 601 // keys 0..N-1, all in one chain
#define STEP 37

#ifdef INDEXED
#define CHECK_IDX(s) assert(!(s)->idx || (s)->idx->index.size == (s)->size)
#else
#define CHECK_IDX(s) ((void)(s))
#endif

// the expected state of the policy after a long chain
static void check_policy(void *idx, int acts)
{
#if MODE == 0
    (void)idx;
    assert(acts == 0);
#elif MODE == 2 || MODE == 3
    (void)idx;
    assert(acts > 0);
#else
    assert(idx != NULL);
    assert(acts == 0);
#endif
}

static void check_int(uset_int *a, const bool *ref, int max)
{
    size_t n = 0;
    for (int i = 0; i < max; i++)
    {
        assert(uset_int_contains(a, i) == ref[i]);
        assert(uset_int_count(a, i) == (size_t)ref[i]);
        uset_int_it it = uset_int_find(a, i);
        assert(uset_int_it_done(&it) == !ref[i]);
        if (ref[i])
        {
            assert(*it.ref == i);
            n++;
        }
    }
    assert(a->size == n);
    size_t iter = 0;
    foreach (uset_int, a, it)
    {
        assert(*it.ref >= 0 && *it.ref < max && ref[*it.ref]);
        iter++;
    }
    assert(iter == n);
    CHECK_IDX(a);
}

static void test_int(void)
{
    static bool ref[N + 64];
    memset(ref, 0, sizeof(ref));
    actions = 0;
    uset_int a = uset_int_init(zero_hash, NULL);
#ifdef INDEXED
    assert(a.compare != NULL); // the integral default
    assert(a.idx == NULL);
#endif
    for (int i = 0; i < N; i++)
    {
        int k = (i * STEP) % N;
        uset_int_insert(&a, k);
        ref[k] = true;
#if MODE == 1
        assert(a.idx != NULL); // from the start
#elif MODE == 4 || MODE == 5
        if (i < CTL_USET_SECURITY_COLLISIONS)
            assert(a.idx == NULL);
#endif
        CHECK_IDX(&a);
    }
    assert(a.size == N);
#ifdef INDEXED
    check_policy(a.idx, actions);
#else
    check_policy(NULL, actions);
#endif
    check_int(&a, ref, N + 64);

    // duplicates
    uset_int_insert(&a, 5);
    assert(a.size == N);
    int found = -1;
    uset_int_it it = uset_int_insert_found(&a, 6, &found);
    assert(found == 1 && *it.ref == 6);
    it = uset_int_insert_found(&a, N, &found);
    assert(found == 0 && *it.ref == N);
    ref[N] = true;
    int v = N + 1;
    it = uset_int_emplace(&a, &v);
    assert(*it.ref == N + 1);
    ref[N + 1] = true;
    v = 7;
    it = uset_int_emplace_found(&a, &v, &found);
    assert(found == 1 && *it.ref == 7);
    v = N + 2;
    it = uset_int_emplace_found(&a, &v, &found);
    assert(found == 0 && *it.ref == N + 2);
    ref[N + 2] = true;
    // emplace_hint: existing and new
    uset_int_it pos = uset_int_begin(&a);
    v = 9;
    it = uset_int_emplace_hint(&pos, &v);
    assert(*it.ref == 9);
    pos = uset_int_begin(&a);
    v = N + 3;
    it = uset_int_emplace_hint(&pos, &v);
    assert(*it.ref == N + 3);
    ref[N + 3] = true;
    // emplace_hint at end inserts too
    pos = uset_int_end(&a);
    v = N + 4;
    it = uset_int_emplace_hint(&pos, &v);
    assert(*it.ref == N + 4);
    ref[N + 4] = true;
    check_int(&a, ref, N + 64);

    // erase the odd keys, also missing ones
    for (int i = 1; i < N + 64; i += 2)
    {
        uset_int_erase(&a, i);
        ref[i] = false;
    }
    check_int(&a, ref, N + 64);
    // extract
    bool ex = false;
    int e = uset_int_extract(&a, 10, &ex);
    assert(ex && e == 10);
    ref[10] = false;
    e = uset_int_extract(&a, 11, &ex);
    assert(!ex);
    e = uset_int_extract(&a, 12, NULL);
    assert(e == 12);
    ref[12] = false;
    check_int(&a, ref, N + 64);
    // erase_if
    size_t n3 = 0;
    for (int i = 0; i < N + 64; i++)
        if (ref[i] && i % 3 == 0)
        {
            ref[i] = false;
            n3++;
        }
    assert(uset_int_erase_if(&a, is_mul3) == n3);
    check_int(&a, ref, N + 64);

    // rehash and reserve keep the nodes and the index
    uset_int_rehash(&a, 2000);
    check_int(&a, ref, N + 64);
    uset_int_reserve(&a, 5000);
    check_int(&a, ref, N + 64);
    uset_int_rehash(&a, 3);
    check_int(&a, ref, N + 64);

    // copy and the set operations
    uset_int c = uset_int_copy(&a);
    assert(uset_int_equal(&a, &c));
    check_int(&c, ref, N + 64);
    uset_int b = uset_int_init(zero_hash, NULL);
    for (int i = 0; i < 300; i++)
        uset_int_insert(&b, i);
    uset_int u = uset_int_union(&a, &b);
    uset_int in = uset_int_intersection(&a, &b);
    uset_int d = uset_int_difference(&a, &b);
    uset_int sd = uset_int_symmetric_difference(&a, &b);
    size_t nu = 0, nin = 0, nd = 0;
    for (int i = 0; i < N + 64; i++)
    {
        bool inb = i < 300;
        nu += ref[i] || inb;
        nin += ref[i] && inb;
        nd += ref[i] && !inb;
        assert(uset_int_contains(&u, i) == (ref[i] || inb));
        assert(uset_int_contains(&in, i) == (ref[i] && inb));
        assert(uset_int_contains(&d, i) == (ref[i] && !inb));
        assert(uset_int_contains(&sd, i) == (ref[i] != inb));
    }
    assert(u.size == nu && in.size == nin && d.size == nd && sd.size == nu - nin);
    CHECK_IDX(&u);
    CHECK_IDX(&sd);
    uset_int_free(&u);
    uset_int_free(&in);
    uset_int_free(&d);
    uset_int_free(&sd);

    // swap keeps each index with its nodes
    uset_int_swap(&a, &b);
    assert(b.size == c.size && a.size == 300);
    check_int(&b, ref, N + 64);
    uset_int_swap(&a, &b);
    check_int(&a, ref, N + 64);
    uset_int_free(&b);
    uset_int_free(&c);

    // init_from shares hash/equal/compare, but no index
    uset_int f = uset_int_init_from(&a);
#ifdef INDEXED
    assert(f.compare == a.compare && f.idx == NULL);
#endif
    uset_int_free(&f);

    // clear drops the index, inserting again rebuilds it
    uset_int_clear(&a);
    assert(a.size == 0);
#ifdef INDEXED
    assert(a.idx == NULL);
#endif
    memset(ref, 0, sizeof(ref));
    actions = 0;
    for (int i = 0; i < N; i++)
    {
        uset_int_insert(&a, i);
        ref[i] = true;
    }
#ifdef INDEXED
    check_policy(a.idx, actions);
#else
    check_policy(NULL, actions);
#endif
    check_int(&a, ref, N + 64);
    uset_int_free(&a);
}

// the indexed policies without a compare fall back to the action
static void test_no_compare(void)
{
#ifdef INDEXED
    actions = 0;
    uset_int a = uset_int_init(zero_hash, NULL);
    a.compare = NULL;
    for (int i = 0; i < 300; i++)
        uset_int_insert(&a, i);
    assert(a.idx == NULL);
    assert(actions > 0);
    assert(a.size == 300);
    for (int i = 0; i < 310; i++)
        assert(uset_int_contains(&a, i) == (i < 300));
    actions = 0;
    uset_int_it pos = uset_int_begin(&a);
    int v = 400;
    uset_int_emplace_hint(&pos, &v);
    assert(actions > 0 && a.idx == NULL);
    uset_int_free(&a);
#endif
}

// a chain grown by emplace_hint alone: its own walk detects the attack
static void test_emplace_hint_chain(void)
{
    actions = 0;
    uset_int a = uset_int_init(zero_hash, NULL);
    uset_int_insert(&a, 0);
    for (int i = 1; i < 300; i++)
    {
        uset_int_it pos = uset_int_begin(&a);
        int v = i;
        uset_int_it it = uset_int_emplace_hint(&pos, &v);
        assert(*it.ref == i);
        CHECK_IDX(&a);
    }
    // and finds existing keys through the index
    uset_int_it pos = uset_int_begin(&a);
    int v = 150;
    uset_int_it it = uset_int_emplace_hint(&pos, &v);
    assert(*it.ref == 150 && a.size == 300);
#ifdef INDEXED
    check_policy(a.idx, actions);
#else
    check_policy(NULL, actions);
#endif
    for (int i = 0; i < 310; i++)
        assert(uset_int_contains(&a, i) == (i < 300));
    uset_int_free(&a);
}

static bool box_has(uset_box *s, int v)
{
    box key = box_init(v);
    bool found = uset_box_contains(s, key); // consumes the key
    return found;
}

// a heap-owning type: the index paths must free the consumed keys
static void test_box(void)
{
    actions = 0;
    uset_box s = uset_box_init(box_hash, box_equal);
#ifdef INDEXED
    s.compare = box_less;
#endif
    for (int i = 0; i < 300; i++)
        uset_box_insert(&s, box_init(i));
    for (int i = 0; i < 300; i += 5) // duplicates are freed
        uset_box_insert(&s, box_init(i));
    assert(s.size == 300);
#ifdef INDEXED
    check_policy(s.idx, actions);
#else
    check_policy(NULL, actions);
#endif
    CHECK_IDX(&s);
    for (int i = 0; i < 310; i++)
        assert(box_has(&s, i) == (i < 300));
    // emplace_hint of an existing key frees it
    uset_box_it pos = uset_box_begin(&s);
    box v = box_init(17);
    uset_box_it it = uset_box_emplace_hint(&pos, &v);
    assert(*it.ref->p == 17 && s.size == 300);
    pos = uset_box_begin(&s);
    v = box_init(1000);
    it = uset_box_emplace_hint(&pos, &v);
    assert(*it.ref->p == 1000 && s.size == 301);
    // erase borrows the key, extract hands over the value
    box key = box_init(1000);
    uset_box_erase(&s, key);
    box_free(&key);
    key = box_init(20);
    bool found = false;
    box e = uset_box_extract(&s, key, &found);
    assert(found && *e.p == 20);
    box_free(&e);
    box_free(&key);
    assert(s.size == 299);
    assert(uset_box_erase_if(&s, box_is_even) == 149);
    assert(s.size == 150);
    CHECK_IDX(&s);
    for (int i = 0; i < 300; i++)
        assert(box_has(&s, i) == (i % 2 == 1));
    uset_box c = uset_box_copy(&s);
    assert(uset_box_equal(&s, &c));
    uset_box_free(&c);
    uset_box_free(&s);
    assert(box_live == 0);
}

static void test_umap(void)
{
    actions = 0;
    umap_kv m = umap_kv_init(kv_hash, kv_equal);
#ifdef INDEXED
    m.compare = kv_less;
#endif
    for (int i = 0; i < 300; i++)
        umap_kv_insert(&m, (kv){i, i});
    for (int i = 0; i < 300; i += 2) // update every second value
        umap_kv_insert_or_assign(&m, (kv){i, -i});
    int found = -1;
    umap_kv_insert_or_assign_found(&m, (kv){301, 1}, &found);
    assert(found == 0);
    umap_kv_insert_or_assign_found(&m, (kv){301, 2}, &found);
    assert(found == 1);
    assert(m.size == 301);
#ifdef INDEXED
    check_policy(m.idx, actions);
#else
    check_policy(NULL, actions);
#endif
    CHECK_IDX(&m);
    for (int i = 0; i < 300; i++)
        assert(umap_kv_at(&m, (kv){i, 0})->value == (i % 2 ? i : -i));
    assert(umap_kv_at(&m, (kv){301, 0})->value == 2);
    for (int i = 0; i < 300; i += 3)
        umap_kv_erase(&m, (kv){i, 0});
    assert(m.size == 201);
    for (int i = 0; i < 300; i++)
        assert(umap_kv_contains(&m, (kv){i, 0}) == (i % 3 != 0));
    CHECK_IDX(&m);
    umap_kv_free(&m);
}

int main(void)
{
    test_int();
    test_emplace_hint_chain();
    test_no_compare();
    test_box();
    test_umap();
    TEST_PASS(__FILE__);
    return 0;
}
