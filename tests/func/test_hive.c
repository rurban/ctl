/* Functional tests for hive (C++26): unordered container with stable element
   addresses that reuses the memory of erased elements.  Pure C assertion tests.
   SPDX-License-Identifier: MIT */

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CTL_HIVE_BLOCK 8
#define POD
#define T int
#include <ctl/hive.h>

/* non-POD, heap-owning element */
typedef struct
{
    char *s;
} own;
static char *sdup(const char *x)
{
    size_t n = strlen(x) + 1;
    char *p = (char *)malloc(n);
    memcpy(p, x, n);
    return p;
}
static own own_make(const char *x)
{
    own o;
    o.s = sdup(x);
    return o;
}
static void own_free(own *o)
{
    free(o->s);
    o->s = NULL;
}
static own own_copy(own *o)
{
    return own_make(o->s);
}
static int own_eq(own *a, own *b)
{
    return strcmp(a->s, b->s) == 0;
}

#define T own
#include <ctl/hive.h>

static int is_odd(int *a)
{
    return (*a % 2) != 0;
}

static void test_pod(void)
{
    hive_int h = hive_int_init();
    assert(hive_int_empty(&h));
    /* insert past a single block (cap 8) to force multiple blocks */
    hive_int_it it[100];
    for (int i = 0; i < 100; i++)
        it[i] = hive_int_insert(&h, i);
    assert(hive_int_size(&h) == 100);
    assert(hive_int_capacity(&h) >= 100);
    /* stable addresses: recorded refs still point at the right values */
    for (int i = 0; i < 100; i++)
        assert(*it[i].ref == i);
    /* iteration visits every element exactly once */
    long sum = 0;
    size_t cnt = 0;
    foreach (hive_int, &h, i)
    {
        sum += *i.ref;
        cnt++;
    }
    assert(cnt == 100 && sum == (99 * 100 / 2));
    /* a live element's address is unaffected by erasing others */
    int *p50 = it[50].ref;
    hive_int_erase_it(&it[10]);
    hive_int_erase_it(&it[20]);
    hive_int_erase_it(&it[30]);
    assert(hive_int_size(&h) == 97 && *p50 == 50);
    /* memory reuse: the next insert refills the most-recently-erased slot */
    void *reused = &it[30].block->data[it[30].index];
    hive_int_it n1 = hive_int_insert(&h, 1000);
    assert((void *)n1.ref == reused && hive_int_size(&h) == 98);
    /* lookup */
    assert(hive_int_contains(&h, 50));
    assert(!hive_int_contains(&h, 10)); /* erased */
    assert(hive_int_count(&h, 1000) == 1);
    /* remove_if */
    size_t before = hive_int_size(&h);
    size_t removed = hive_int_remove_if(&h, is_odd);
    assert(hive_int_size(&h) == before - removed);
    foreach (hive_int, &h, i)
        assert((*i.ref % 2) == 0);
    /* copy preserves contents */
    hive_int c = hive_int_copy(&h);
    long s1 = 0, s2 = 0;
    foreach (hive_int, &h, i)
        s1 += *i.ref;
    foreach (hive_int, &c, i)
        s2 += *i.ref;
    assert(hive_int_size(&c) == hive_int_size(&h) && s1 == s2);
    /* clear + reuse the container */
    hive_int_clear(&h);
    assert(hive_int_empty(&h));
    hive_int_insert(&h, 7);
    assert(hive_int_size(&h) == 1);
    hive_int_free(&h);
    hive_int_free(&c);
}

static void hcheck(hive_int *h, const int *want, size_t n)
{
    size_t i = 0;
    assert(hive_int_size(h) == n);
    foreach (hive_int, h, it)
        assert(*it.ref == want[i++]);
    assert(i == n);
}

static void test_cxx26(void)
{
    hive_int h = hive_int_init();
    /* assign */
    hive_int_assign(&h, 3, 7);
    hcheck(&h, (int[]){7, 7, 7}, 3);
    /* assign_range */
    int src[] = {5, 3, 3, 1, 3, 3, 9, 1};
    hive_int_assign_range(&h, src, src + 8);
    hcheck(&h, src, 8);
    /* equal */
    hive_int c = hive_int_copy(&h);
    assert(hive_int_equal(&h, &c));
    *hive_int_begin(&c).ref = 6;
    assert(!hive_int_equal(&h, &c));
    hive_int_assign_range(&c, src, src + 7);
    assert(!hive_int_equal(&h, &c));
    /* unique: consecutive duplicates only */
    assert(hive_int_unique(&h) == 2);
    hcheck(&h, (int[]){5, 3, 1, 3, 9, 1}, 6);
    /* sort in iteration order, across erased slots */
    hive_int_sort(&h);
    hcheck(&h, (int[]){1, 1, 3, 3, 5, 9}, 6);
    /* emplace_hint: hint ignored, value inserted */
    hive_int_it hint = hive_int_begin(&h);
    int v = 4;
    hive_int_it e = hive_int_emplace_hint(&hint, &v);
    assert(*e.ref == 4 && hive_int_size(&h) == 7 && hive_int_count(&h, 4) == 1);
    /* insert_range from another hive and from self */
    hive_int_assign(&c, 2, 8);
    hive_int_it r = hive_int_begin(&c);
    hive_int_insert_range(&h, &r);
    assert(hive_int_size(&h) == 9 && hive_int_count(&h, 8) == 2);
    r = hive_int_begin(&h);
    hive_int_insert_range(&h, &r);
    assert(hive_int_size(&h) == 18 && hive_int_count(&h, 8) == 4 && hive_int_count(&h, 1) == 4);
    /* splice: other's elements keep their addresses and other is emptied */
    hive_int_clear(&c);
    for (int i = 0; i < 20; i++)
        hive_int_insert(&c, 100 + i);
    hive_int_it keep = hive_int_find(&c, 117);
    int *p = keep.ref;
    hive_int_it gone = hive_int_find(&c, 100);
    hive_int_erase_it(&gone);
    hive_int_splice(&h, &c);
    assert(hive_int_empty(&c) && hive_int_size(&h) == 18 + 19);
    assert(*p == 117 && hive_int_find(&h, 117).ref == p);
    hive_int_insert(&h, 200); /* reuses the spliced free slot */
    assert(hive_int_size(&h) == 38 && hive_int_contains(&h, 200));
    hive_int_insert(&c, 1); /* other stays usable */
    assert(hive_int_size(&c) == 1);
    /* shrink_to_fit drops empty blocks, keeps live addresses */
    hive_int_clear(&c);
    for (int i = 0; i < 40; i++) /* 5 blocks of 8 */
        hive_int_insert(&c, i);
    assert(hive_int_remove_if(&c, is_odd) == 20);
    for (int i = 0; i < 32; i += 2)
    {
        hive_int_it x = hive_int_find(&c, i);
        hive_int_erase_it(&x);
    }
    hive_int_it k38 = hive_int_find(&c, 38);
    int *p38 = k38.ref;
    size_t ccap = hive_int_capacity(&c);
    hive_int_shrink_to_fit(&c);
    assert(hive_int_capacity(&c) == ccap - 4 * 8);
    assert(hive_int_size(&c) == 4 && *p38 == 38);
    hive_int_insert(&c, 77);
    assert(hive_int_size(&c) == 5 && hive_int_capacity(&c) == ccap - 4 * 8);
    size_t cap = hive_int_capacity(&h);
    hive_int_shrink_to_fit(&h);
    assert(hive_int_capacity(&h) <= cap && hive_int_size(&h) == 38);
    hive_int_free(&h);
    hive_int_free(&c);
}

static void test_own(void)
{
    hive_own h = hive_own_init();
    h.equal = own_eq;
    const char *w[] = {"pear", "apple", "pear", "fig", "apple", "kiwi"};
    hive_own_it it[6];
    for (int i = 0; i < 6; i++)
        it[i] = hive_own_insert(&h, own_make(w[i]));
    assert(hive_own_size(&h) == 6);
    hive_own_erase_it(&it[2]);
    assert(hive_own_size(&h) == 5);
    /* reuse the freed slot with a new owning element */
    hive_own_insert(&h, own_make("date"));
    assert(hive_own_size(&h) == 6);
    hive_own c = hive_own_copy(&h);
    assert(hive_own_size(&c) == hive_own_size(&h));
    assert(hive_own_equal(&h, &c));
    /* owning assign/assign_range/insert_range/splice/unique: no leaks */
    hive_own_assign(&c, 2, own_make("dup"));
    assert(hive_own_size(&c) == 2);
    assert(hive_own_unique(&c) == 1 && hive_own_size(&c) == 1);
    own src[2] = {own_make("a"), own_make("b")};
    hive_own_assign_range(&c, src, src + 2);
    hive_own_it r = hive_own_begin(&c);
    hive_own_insert_range(&h, &r);
    assert(hive_own_size(&h) == 8);
    hive_own_splice(&h, &c);
    assert(hive_own_size(&h) == 10 && hive_own_empty(&c));
    own_free(&src[0]);
    own_free(&src[1]);
    hive_own_free(&h);
    hive_own_free(&c);
}

static int own_is_pear(own *o)
{
    return strcmp(o->s, "pear") == 0;
}

static void test_more(void)
{
    hive_int h = hive_int_init();
    assert(hive_int_max_size() == 4294967296 / sizeof(int));
    /* reserve: the reserved slots are all used before a new block is added */
    hive_int_reserve(&h, 20);
    assert(hive_int_capacity(&h) == 24 && hive_int_empty(&h));
    assert(hive_int_it_done(&(hive_int_it){0}) && hive_int_begin(&h).ref == NULL);
    hive_int_reserve(&h, 24); /* enough already */
    assert(hive_int_capacity(&h) == 24);
    long sum = 0;
    for (int i = 0; i < 24; i++)
    {
        hive_int_it it = hive_int_insert(&h, i);
        assert(*hive_int_it_ref(&it) == i && hive_int_it_ref(&it) == it.ref);
        sum += i;
    }
    assert(hive_int_size(&h) == 24 && hive_int_capacity(&h) == 24);
    long s = 0;
    size_t cnt = 0;
    foreach (hive_int, &h, i)
    {
        s += *i.ref;
        cnt++;
    }
    assert(cnt == 24 && s == sum);
    /* reserve on a partly filled tail keeps the rest of that block usable */
    hive_int_insert(&h, 24);
    assert(hive_int_capacity(&h) == 32);
    hive_int_reserve(&h, 40);
    assert(hive_int_capacity(&h) == 40);
    for (int i = 25; i < 40; i++)
        hive_int_insert(&h, i);
    assert(hive_int_size(&h) == 40 && hive_int_capacity(&h) == 40);
    for (int i = 0; i < 40; i++)
        assert(hive_int_count(&h, i) == 1);
    /* the end iterator: next and erase_it are no-ops */
    hive_int_it e = hive_int_end(&h);
    hive_int_it_next(&e);
    assert(hive_int_it_done(&e));
    hive_int_it e2 = hive_int_erase_it(&e);
    assert(hive_int_it_done(&e2) && hive_int_size(&h) == 40);
    /* erase_it returns the next active element */
    hive_int_it f = hive_int_find(&h, 39);
    e2 = hive_int_erase_it(&f);
    assert(hive_int_size(&h) == 39 && !hive_int_contains(&h, 39));
    hive_int_it b = hive_int_begin(&h);
    hive_int_it nx = b;
    hive_int_it_next(&nx);
    e2 = hive_int_erase_it(&b);
    assert(e2.ref == nx.ref && hive_int_begin(&h).ref == nx.ref);
    /* erase_if */
    hive_int_clear(&h);
    for (int i = 0; i < 10; i++)
        hive_int_insert(&h, i);
    assert(hive_int_erase_if(&h, is_odd) == 5);
    hcheck(&h, (int[]){0, 2, 4, 6, 8}, 5);
    /* lookup by compare only */
    h.equal = NULL;
    assert(hive_int_contains(&h, 6) && !hive_int_contains(&h, 5));
    assert(hive_int_count(&h, 8) == 1);
    /* unique skips erased slots: {4,_,4,4} */
    hive_int_clear(&h);
    hive_int_insert(&h, 4);
    f = hive_int_insert(&h, 9);
    hive_int_insert(&h, 4);
    hive_int_insert(&h, 4);
    hive_int_erase_it(&f);
    assert(hive_int_unique(&h) == 2);
    hcheck(&h, (int[]){4}, 1);
    /* shrink_to_fit drops empty middle and tail blocks */
    hive_int_clear(&h);
    for (int i = 0; i < 32; i++) /* 4 blocks of 8 */
        hive_int_insert(&h, i);
    for (int i = 8; i < 16; i++)
    {
        f = hive_int_find(&h, i);
        hive_int_erase_it(&f);
    }
    for (int i = 24; i < 32; i++)
    {
        f = hive_int_find(&h, i);
        hive_int_erase_it(&f);
    }
    int *p16 = hive_int_find(&h, 16).ref;
    hive_int_shrink_to_fit(&h);
    assert(hive_int_capacity(&h) == 16 && hive_int_size(&h) == 16 && *p16 == 16);
    s = 0;
    foreach (hive_int, &h, i)
        s += *i.ref;
    assert(s == (0 + 7) * 8 / 2 + (16 + 23) * 8 / 2);
    hive_int_insert(&h, 99); /* no free slots left: appends a block */
    assert(hive_int_capacity(&h) == 24 && hive_int_size(&h) == 17 && hive_int_contains(&h, 99));
    /* splice into an empty hive */
    hive_int c = hive_int_init();
    hive_int_splice(&c, &h);
    assert(hive_int_empty(&h) && hive_int_size(&c) == 17 && *p16 == 16);
    assert(hive_int_find(&c, 16).ref == p16);
    /* splice keeps the unused slots of both tail blocks usable */
    hive_int s1 = hive_int_init();
    hive_int s2 = hive_int_init();
    for (int i = 0; i < 3; i++)
        hive_int_insert(&s1, i);
    for (int i = 3; i < 5; i++)
        hive_int_insert(&s2, i);
    int *p0 = hive_int_find(&s1, 0).ref;
    int *p4 = hive_int_find(&s2, 4).ref;
    hive_int_splice(&s1, &s2);
    assert(hive_int_size(&s1) == 5 && hive_int_capacity(&s1) == 16 && hive_int_empty(&s2));
    for (int i = 5; i < 16; i++)
    {
        hive_int_insert(&s1, i);
        assert(hive_int_capacity(&s1) == 16);
    }
    assert(hive_int_size(&s1) == 16 && *p0 == 0 && *p4 == 4);
    cnt = 0;
    foreach (hive_int, &s1, i)
        cnt++;
    assert(cnt == 16);
    for (int i = 0; i < 16; i++)
        assert(hive_int_count(&s1, i) == 1);
    hive_int_insert(&s1, 16); /* full: now a block is added */
    assert(hive_int_capacity(&s1) == 24);
    hive_int_free(&s1);
    hive_int_free(&s2);
    hive_int_splice(&c, &h); /* empty other: no-op */
    hive_int_splice(&c, &c); /* self: no-op */
    assert(hive_int_size(&c) == 17);
    hive_int_free(&h);
    hive_int_free(&c);
}

static void test_own_more(void)
{
    hive_own h = hive_own_init();
    h.equal = own_eq;
    const char *w[] = {"pear", "apple", "pear", "fig"};
    for (int i = 0; i < 4; i++)
        hive_own_insert(&h, own_make(w[i]));
    /* emplace takes over the value */
    own e = own_make("kiwi");
    hive_own_it it = hive_own_emplace(&h, &e);
    assert(it.ref->s == e.s && hive_own_size(&h) == 5);
    assert(strcmp(hive_own_it_ref(&it)->s, "kiwi") == 0);
    /* swap */
    hive_own c = hive_own_init();
    c.equal = own_eq;
    hive_own_insert(&c, own_make("date"));
    hive_own_swap(&h, &c);
    assert(hive_own_size(&h) == 1 && hive_own_size(&c) == 5);
    assert(strcmp(hive_own_begin(&h).ref->s, "date") == 0);
    assert(it.ref->s == e.s); /* addresses survive the swap */
    /* owning remove_if / erase_if free the erased elements */
    assert(hive_own_remove_if(&c, own_is_pear) == 2);
    assert(hive_own_size(&c) == 3);
    assert(hive_own_erase_if(&c, own_is_pear) == 0);
    const char *want[] = {"apple", "fig", "kiwi"};
    size_t n = 0;
    foreach (hive_own, &c, i)
        assert(strcmp(i.ref->s, want[n++]) == 0);
    assert(n == 3);
    hive_own_free(&h);
    hive_own_free(&c);
}

int main(void)
{
    test_pod();
    test_cxx26();
    test_own();
    test_more();
    test_own_more();
    printf("%s: PASS\n", __FILE__);
    return 0;
}
