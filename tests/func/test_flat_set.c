/* Functional tests for flat_set (C++23) and flat_multiset (C++23).
   Pure C assertion tests: the C++23 <flat_set> is not universally available,
   so we verify the documented CTL contract directly.
   SPDX-License-Identifier: MIT */

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* POD int instantiations */
#define POD
#define T int
#include <ctl/flat_set.h>

#define POD
#define T int
#include <ctl/flat_multiset.h>

/* non-POD, heap-owning key to exercise free/copy ownership */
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
static int own_cmp(own *a, own *b)
{
    return strcmp(a->s, b->s) < 0;
}
static int own_eq(own *a, own *b)
{
    return strcmp(a->s, b->s) == 0;
}
static own key(const char *s)
{
    own o;
    o.s = (char *)s; /* borrowed literal, never freed by lookups */
    return o;
}

#define T own
#include <ctl/flat_set.h>

#define T own
#include <ctl/flat_multiset.h>

static void test_flat_set_int(void)
{
    fset_int a = fset_int_init(NULL); /* default integral compare */
    int v[] = {5, 3, 8, 3, 1, 9, 5, 2};
    for (size_t i = 0; i < sizeof(v) / sizeof(*v); i++)
        fset_int_insert(&a, v[i]);
    /* unique + sorted: 1 2 3 5 8 9 */
    assert(fset_int_size(&a) == 6);
    int prev = -1;
    size_t n = 0;
    foreach (fset_int, &a, it)
    {
        assert(*it.ref > prev);
        prev = *it.ref;
        n++;
    }
    assert(n == 6);
    /* random access via inherited at() */
    assert(*fset_int_at(&a, 0) == 1 && *fset_int_at(&a, 5) == 9);
    /* lookup */
    assert(fset_int_contains(&a, 8));
    assert(!fset_int_contains(&a, 7));
    assert(fset_int_count(&a, 3) == 1);
    fset_int_it lb = fset_int_lower_bound(&a, 3);
    assert(*lb.ref == 3);
    fset_int_it ub = fset_int_upper_bound(&a, 3);
    assert(*ub.ref == 5);
    fset_int_it f = fset_int_find(&a, 8);
    assert(!fset_int_it_done(&f) && *f.ref == 8);
    f = fset_int_find(&a, 100);
    assert(fset_int_it_done(&f));
    /* insert_found reports duplicate */
    int found = -1;
    fset_int_insert_found(&a, 3, &found);
    assert(found == 1 && fset_int_size(&a) == 6);
    fset_int_insert_found(&a, 4, &found);
    assert(found == 0 && fset_int_size(&a) == 7);
    /* erase by key and by iterator */
    assert(fset_int_erase(&a, 3) == 1);
    assert(!fset_int_contains(&a, 3));
    fset_int_it f9 = fset_int_find(&a, 9);
    fset_int_erase_it(&f9);
    assert(!fset_int_contains(&a, 9));
    /* copy + equal */
    fset_int b = fset_int_copy(&a);
    assert(fset_int_equal(&a, &b));
    fset_int_free(&a);
    fset_int_free(&b);
}

static void test_flat_multiset_int(void)
{
    fmset_int m = fmset_int_init(NULL);
    int v[] = {5, 3, 8, 3, 1, 3, 5};
    for (size_t i = 0; i < sizeof(v) / sizeof(*v); i++)
        fmset_int_insert(&m, v[i]);
    assert(fmset_int_size(&m) == 7);
    assert(fmset_int_count(&m, 3) == 3);
    assert(fmset_int_count(&m, 5) == 2);
    assert(fmset_int_count(&m, 42) == 0);
    /* nondecreasing order */
    int prev = -1;
    foreach (fmset_int, &m, it)
    {
        assert(*it.ref >= prev);
        prev = *it.ref;
    }
    /* equal_range spans exactly the equal run */
    fmset_int_it lo, hi;
    fmset_int_equal_range(&m, 3, &lo, &hi);
    size_t c = 0;
    for (fmset_int_it it = lo; it.ref != hi.ref; fmset_int_it_next(&it))
    {
        assert(*it.ref == 3);
        c++;
    }
    assert(c == 3);
    /* erase removes every equal element */
    assert(fmset_int_erase(&m, 3) == 3);
    assert(fmset_int_count(&m, 3) == 0 && fmset_int_size(&m) == 4);
    fmset_int_free(&m);
}

static void test_flat_set_own(void)
{
    fset_own a = fset_own_init(own_cmp);
    a.equal = own_eq;
    const char *w[] = {"pear", "apple", "pear", "fig", "apple", "kiwi"};
    for (int i = 0; i < 6; i++)
        fset_own_insert(&a, own_make(w[i]));
    /* unique: apple fig kiwi pear */
    assert(fset_own_size(&a) == 4);
    assert(fset_own_contains(&a, key("fig")));
    assert(!fset_own_contains(&a, key("plum")));
    /* sorted */
    const char *prev = "";
    foreach (fset_own, &a, it)
    {
        assert(strcmp(it.ref->s, prev) > 0);
        prev = it.ref->s;
    }
    assert(fset_own_erase(&a, key("apple")) == 1);
    assert(fset_own_size(&a) == 3);
    fset_own b = fset_own_copy(&a);
    assert(fset_own_size(&b) == 3 && fset_own_equal(&a, &b));
    fset_own_free(&a);
    fset_own_free(&b);
}

static void test_flat_multiset_own(void)
{
    fmset_own m = fmset_own_init(own_cmp);
    m.equal = own_eq;
    const char *w[] = {"pear", "apple", "pear", "fig", "apple", "kiwi"};
    for (int i = 0; i < 6; i++)
        fmset_own_insert(&m, own_make(w[i]));
    assert(fmset_own_size(&m) == 6);
    assert(fmset_own_count(&m, key("pear")) == 2);
    assert(fmset_own_erase(&m, key("pear")) == 2);
    assert(fmset_own_size(&m) == 4);
    fmset_own_free(&m);
}

static void test_flat_set_methods(void)
{
    fset_int a = fset_int_init(NULL);
    for (int i = 0; i < 10; i += 2)
        fset_int_insert(&a, i); /* 0 2 4 6 8 */
    /* emplace_hint: right hint, wrong hint, duplicate, end hint */
    int v = 5;
    fset_int_it pos = fset_int_lower_bound(&a, 5);
    fset_int_it it = fset_int_emplace_hint(&pos, &v);
    assert(*it.ref == 5 && fset_int_size(&a) == 6);
    v = 1;
    pos = fset_int_end(&a);
    it = fset_int_emplace_hint(&pos, &v); /* bad hint, falls back */
    assert(*it.ref == 1 && fset_int_it_index(&it) == 1);
    v = 4;
    pos = fset_int_begin(&a);
    it = fset_int_emplace_hint(&pos, &v); /* duplicate */
    assert(*it.ref == 4 && fset_int_size(&a) == 7);
    v = 9;
    pos = fset_int_end(&a);
    it = fset_int_emplace_hint(&pos, &v);
    assert(*it.ref == 9 && fset_int_it_index(&it) == 7);
    /* 0 1 2 4 5 6 8 9 */
    int prev = -1;
    foreach (fset_int, &a, it2)
    {
        assert(*it2.ref > prev);
        prev = *it2.ref;
    }
    /* insert_range */
    fset_int b = fset_int_init(NULL);
    for (int i = 0; i < 12; i += 3)
        fset_int_insert(&b, i); /* 0 3 6 9 */
    fset_int_it r = fset_int_begin(&b);
    fset_int_insert_range(&a, &r);
    assert(fset_int_size(&a) == 9 && fset_int_contains(&a, 3));
    /* extract */
    bool found;
    assert(fset_int_extract(&a, 6, &found) == 6 && found);
    assert(!fset_int_contains(&a, 6) && fset_int_size(&a) == 8);
    fset_int_extract(&a, 6, &found);
    assert(!found);
    /* replace: takes over b's sorted storage, b is left empty */
    fset_int_replace(&a, &b);
    assert(fset_int_size(&a) == 4 && fset_int_size(&b) == 0);
    assert(*fset_int_at(&a, 0) == 0 && *fset_int_at(&a, 3) == 9);
    fset_int_insert(&a, 1);
    assert(fset_int_size(&a) == 5);
    fset_int_free(&a);
    fset_int_free(&b);

    /* multiset: insert_range from itself, emplace_hint of a duplicate */
    fmset_int m = fmset_int_init(NULL);
    for (int i = 0; i < 4; i++)
        fmset_int_insert(&m, i); /* 0 1 2 3 */
    fmset_int_it mr = fmset_int_begin(&m);
    fmset_int_insert_range(&m, &mr);
    assert(fmset_int_size(&m) == 8 && fmset_int_count(&m, 2) == 2);
    v = 2;
    fmset_int_it mpos = fmset_int_upper_bound(&m, 2);
    fmset_int_it mit = fmset_int_emplace_hint(&mpos, &v);
    assert(*mit.ref == 2 && fmset_int_count(&m, 2) == 3);
    assert(fmset_int_extract(&m, 2, NULL) == 2 && fmset_int_count(&m, 2) == 2);
    fmset_int_free(&m);

    /* non-POD ownership */
    fset_own o = fset_own_init(own_cmp);
    o.equal = own_eq;
    own ov = own_make("kiwi");
    fset_own_it opos = fset_own_end(&o);
    fset_own_emplace_hint(&opos, &ov);
    ov = own_make("kiwi"); /* duplicate is freed */
    opos = fset_own_begin(&o);
    fset_own_emplace_hint(&opos, &ov);
    fset_own_insert(&o, own_make("fig"));
    fset_own p = fset_own_init(own_cmp);
    p.equal = own_eq;
    fset_own_insert(&p, own_make("apple"));
    fset_own_insert(&p, own_make("fig"));
    fset_own_it pr = fset_own_begin(&p);
    fset_own_insert_range(&o, &pr); /* copies */
    assert(fset_own_size(&o) == 3 && fset_own_size(&p) == 2);
    own e = fset_own_extract(&o, key("fig"), &found);
    assert(found && !strcmp(e.s, "fig") && fset_own_size(&o) == 2);
    own_free(&e);
    fset_own_replace(&o, &p);
    assert(fset_own_size(&o) == 2 && fset_own_contains(&o, key("fig")));
    fset_own_free(&o);
    fset_own_free(&p);
}

static int is_odd(int *v)
{
    return *v & 1;
}

static void test_flat_set_more(void)
{
    fset_int a = fset_int_init(NULL);
    int vals[] = {5, 1, 4, 2, 3, 1};
    for (int i = 0; i < 6; i++)
    {
        int v = vals[i];
        fset_int_it it = fset_int_emplace(&a, &v);
        assert(*it.ref == vals[i]);
    }
    assert(fset_int_size(&a) == 5);
    /* erase_if keeps sorted order */
    assert(fset_int_erase_if(&a, is_odd) == 3);
    assert(fset_int_size(&a) == 2 && a.vector[0] == 2 && a.vector[1] == 4);
    fset_int b = fset_int_init(NULL);
    fset_int_insert(&b, 9);
    fset_int_swap(&a, &b);
    assert(fset_int_size(&a) == 1 && a.vector[0] == 9);
    assert(fset_int_size(&b) == 2 && fset_int_contains(&b, 4));
    fset_int_clear(&b);
    assert(fset_int_empty(&b) && fset_int_size(&b) == 0);
    fset_int_insert(&b, 7);
    assert(fset_int_size(&b) == 1 && fset_int_contains(&b, 7));
    fset_int_free(&a);
    fset_int_free(&b);
}

static void test_flat_set_ranges(void)
{
    /* set: equal_range of a present and of a missing key */
    fset_int a = fset_int_init(NULL);
    for (int i = 0; i < 10; i += 2)
        fset_int_insert(&a, i); /* 0 2 4 6 8 */
    fset_int_it lo, hi;
    fset_int_equal_range(&a, 4, &lo, &hi);
    assert(fset_int_it_index(&lo) == 2 && fset_int_it_index(&hi) == 3 && *lo.ref == 4 && *hi.ref == 6);
    fset_int_equal_range(&a, 5, &lo, &hi);
    assert(fset_int_it_index(&lo) == 3 && fset_int_it_index(&hi) == 3);
    fset_int_equal_range(&a, 9, &lo, &hi);
    assert(fset_int_it_done(&lo) && fset_int_it_done(&hi));
    fset_int_free(&a);

    /* multiset: insert_found keeps the duplicate, after its equals */
    fmset_int m = fmset_int_init(NULL);
    int found = -1;
    fmset_int_it it = fmset_int_insert_found(&m, 3, &found);
    assert(found == 0 && *it.ref == 3 && fmset_int_size(&m) == 1);
    fmset_int_insert_found(&m, 5, &found);
    assert(found == 0);
    it = fmset_int_insert_found(&m, 3, &found);
    assert(found == 1 && *it.ref == 3 && fmset_int_it_index(&it) == 1 && fmset_int_size(&m) == 3);
    /* multiset replace accepts duplicates */
    fmset_int n = fmset_int_init(NULL);
    fmset_int_insert(&n, 7);
    fmset_int_insert(&n, 7);
    fmset_int_insert(&n, 1);
    fmset_int_replace(&m, &n);
    assert(fmset_int_size(&m) == 3 && fmset_int_size(&n) == 0);
    assert(m.vector[0] == 1 && m.vector[1] == 7 && m.vector[2] == 7);
    fmset_int_free(&m);
    fmset_int_free(&n);

    /* non-POD insert_found frees the rejected duplicate */
    fset_own o = fset_own_init(own_cmp);
    o.equal = own_eq;
    fset_own_it oi = fset_own_insert_found(&o, own_make("fig"), &found);
    assert(found == 0 && !strcmp(oi.ref->s, "fig"));
    char *stored = oi.ref->s;
    oi = fset_own_insert_found(&o, own_make("fig"), &found);
    assert(found == 1 && oi.ref->s == stored && fset_own_size(&o) == 1);
    fset_own_free(&o);
}

int main(void)
{
    test_flat_set_ranges();
    test_flat_set_int();
    test_flat_multiset_int();
    test_flat_set_own();
    test_flat_multiset_own();
    test_flat_set_methods();
    test_flat_set_more();
    printf("%s: PASS\n", __FILE__);
    return 0;
}
