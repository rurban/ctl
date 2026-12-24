/* Functional tests for inplace_vector (C++26): a resizable, fixed-capacity,
   inline (no-heap) contiguous array.  Pure C assertion tests.
   SPDX-License-Identifier: MIT */

#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define POD
#define N 8
#define T int
#include <ctl/inplace_vector.h>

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
static int own_cmp(own *a, own *b)
{
    return strcmp(a->s, b->s) < 0;
}

#define N 4
#define T own
#include <ctl/inplace_vector.h>

static int is_even(int *a)
{
    return (*a % 2) == 0;
}

static void test_pod(void)
{
    inplace_vec8_int a = inplace_vec8_int_init();
    assert(inplace_vec8_int_capacity(&a) == 8);
    assert(inplace_vec8_int_max_size() == 8);
    assert(inplace_vec8_int_empty(&a));
    /* inline storage: object carries no heap pointer for the data */
    assert(sizeof(inplace_vec8_int) >= 8 * sizeof(int));
    for (int i = 0; i < 8; i++)
        inplace_vec8_int_push_back(&a, i);
    assert(inplace_vec8_int_size(&a) == 8);
    assert(*inplace_vec8_int_front(&a) == 0 && *inplace_vec8_int_back(&a) == 7);
    /* full: try_push_back fails without corrupting */
    assert(inplace_vec8_int_try_push_back(&a, 99) == NULL);
    assert(inplace_vec8_int_size(&a) == 8);
    /* contiguity */
    int *d = inplace_vec8_int_data(&a);
    for (int i = 0; i < 8; i++)
        assert(d[i] == i);
    /* erase front, insert front */
    inplace_vec8_int_erase_index(&a, 0);
    assert(inplace_vec8_int_size(&a) == 7 && *inplace_vec8_int_front(&a) == 1);
    inplace_vec8_int_insert_index(&a, 0, 42);
    assert(*inplace_vec8_int_front(&a) == 42 && inplace_vec8_int_size(&a) == 8);
    /* remove_if evens: {42,2,4,6} gone -> {1,3,5,7} */
    assert(inplace_vec8_int_remove_if(&a, is_even) == 4);
    assert(inplace_vec8_int_size(&a) == 4);
    /* sort */
    inplace_vec8_int_push_back(&a, 0);
    inplace_vec8_int_sort(&a);
    int prev = -1;
    foreach (inplace_vec8_int, &a, it)
    {
        assert(*it.ref > prev);
        prev = *it.ref;
    }
    inplace_vec8_int_it f = inplace_vec8_int_find(&a, 5);
    assert(!inplace_vec8_int_it_done(&f) && *f.ref == 5);
    /* copy + swap + resize */
    inplace_vec8_int b = inplace_vec8_int_copy(&a);
    assert(inplace_vec8_int_size(&b) == inplace_vec8_int_size(&a));
    inplace_vec8_int c = inplace_vec8_int_init();
    inplace_vec8_int_swap(&b, &c);
    assert(inplace_vec8_int_empty(&b) && inplace_vec8_int_size(&c) == 5);
    inplace_vec8_int_resize(&c, 2, 0);
    assert(inplace_vec8_int_size(&c) == 2);
    inplace_vec8_int_resize(&c, 8, 7);
    assert(inplace_vec8_int_size(&c) == 8 && *inplace_vec8_int_back(&c) == 7);
    inplace_vec8_int_free(&a);
    inplace_vec8_int_free(&b);
    inplace_vec8_int_free(&c);
}

static void check(inplace_vec8_int *a, const int *want, size_t n)
{
    assert(inplace_vec8_int_size(a) == n);
    for (size_t i = 0; i < n; i++)
        assert(*inplace_vec8_int_at(a, i) == want[i]);
}

static void test_cxx26(void)
{
    inplace_vec8_int a = inplace_vec8_int_init();
    /* reserve/shrink_to_fit are no-ops on the fixed capacity */
    inplace_vec8_int_reserve(&a, 8);
    inplace_vec8_int_shrink_to_fit(&a);
    assert(inplace_vec8_int_capacity(&a) == 8 && inplace_vec8_int_empty(&a));
    /* assign_range: grow, shrink, and from self */
    int src[] = {1, 2, 3, 4, 5};
    inplace_vec8_int_assign_range(&a, src, src + 5);
    check(&a, src, 5);
    inplace_vec8_int_assign_range(&a, src + 3, src + 5);
    check(&a, (int[]){4, 5}, 2);
    inplace_vec8_int_assign_range(&a, src, src + 4);
    inplace_vec8_int_assign_range(&a, inplace_vec8_int_data(&a) + 1, inplace_vec8_int_data(&a) + 4);
    check(&a, (int[]){2, 3, 4}, 3);
    /* emplace in the middle and at end */
    inplace_vec8_int_it pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&pos, 1);
    int v = 9;
    inplace_vec8_int_emplace(&pos, &v);
    check(&a, (int[]){2, 9, 3, 4}, 4);
    pos = inplace_vec8_int_end(&a);
    v = 7;
    inplace_vec8_int_emplace(&pos, &v);
    check(&a, (int[]){2, 9, 3, 4, 7}, 5);
    /* equal */
    inplace_vec8_int b = inplace_vec8_int_copy(&a);
    assert(inplace_vec8_int_equal(&a, &b));
    *inplace_vec8_int_at(&b, 2) = 0;
    assert(!inplace_vec8_int_equal(&a, &b));
    /* insert_range from another vector */
    inplace_vec8_int_assign_range(&b, src, src + 3);
    inplace_vec8_int_assign_range(&a, src + 3, src + 5);
    inplace_vec8_int_it r = inplace_vec8_int_begin(&b);
    inplace_vec8_int_it r2 = inplace_vec8_int_end(&b);
    inplace_vec8_int_it_range(&r, &r2);
    pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&pos, 1);
    inplace_vec8_int_insert_range(&pos, &r);
    check(&a, (int[]){4, 1, 2, 3, 5}, 5);
    /* insert_range from self: insert [1,4) of {4,1,2,3,5} at 2 */
    r = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&r, 1);
    r2 = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&r2, 4);
    inplace_vec8_int_it_range(&r, &r2);
    pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&pos, 2);
    inplace_vec8_int_insert_range(&pos, &r);
    check(&a, (int[]){4, 1, 1, 2, 3, 2, 3, 5}, 8);
    inplace_vec8_int_free(&a);
    inplace_vec8_int_free(&b);
}

static void test_iter(void)
{
    int src[] = {10, 11, 12, 13, 14, 15};
    inplace_vec8_int a = inplace_vec8_int_init();
    inplace_vec8_int_assign_range(&a, src, src + 6);
    inplace_vec8_int_it first = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it last = inplace_vec8_int_end(&a);
    /* distance */
    assert(inplace_vec8_int_it_distance(&first, &last) == 6);
    assert(inplace_vec8_int_it_distance(&last, &first) == -6);
    /* advance: forward, backward, past the end */
    assert(inplace_vec8_int_it_advance(&first, 2) == &first);
    assert(*first.ref == 12 && inplace_vec8_int_it_distance(&first, &last) == 4);
    inplace_vec8_int_it_advance(&first, -1);
    assert(*first.ref == 11);
    inplace_vec8_int_it_advance(&first, 5);
    assert(inplace_vec8_int_it_done(&first));
    first = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&first, 7);
    assert(inplace_vec8_int_it_done(&first));
    first = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&first, -1);
    assert(inplace_vec8_int_it_done(&first));
    /* range [1,4) */
    first = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&first, 1);
    last = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&last, 4);
    inplace_vec8_int_it_range(&first, &last);
    assert(inplace_vec8_int_it_distance_range(&first) == 3);
    int sum = 0, n = 0;
    for (inplace_vec8_int_it i = first; !inplace_vec8_int_it_done(&i); inplace_vec8_int_it_next(&i), n++)
        sum += *i.ref;
    assert(n == 3 && sum == 11 + 12 + 13);
    /* advance_end: grow, shrink, and rejected outside [ref, size] */
    inplace_vec8_int_it_advance_end(&first, 2);
    assert(inplace_vec8_int_it_distance_range(&first) == 5);
    inplace_vec8_int_it_advance_end(&first, 1);
    assert(inplace_vec8_int_it_distance_range(&first) == 5);
    inplace_vec8_int_it_advance_end(&first, -4);
    assert(inplace_vec8_int_it_distance_range(&first) == 1);
    inplace_vec8_int_it_advance_end(&first, -2);
    assert(inplace_vec8_int_it_distance_range(&first) == 1);
    inplace_vec8_int_it_advance(&first, 1);
    assert(inplace_vec8_int_it_done(&first));
    /* advance_end on an empty container: nothing to move to */
    inplace_vec8_int_clear(&a);
    first = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance_end(&first, 3);
    assert(inplace_vec8_int_it_distance_range(&first) == 0);
    inplace_vec8_int_it_advance_end(&first, -3);
    assert(inplace_vec8_int_it_distance_range(&first) == 0 && inplace_vec8_int_it_done(&first));
    inplace_vec8_int_free(&a);
}

static void test_own(void)
{
    inplace_vec4_own a = inplace_vec4_own_init();
    a.compare = own_cmp;
    const char *w[] = {"pear", "apple", "kiwi", "fig"};
    for (int i = 0; i < 4; i++)
        inplace_vec4_own_push_back(&a, own_make(w[i]));
    assert(inplace_vec4_own_size(&a) == 4);
    /* full */
    assert(inplace_vec4_own_try_push_back(&a, own_make("plum")) == NULL);
    inplace_vec4_own_sort(&a);
    assert(strcmp(inplace_vec4_own_front(&a)->s, "apple") == 0);
    inplace_vec4_own b = inplace_vec4_own_copy(&a);
    inplace_vec4_own_erase_index(&a, 0);
    assert(inplace_vec4_own_size(&a) == 3 && inplace_vec4_own_size(&b) == 4);
    inplace_vec4_own_free(&a);
    inplace_vec4_own_free(&b);

    /* owning assign_range/insert_range/emplace must not leak or double free */
    own src[2] = {own_make("x"), own_make("y")};
    a = inplace_vec4_own_init();
    a.compare = own_cmp;
    inplace_vec4_own_push_back(&a, own_make("z"));
    inplace_vec4_own_assign_range(&a, src, src + 2);
    assert(inplace_vec4_own_size(&a) == 2 && strcmp(inplace_vec4_own_back(&a)->s, "y") == 0);
    inplace_vec4_own_it pos = inplace_vec4_own_begin(&a);
    own e = own_make("e");
    inplace_vec4_own_emplace(&pos, &e);
    assert(strcmp(inplace_vec4_own_front(&a)->s, "e") == 0);
    b = inplace_vec4_own_copy(&a);
    assert(inplace_vec4_own_equal(&a, &b));
    inplace_vec4_own_pop_back(&b);
    inplace_vec4_own_pop_back(&b);
    inplace_vec4_own_it r = inplace_vec4_own_begin(&b);
    pos = inplace_vec4_own_end(&a);
    inplace_vec4_own_insert_range(&pos, &r);
    assert(inplace_vec4_own_size(&a) == 4 && strcmp(inplace_vec4_own_back(&a)->s, "e") == 0);
    inplace_vec4_own_free(&a);
    inplace_vec4_own_free(&b);
    own_free(&src[0]);
    own_free(&src[1]);
}

int main(void)
{
    test_pod();
    test_cxx26();
    test_iter();
    test_own();
    printf("%s: PASS\n", __FILE__);
    return 0;
}
