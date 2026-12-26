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

static int own_is_q(own *o)
{
    return strcmp(o->s, "q") == 0;
}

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

static void test_more(void)
{
    typedef inplace_vec8_int V;
    typedef inplace_vec8_int_it It;
    V a = inplace_vec8_int_init();
    /* try_push_back with room returns the slot */
    for (int i = 1; i <= 3; i++)
    {
        int *slot = inplace_vec8_int_try_push_back(&a, i);
        assert(slot == &a.vector[i - 1] && *slot == i);
    }
    check(&a, (int[]){1, 2, 3}, 3);
    assert(inplace_vec8_int_get(&a, 0) == 1 && inplace_vec8_int_get(&a, 2) == 3);
    /* find: missing key */
    It f = inplace_vec8_int_find(&a, 42);
    assert(inplace_vec8_int_it_done(&f));
    /* iterator helpers */
    It it = inplace_vec8_int_begin(&a);
    assert(inplace_vec8_int_it_index(&it) == 0 && inplace_vec8_int_it_ref(&it) == &a.vector[0]);
    inplace_vec8_int_it_next(&it);
    inplace_vec8_int_it_next(&it);
    assert(inplace_vec8_int_it_index(&it) == 2 && *it.ref == 3);
    inplace_vec8_int_it_prev(&it);
    assert(inplace_vec8_int_it_index(&it) == 1 && *it.ref == 2);
    It other = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_set_pos(&other, &it);
    assert(other.ref == it.ref && *other.ref == 2);
    other = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_set_end(&other, &it); /* [0,1) */
    assert(inplace_vec8_int_it_distance_range(&other) == 1);
    inplace_vec8_int_it_next(&other);
    assert(inplace_vec8_int_it_done(&other));
    assert(!inplace_vec8_int_it_done(&it));
    inplace_vec8_int_it_set_done(&it);
    assert(inplace_vec8_int_it_done(&it) && inplace_vec8_int_it_index(&it) == 3);
    /* insert in the middle: pos stays on the new element, the end moves */
    It pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&pos, 1);
    inplace_vec8_int_insert(&pos, 9);
    check(&a, (int[]){1, 9, 2, 3}, 4);
    assert(*pos.ref == 9 && pos.end == &a.vector[4]);
    /* insert into a sub-range [0,2): its end grows by one */
    pos = inplace_vec8_int_begin(&a);
    It last = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&last, 2);
    inplace_vec8_int_it_range(&pos, &last);
    inplace_vec8_int_insert(&pos, 8);
    check(&a, (int[]){8, 1, 9, 2, 3}, 5);
    assert(*pos.ref == 8 && inplace_vec8_int_it_distance_range(&pos) == 3);
    /* insert at the end */
    pos = inplace_vec8_int_end(&a);
    inplace_vec8_int_insert(&pos, 7);
    check(&a, (int[]){8, 1, 9, 2, 3, 7}, 6);
    assert(inplace_vec8_int_it_done(&pos) && pos.ref == &a.vector[6]);
    /* erase by iterator returns the following element */
    pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&pos, 2);
    It nx = inplace_vec8_int_erase(&pos);
    check(&a, (int[]){8, 1, 2, 3, 7}, 5);
    assert(*nx.ref == 2 && inplace_vec8_int_it_index(&nx) == 2);
    /* erase the last one */
    pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&pos, 4);
    nx = inplace_vec8_int_erase(&pos);
    check(&a, (int[]){8, 1, 2, 3}, 4);
    assert(inplace_vec8_int_it_done(&nx));
    /* erase_range: empty range, middle [1,3), up to the end */
    pos = inplace_vec8_int_end(&a);
    assert(inplace_vec8_int_erase_range(&pos) == &pos);
    check(&a, (int[]){8, 1, 2, 3}, 4);
    pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&pos, 1);
    last = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&last, 3);
    inplace_vec8_int_it_range(&pos, &last);
    assert(inplace_vec8_int_erase_range(&pos) == &pos);
    check(&a, (int[]){8, 3}, 2);
    assert(a.vector[2] == 0 && a.vector[3] == 0);
    pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&pos, 1);
    inplace_vec8_int_erase_range(&pos);
    check(&a, (int[]){8}, 1);
    /* assign: grow, shrink, to full capacity, to nothing */
    inplace_vec8_int_assign(&a, 3, 5);
    check(&a, (int[]){5, 5, 5}, 3);
    inplace_vec8_int_assign(&a, 1, 6);
    check(&a, (int[]){6}, 1);
    inplace_vec8_int_assign(&a, 8, 2);
    check(&a, (int[]){2, 2, 2, 2, 2, 2, 2, 2}, 8);
    inplace_vec8_int_assign(&a, 0, 1);
    assert(inplace_vec8_int_empty(&a));
    /* insert_count: at the end of an empty one, in the middle, zero */
    pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_insert_count(&pos, 2, 1);
    check(&a, (int[]){1, 1}, 2);
    pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_it_advance(&pos, 1);
    inplace_vec8_int_insert_count(&pos, 3, 4);
    check(&a, (int[]){1, 4, 4, 4, 1}, 5);
    pos = inplace_vec8_int_begin(&a);
    inplace_vec8_int_insert_count(&pos, 0, 3);
    check(&a, (int[]){1, 4, 4, 4, 1}, 5);
    /* erase_if */
    assert(inplace_vec8_int_erase_if(&a, is_even) == 3);
    check(&a, (int[]){1, 1}, 2);
    assert(inplace_vec8_int_erase_if(&a, is_even) == 0);
    /* shrink_to_fit is a no-op. call it via a volatile pointer, a direct call is optimized away */
    void (*volatile shrink)(inplace_vec8_int *) = inplace_vec8_int_shrink_to_fit;
    shrink(&a);
    check(&a, (int[]){1, 1}, 2);
    assert(inplace_vec8_int_capacity(&a) == 8);
    inplace_vec8_int_free(&a);
}

static void check_own(inplace_vec4_own *a, const char **want, size_t n)
{
    assert(inplace_vec4_own_size(a) == n);
    for (size_t i = 0; i < n; i++)
        assert(strcmp(inplace_vec4_own_at(a, i)->s, want[i]) == 0);
}

static void test_own_more(void)
{
    inplace_vec4_own a = inplace_vec4_own_init();
    a.compare = own_cmp;
    inplace_vec4_own_push_back(&a, own_make("a"));
    inplace_vec4_own_push_back(&a, own_make("b"));
    /* insert_count copies the value and frees it */
    inplace_vec4_own_it pos = inplace_vec4_own_begin(&a);
    inplace_vec4_own_it_advance(&pos, 1);
    inplace_vec4_own_insert_count(&pos, 2, own_make("m"));
    check_own(&a, (const char *[]){"a", "m", "m", "b"}, 4);
    assert(inplace_vec4_own_at(&a, 1)->s != inplace_vec4_own_at(&a, 2)->s);
    inplace_vec4_own_shrink_to_fit(&a);
    assert(inplace_vec4_own_capacity(&a) == 4 && inplace_vec4_own_size(&a) == 4);
    /* iterator helpers */
    inplace_vec4_own_it it = inplace_vec4_own_end(&a);
    inplace_vec4_own_it_prev(&it);
    assert(strcmp(it.ref->s, "b") == 0 && inplace_vec4_own_it_index(&it) == 3);
    inplace_vec4_own_it first = inplace_vec4_own_begin(&a);
    inplace_vec4_own_it_set_end(&first, &it); /* [0,3) */
    assert(inplace_vec4_own_it_distance_range(&first) == 3);
    inplace_vec4_own_it_prev(&it);
    inplace_vec4_own_it_prev(&it);
    inplace_vec4_own_it_set_pos(&first, &it); /* [1,3) */
    assert(inplace_vec4_own_it_distance_range(&first) == 2 && first.ref == &a.vector[1]);
    /* owning erase_range frees the erased and zeroes the vacated slots */
    inplace_vec4_own_erase_range(&first);
    check_own(&a, (const char *[]){"a", "b"}, 2);
    assert(a.vector[2].s == NULL && a.vector[3].s == NULL);
    /* owning insert/erase by iterator */
    pos = inplace_vec4_own_begin(&a);
    inplace_vec4_own_insert(&pos, own_make("0"));
    check_own(&a, (const char *[]){"0", "a", "b"}, 3);
    assert(strcmp(pos.ref->s, "0") == 0);
    inplace_vec4_own_it_next(&pos);
    inplace_vec4_own_it nx = inplace_vec4_own_erase(&pos);
    check_own(&a, (const char *[]){"0", "b"}, 2);
    assert(strcmp(nx.ref->s, "b") == 0);
    /* owning assign / erase_if / find / get */
    inplace_vec4_own_assign(&a, 3, own_make("q"));
    check_own(&a, (const char *[]){"q", "q", "q"}, 3);
    own g = inplace_vec4_own_get(&a, 2);
    assert(g.s == a.vector[2].s);
    own key = own_make("zz");
    inplace_vec4_own_it f = inplace_vec4_own_find(&a, key);
    assert(inplace_vec4_own_it_done(&f));
    own_free(&key);
    key = own_make("q");
    f = inplace_vec4_own_find(&a, key);
    assert(f.ref == &a.vector[0]);
    own_free(&key);
    inplace_vec4_own_it_set_done(&f);
    assert(inplace_vec4_own_it_done(&f));
    assert(inplace_vec4_own_erase_if(&a, own_is_q) == 3 && inplace_vec4_own_empty(&a));
    /* owning resize copies the value and frees it: grow, then shrink */
    inplace_vec4_own_resize(&a, 3, own_make("r"));
    check_own(&a, (const char *[]){"r", "r", "r"}, 3);
    assert(a.vector[0].s != a.vector[1].s);
    inplace_vec4_own_resize(&a, 1, own_make("s"));
    check_own(&a, (const char *[]){"r"}, 1);
    assert(a.vector[1].s == NULL && a.vector[2].s == NULL);
    inplace_vec4_own_free(&a);
}

int main(void)
{
    test_pod();
    test_cxx26();
    test_iter();
    test_own();
    test_more();
    test_own_more();
    printf("%s: PASS\n", __FILE__);
    return 0;
}
