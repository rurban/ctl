#include <assert.h>
#include <stddef.h>

#define POD
#define T int
#include <ctl/btree_set.h>

static int compare3(int *left, int *right)
{
    return (*left > *right) - (*left < *right);
}

static void expect_order(btset_int *values, const int *expected, size_t size)
{
    assert(values->size == size);
    for (size_t i = 0; i < size; i++)
        assert(*btset_int_at(values, i) == expected[i]);

    btset_int_it iter = btset_int_begin(values);
    for (size_t i = 0; i < size; i++)
    {
        assert(!btset_int_it_done(&iter));
        assert(*iter.ref == expected[i]);
        btset_int_it_next(&iter);
    }
    assert(btset_int_it_done(&iter));
}

static int is_odd(int *value)
{
    return *value & 1;
}

static void test_std_members(void)
{
    btset_int a = btset_int_init(compare3);
    for (int i = 0; i < 40; i += 2)
        btset_int_insert(&a, i); // 0..38 even

    // lower_bound / upper_bound / equal_range
    btset_int_it it = btset_int_lower_bound(&a, 10);
    assert(it.index == 5 && *it.ref == 10);
    it = btset_int_lower_bound(&a, 11);
    assert(*it.ref == 12);
    it = btset_int_upper_bound(&a, 10);
    assert(*it.ref == 12);
    it = btset_int_upper_bound(&a, 38);
    assert(btset_int_it_done(&it));
    it = btset_int_lower_bound(&a, -1);
    assert(it.index == 0 && *it.ref == 0);
    it = btset_int_find(&a, 20);
    assert(it.index == 10 && *it.ref == 20);
    it = btset_int_find(&a, 21);
    assert(btset_int_it_done(&it));
    it = btset_int_find(&a, 99);
    assert(btset_int_it_done(&it));
    btset_int_it lo, hi;
    btset_int_equal_range(&a, 20, &lo, &hi);
    assert(lo.index == 10 && hi.index == 11 && *lo.ref == 20 && *hi.ref == 22);
    btset_int_equal_range(&a, 21, &lo, &hi);
    assert(lo.index == hi.index && *lo.ref == 22);
    btset_int_equal_range(&a, 99, &lo, &hi);
    assert(btset_int_it_done(&lo) && btset_int_it_done(&hi));

    // emplace / emplace_hint
    int v = 7;
    it = btset_int_emplace(&a, &v);
    assert(*it.ref == 7 && it.index == 4);
    v = 7;
    it = btset_int_emplace(&a, &v);
    assert(*it.ref == 7 && a.size == 21);
    btset_int_it hint = btset_int_begin(&a);
    v = 39;
    it = btset_int_emplace_hint(&hint, &v);
    assert(*it.ref == 39 && it.index == 21 && a.size == 22);

    // extract
    bool found = false;
    assert(btset_int_extract(&a, 7, &found) == 7 && found);
    assert(!btset_int_contains(&a, 7) && a.size == 21);
    assert(btset_int_extract(&a, 7, &found) == 0 && !found);
    assert(btset_int_extract(&a, 39, NULL) == 39);

    // erase_if
    btset_int b = btset_int_init(compare3);
    for (int i = 0; i < 10; i++)
        btset_int_insert(&b, i);
    assert(btset_int_erase_if(&b, is_odd) == 5);
    const int evens[] = {0, 2, 4, 6, 8};
    expect_order(&b, evens, 5);
    assert(btset_int_erase_if(&b, is_odd) == 0);

    // equal
    btset_int c = btset_int_copy(&b);
    assert(btset_int_equal(&b, &c));
    btset_int_insert(&c, 1);
    assert(!btset_int_equal(&b, &c));

    // merge: a new set, inputs unchanged
    btset_int d = btset_int_init(compare3);
    for (int i = 5; i < 12; i++)
        btset_int_insert(&d, i);
    const int before[] = {0, 2, 4, 6, 8};
    expect_order(&b, before, 5);
    btset_int m = btset_int_merge(&b, &d);
    const int merged[] = {0, 2, 4, 5, 6, 7, 8, 9, 10, 11};
    expect_order(&m, merged, 10);
    expect_order(&b, before, 5);
    const int left[] = {5, 6, 7, 8, 9, 10, 11};
    expect_order(&d, left, 7);
    btset_int self_merged = btset_int_merge(&d, &d);
    expect_order(&self_merged, left, 7);
    btset_int_free(&self_merged);
    btset_int_free(&b);
    b = m;

    // insert_range
    btset_int e = btset_int_init(compare3);
    btset_int_insert(&e, 100);
    btset_int_it range = btset_int_lower_bound(&b, 6);
    range.end = btset_int_lower_bound(&b, 10).index;
    btset_int_insert_range(&e, &range);
    const int ranged[] = {6, 7, 8, 9, 100};
    expect_order(&e, ranged, 5);
    range = btset_int_begin(&e);
    btset_int_insert_range(&e, &range);
    assert(e.size == 5);

    btset_int_free(&e);
    btset_int_free(&d);
    btset_int_free(&c);
    btset_int_free(&b);
    btset_int_free(&a);
}

int main(void)
{
    btset_int values = btset_int_init(compare3);
    const int input[] = {10, 5, 20, 6, 12, 30, 7, 17, 3, 2, 4, 11, 13, 14, 15, 16, 18, 19, 1, 8, 9};
    const int ordered[] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 30};

    for (size_t i = 0; i < sizeof(input) / sizeof(*input); i++)
        assert(btset_int_insert(&values, input[i]));
    assert(btset_int_insert(&values, 10));
    expect_order(&values, ordered, sizeof(ordered) / sizeof(*ordered));
    assert(btset_int_contains(&values, 14));
    assert(!btset_int_contains(&values, 21));
    assert(btset_int_count(&values, 1) == 1);
    assert(btset_int_count(&values, 21) == 0);
    assert(*btset_int_front(&values) == 1);
    assert(*btset_int_back(&values) == 30);

    assert(btset_int_erase(&values, 10));
    assert(!btset_int_erase(&values, 21));
    const int without_ten[] = {1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 30};
    expect_order(&values, without_ten, sizeof(without_ten) / sizeof(*without_ten));

    btset_int copy = btset_int_copy(&values);
    expect_order(&copy, without_ten, sizeof(without_ten) / sizeof(*without_ten));
    btset_int_free(&copy);
    btset_int_free(&values);
    test_std_members();
    return 0;
}
