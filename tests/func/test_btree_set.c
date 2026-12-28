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
    assert(btset_int_it_index(&it) == 5 && *it.ref == 10);
    it = btset_int_lower_bound(&a, 11);
    assert(*it.ref == 12);
    it = btset_int_upper_bound(&a, 10);
    assert(*it.ref == 12);
    it = btset_int_upper_bound(&a, 38);
    assert(btset_int_it_done(&it));
    it = btset_int_lower_bound(&a, -1);
    assert(btset_int_it_index(&it) == 0 && *it.ref == 0);
    it = btset_int_find(&a, 20);
    assert(btset_int_it_index(&it) == 10 && *it.ref == 20);
    it = btset_int_find(&a, 21);
    assert(btset_int_it_done(&it));
    it = btset_int_find(&a, 99);
    assert(btset_int_it_done(&it));
    btset_int_it lo, hi;
    btset_int_equal_range(&a, 20, &lo, &hi);
    assert(btset_int_it_index(&lo) == 10 && btset_int_it_index(&hi) == 11 && *lo.ref == 20 && *hi.ref == 22);
    btset_int_equal_range(&a, 21, &lo, &hi);
    assert(btset_int_it_index(&lo) == btset_int_it_index(&hi) && *lo.ref == 22);
    btset_int_equal_range(&a, 99, &lo, &hi);
    assert(btset_int_it_done(&lo) && btset_int_it_done(&hi));

    // emplace / emplace_hint
    int v = 7;
    it = btset_int_emplace(&a, &v);
    assert(*it.ref == 7 && btset_int_it_index(&it) == 4);
    v = 7;
    it = btset_int_emplace(&a, &v);
    assert(*it.ref == 7 && a.size == 21);
    btset_int_it hint = btset_int_begin(&a);
    v = 39;
    it = btset_int_emplace_hint(&hint, &v);
    assert(*it.ref == 39 && btset_int_it_index(&it) == 21 && a.size == 22);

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
    btset_int_it last = btset_int_lower_bound(&b, 10);
    btset_int_it_set_end(&range, &last);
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

// Deep tree (several levels, scrambled insert order): forward and backward
// traversal, advance, distance, bounds after erase.
static void test_iterators(void)
{
    enum { N = 1000 };
    btset_int a = btset_int_init(compare3);
    for (int i = 0; i < N; i++)
        btset_int_insert(&a, (i * 7919) % N); // permutation of 0..N-1
    assert(a.size == N);

    int expected = 0;
    foreach (btset_int, &a, it)
        assert(*it.ref == expected++);
    assert(expected == N);

    btset_int_it it = btset_int_end(&a);
    for (int i = N - 1; i >= 0; i--)
    {
        btset_int_it_prev(&it);
        assert(it.ref && *it.ref == i);
    }
    btset_int_it_prev(&it); // before the first value
    assert(btset_int_it_done(&it));

    it = btset_int_begin(&a);
    btset_int_it_advance(&it, 500);
    assert(*it.ref == 500 && btset_int_it_index(&it) == 500);
    btset_int_it_advance(&it, -499);
    assert(*it.ref == 1);
    btset_int_it_advance(&it, -2);
    assert(btset_int_it_done(&it));
    it = btset_int_end(&a);
    btset_int_it_advance(&it, -1);
    assert(*it.ref == N - 1);
    btset_int_it_advance(&it, 5);
    assert(btset_int_it_done(&it));

    btset_int_it lo = btset_int_lower_bound(&a, 100);
    btset_int_it hi = btset_int_lower_bound(&a, 250);
    assert(btset_int_it_distance(&lo, &hi) == 150);
    assert(btset_int_it_distance(&hi, &lo) == -150);
    btset_int_it_range(&lo, &hi);
    assert(btset_int_it_distance_range(&lo) == 150);
    expected = 100;
    foreach_range_(btset_int, r, &lo)
        assert(*r.ref == expected++);
    assert(expected == 250);

    for (int i = 0; i < N; i += 2)
        assert(btset_int_erase(&a, i));
    expected = 1;
    foreach (btset_int, &a, it2)
    {
        assert(*it2.ref == expected);
        expected += 2;
    }
    it = btset_int_lower_bound(&a, 500);
    assert(*it.ref == 501);
    btset_int_it_prev(&it);
    assert(*it.ref == 499);
    btset_int_free(&a);
}

static int generated;
static int gen(void)
{
    return generated += 3;
}

static int negate(int *value)
{
    return -*value;
}

static int add(int *left, int *right)
{
    return *left + *right;
}

// swap, the sorted generate/transform family and the iterator position helpers
static void test_generate_transform(void)
{
    btset_int a = btset_int_init(compare3);
    for (int i = 0; i < 10; i++)
        btset_int_insert(&a, i);
    generated = 100;
    btset_int_generate(&a, gen);
    const int all[] = {103, 106, 109, 112, 115, 118, 121, 124, 127, 130};
    expect_order(&a, all, 10);

    // an empty range generates nothing
    btset_int_it range = btset_int_lower_bound(&a, 109);
    btset_int_it last = range;
    btset_int_it_range(&range, &last);
    btset_int_generate_range(&range, gen);
    assert(generated == 130);
    expect_order(&a, all, 10);

    // [109, 118) is replaced by three new values
    range = btset_int_lower_bound(&a, 109);
    btset_int_it_advance_end(&range, 3);
    assert(btset_int_it_distance_range(&range) == 3 && *range.end == 118);
    btset_int_generate_range(&range, gen);
    const int ranged[] = {103, 106, 118, 121, 124, 127, 130, 133, 136, 139};
    expect_order(&a, ranged, 10);

    btset_int_generate_n(&a, 2, gen);
    range = btset_int_begin(&a);
    btset_int_generate_n_range(&range, 1, gen);
    const int more[] = {103, 106, 118, 121, 124, 127, 130, 133, 136, 139, 142, 145, 148};
    expect_order(&a, more, 13);

    // set_pos
    btset_int_it pos = btset_int_begin(&a);
    last = btset_int_lower_bound(&a, 121);
    btset_int_it_set_pos(&pos, &last);
    assert(*pos.ref == 121 && btset_int_it_index(&pos) == 3);
    btset_int_it_next(&pos);
    assert(*pos.ref == 124);

    // transform: a new set, the source is unchanged
    btset_int b = btset_int_transform(&a, negate);
    expect_order(&a, more, 13);
    const int negated[] = {-148, -145, -142, -139, -136, -133, -130, -127, -124, -121, -118, -106, -103};
    expect_order(&b, negated, 13);

    // transform_range: [103, 118) negated into c
    btset_int c = btset_int_init(compare3);
    btset_int_insert(&c, 0);
    range = btset_int_begin(&a);
    btset_int_it_advance_end(&range, 2);
    btset_int_it dest = btset_int_transform_range(&range, btset_int_begin(&c), negate);
    assert(dest.container == &c);
    const int two[] = {-106, -103, 0};
    expect_order(&c, two, 3);

    // transform_it_range stops at the shorter range: 103-148, 106-145
    btset_int d = btset_int_init(compare3);
    range = btset_int_begin(&a);
    pos = btset_int_begin(&b);
    btset_int_it_advance_end(&pos, 2);
    btset_int_transform_it_range(&range, &pos, btset_int_begin(&d), add);
    const int sums[] = {-45, -39};
    expect_order(&d, sums, 2);
    assert(btset_int_it_done(&pos));

    btset_int_swap(&c, &d);
    expect_order(&c, sums, 2);
    expect_order(&d, two, 3);

    btset_int_free(&d);
    btset_int_free(&c);
    btset_int_free(&b);
    btset_int_free(&a);
}

// Erasing a missing key still merges minimal children on the way down: with
// root [4] over [1 2 3] and [5 6 7] the root empties and must be collapsed.
static void test_erase_missing_merges_root(void)
{
    btset_int values = btset_int_init(compare3);
    for (int i = 1; i <= 8; i++)
        assert(btset_int_insert(&values, i));
    assert(btset_int_erase(&values, 8));
    assert(!values.root->leaf && values.root->count == 1);
    assert(!btset_int_erase(&values, 100));
    assert(values.root->leaf && values.root->count == 7 && !values.root->parent);
    const int seven[] = {1, 2, 3, 4, 5, 6, 7};
    expect_order(&values, seven, 7);
    for (int i = 1; i <= 7; i++)
        assert(btset_int_erase(&values, i));
    assert(!values.root && values.size == 0);
    btset_int_free(&values);
}

int main(void)
{
    test_erase_missing_merges_root();
    test_iterators();
    test_generate_transform();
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
