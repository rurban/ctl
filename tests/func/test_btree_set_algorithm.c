// btree_set.h with INCLUDE_ALGORITHM: btset's own merge/lower_bound/
// upper_bound/equal_range must coexist with algorithm.h.
#include <assert.h>
#include <stddef.h>

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include <ctl/btree_set.h>

static int compare3(int *left, int *right)
{
    return (*left > *right) - (*left < *right);
}

static int is_odd(int *value)
{
    return *value & 1;
}

int main(void)
{
    btset_int a = btset_int_init(compare3);
    btset_int b = btset_int_init(compare3);
    for (int i = 0; i < 20; i += 2)
        btset_int_insert(&a, i);
    for (int i = 1; i < 10; i += 3)
        btset_int_insert(&b, i);

    btset_int_it lo = btset_int_lower_bound(&a, 5);
    assert(btset_int_it_index(&lo) == 3);
    btset_int_it hi = btset_int_upper_bound(&a, 6);
    assert(btset_int_it_index(&hi) == 4);
    btset_int_equal_range(&a, 8, &lo, &hi);
    assert(btset_int_it_index(&lo) == 4 && btset_int_it_index(&hi) == 5);

    btset_int m = btset_int_merge(&a, &b);
    assert(m.size == a.size + b.size - 1); // 4 is in both
    assert(*btset_int_at(&m, 1) == 1);

    // generic algorithms from algorithm.h
    assert(btset_int_count_if(&m, is_odd) == 2);
    assert(btset_int_any_of(&m, is_odd));
    assert(!btset_int_all_of(&a, is_odd));

    btset_int_free(&m);
    btset_int_free(&b);
    btset_int_free(&a);
    return 0;
}
