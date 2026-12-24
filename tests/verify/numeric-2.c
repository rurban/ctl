/* numeric.h in-place scans on vector: adjacent_difference, partial_sum,
   inclusive_scan, exclusive_scan, transform_inclusive_scan,
   transform_exclusive_scan */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include "ctl/vector.h"

static int minus(int *a, int *b)
{
    return *a - *b;
}
static int twice(int *a)
{
    return *a * 2;
}

static void fill(vec_int *v, int x, int y, int z)
{
    v->vector[0] = x;
    v->vector[1] = y;
    v->vector[2] = z;
}

static void expect(vec_int *v, int a, int b, int c)
{
    assert(v->size == 3 && v->vector[0] == a && v->vector[1] == b && v->vector[2] == c);
}

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    const int z = NONDET_INT(5);
    const int init = NONDET_INT(1);
    ASSUME(x > -8 && x < 8 && y > -8 && y < 8 && z > -8 && z < 8 && init > -8 && init < 8);
    vec_int v = vec_int_init();
    vec_int_push_back(&v, x);
    vec_int_push_back(&v, y);
    vec_int_push_back(&v, z);

    vec_int_adjacent_difference(&v, NULL);
    expect(&v, x, y - x, z - y);
    fill(&v, x, y, z);
    vec_int_adjacent_difference(&v, minus);
    expect(&v, x, y - x, z - y);

    fill(&v, x, y, z);
    vec_int_partial_sum(&v, NULL);
    expect(&v, x, x + y, x + y + z);
    fill(&v, x, y, z);
    vec_int_partial_sum(&v, minus);
    expect(&v, x, x - y, x - y - z);
    fill(&v, x, y, z);
    vec_int_inclusive_scan(&v, NULL);
    expect(&v, x, x + y, x + y + z);

    fill(&v, x, y, z);
    vec_int_exclusive_scan(&v, init, NULL);
    expect(&v, init, init + x, init + x + y);
    fill(&v, x, y, z);
    vec_int_exclusive_scan(&v, init, minus);
    expect(&v, init, init - x, init - x - y);

    fill(&v, x, y, z);
    vec_int_transform_inclusive_scan(&v, NULL, twice);
    expect(&v, 2 * x, 2 * x + 2 * y, 2 * x + 2 * y + 2 * z);
    fill(&v, x, y, z);
    vec_int_transform_exclusive_scan(&v, init, NULL, twice);
    expect(&v, init, init + 2 * x, init + 2 * x + 2 * y);

    // range variant: only the last two elements
    fill(&v, x, y, z);
    vec_int_it r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    vec_int_partial_sum_range(&r, NULL);
    expect(&v, x, y, y + z);

    vec_int_iota(&v, init);
    expect(&v, init, init + 1, init + 2);
    vec_int_free(&v);
    return 0;
}
