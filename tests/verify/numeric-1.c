/* numeric.h reductions on vector: accumulate and reduce (NULL default + and an
   explicit op), inner_product, transform_reduce */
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
static int mult(int *a, int *b)
{
    return *a * *b;
}
static int twice(int *a)
{
    return *a * 2;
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

    assert(vec_int_accumulate(&v, init, NULL) == init + x + y + z);
    assert(vec_int_accumulate(&v, init, minus) == init - x - y - z);
    assert(vec_int_reduce(&v, init, NULL) == init + x + y + z);
    assert(vec_int_reduce(&v, init, mult) == init * x * y * z);
    vec_int_it r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    assert(vec_int_accumulate_range(&r, init, minus) == init - y - z);

    // default + and *, then explicit ops
    assert(vec_int_inner_product(&v, &v, init, NULL, NULL) == init + x * x + y * y + z * z);
    assert(vec_int_inner_product(&v, &v, init, minus, mult) == init - x * x - y * y - z * z);

    assert(vec_int_transform_reduce(&v, init, NULL, twice) == init + 2 * x + 2 * y + 2 * z);
    assert(vec_int_transform_reduce(&v, init, mult, twice) == init * (2 * x) * (2 * y) * (2 * z));

    // the inputs are unchanged
    assert(v.size == 3 && v.vector[0] == x && v.vector[1] == y && v.vector[2] == z);
    vec_int_free(&v);
    return 0;
}
