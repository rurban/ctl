/* numeric.h on vector subranges: iota_range, reduce_range, transform_reduce_range,
   inner_product_range, adjacent_difference_range */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include "ctl/vector.h"

static int twice(int *a)
{
    return *a * 2;
}
static int mult(int *a, int *b)
{
    return *a * *b;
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
    vec_int_it r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1); // y z
    assert(vec_int_reduce_range(&r, init, NULL) == init + y + z);
    assert(vec_int_transform_reduce_range(&r, init, NULL, twice) == init + 2 * y + 2 * z);
    assert(vec_int_transform_reduce_range(&r, init, mult, twice) == init * 2 * y * 2 * z);
    vec_int_it r2 = vec_int_begin(&v); // shorter range bounds: y*x + z*y
    assert(vec_int_inner_product_range(&r, &r2, init, NULL, NULL) == init + y * x + z * y);
    vec_int_adjacent_difference_range(&r, NULL); // x y z-y
    assert(v.vector[0] == x && v.vector[1] == y && v.vector[2] == z - y);
    vec_int_it_advance_end(&r, -1); // y only
    vec_int_iota_range(&r, init);
    assert(v.vector[0] == x && v.vector[1] == init && v.vector[2] == z - y);
    vec_int_it all = vec_int_begin(&v);
    vec_int_iota_range(&all, init);
    assert(v.vector[0] == init && v.vector[1] == init + 1 && v.vector[2] == init + 2);
    vec_int_free(&v);
    return 0;
}
