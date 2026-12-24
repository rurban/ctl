/* numeric.h on vector subranges: inclusive_scan_range, exclusive_scan_range,
   transform_inclusive_scan_range, transform_exclusive_scan_range */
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
    vec_int_inclusive_scan_range(&r, NULL);
    assert(v.vector[0] == x && v.vector[1] == y && v.vector[2] == y + z);
    vec_int_exclusive_scan_range(&r, init, NULL); // init, init+y
    assert(v.vector[0] == x && v.vector[1] == init && v.vector[2] == init + y);
    vec_int_transform_inclusive_scan_range(&r, NULL, twice); // 2init, 2init+2init+2y
    assert(v.vector[0] == x && v.vector[1] == 2 * init && v.vector[2] == 4 * init + 2 * y);
    vec_int_it all = vec_int_begin(&v);
    vec_int_transform_exclusive_scan_range(&all, init, NULL, twice);
    assert(v.vector[0] == init && v.vector[1] == init + 2 * x && v.vector[2] == init + 2 * x + 4 * init);
    vec_int_free(&v);
    return 0;
}
