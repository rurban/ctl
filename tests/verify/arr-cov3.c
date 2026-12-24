/* array: intersection_range difference_range symmetric_difference_range */
#include "verify.h"

#define POD
#define T int
#define N 4
#include "ctl/array.h"

int main(void)
{
    const int k = NONDET_INT(1);
    ASSUME(k >= -8 && k <= 8);
    arr4_int a = arr4_int_init();
    arr4_int b = arr4_int_init();
    for (int i = 0; i < 4; i++)
    {
        a.vector[i] = k + i;
        b.vector[i] = k + 2 + i;
    }
    arr4_int_it r1 = arr4_int_begin(&a), r2 = arr4_int_begin(&b);
    arr4_int_it it = arr4_int_intersection_range(&r1, &r2);
    assert(arr4_int_it_distance_range(&it) == 2);
    assert(it.ref[0] == k + 2 && it.ref[1] == k + 3);
    arr4_int_free(it.container);
    free(it.container);
    r1 = arr4_int_begin(&a); r2 = arr4_int_begin(&b);
    it = arr4_int_difference_range(&r1, &r2);
    assert(arr4_int_it_distance_range(&it) == 2);
    assert(it.ref[0] == k && it.ref[1] == k + 1);
    arr4_int_free(it.container);
    free(it.container);
    r1 = arr4_int_begin(&a); r2 = arr4_int_begin(&b);
    it = arr4_int_symmetric_difference_range(&r1, &r2);
    assert(arr4_int_it_distance_range(&it) == 4);
    assert(it.ref[0] == k && it.ref[1] == k + 1 && it.ref[2] == k + 4 && it.ref[3] == k + 5);
    arr4_int_free(it.container);
    free(it.container);
    arr4_int_free(&a);
    arr4_int_free(&b);
    return 0;
}
