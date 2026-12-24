/* vector with algorithm.h find and numeric iota on unsorted values
   (sort: vec-sort; binary_search, count_if, all_of, any_of: algo-cov17) */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include "ctl/vector.h"

int main(void)
{
    const int a1 = NONDET_INT(3);
    const int a2 = NONDET_INT(-1);
    const int a3 = NONDET_INT(2);
    ASSUME(a1 > -8 && a1 < 8 && a2 > -8 && a2 < 8 && a3 > -8 && a3 < 8);
    vec_int v = vec_int_init();
    vec_int_push_back(&v, a1);
    vec_int_push_back(&v, a2);
    vec_int_push_back(&v, a3);
    vec_int_it f = vec_int_find(&v, a3);
    assert(!vec_int_it_done(&f) && *f.ref == a3);
    assert(f.ref == &v.vector[a1 == a3 ? 0 : a2 == a3 ? 1 : 2]);
    vec_int_iota(&v, a1);
    for (size_t i = 0; i < v.size; i++)
        assert(v.vector[i] == a1 + (int)i);
    vec_int_free(&v);
    return 0;
}
