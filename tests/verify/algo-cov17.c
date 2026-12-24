/* algorithm.h all_of, any_of, count_if, binary_search, search on vector
   (no sort: the input is built sorted) */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/vector.h"

static int is_neg(int *v)
{
    return *v < 0;
}

int main(void)
{
    const int x = NONDET_INT(-1);
    const int y = NONDET_INT(2);
    const int z = NONDET_INT(5);
    ASSUME(x > -8 && x < y && y < z && z < 8);
    vec_int v = vec_int_init();
    vec_int_push_back(&v, x);
    vec_int_push_back(&v, y);
    vec_int_push_back(&v, z);
    const size_t neg = (size_t)((x < 0) + (y < 0) + (z < 0));
    assert(vec_int_count_if(&v, is_neg) == neg);
    assert(vec_int_any_of(&v, is_neg) == (neg > 0));
    assert(vec_int_all_of(&v, is_neg) == (neg == 3));
    assert(vec_int_binary_search(&v, y));
    assert(!vec_int_binary_search(&v, z + 1));
    // search for the subsequence [y z]
    vec_int s = vec_int_init();
    vec_int_push_back(&s, y);
    vec_int_push_back(&s, z);
    vec_int_it r = vec_int_begin(&s);
    vec_int_it f = vec_int_search(&v, &r);
    assert(!vec_int_it_done(&f) && f.ref == &v.vector[1]);
    vec_int_free(&s);
    vec_int_free(&v);
    return 0;
}
