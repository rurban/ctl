/* algorithm.h comparing on vec: mismatch, lexicographical_compare, find_first_of_range */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/vector.h"

int main(void)
{
    const int x = NONDET_INT(1);
    const int y = NONDET_INT(3);
    const int z = NONDET_INT(3);
    ASSUME(x >= 0 && x < 4 && y >= 0 && y < 4 && z >= 0 && z < 4);
    vec_int v = vec_int_init();
    vec_int_push_back(&v, x);
    vec_int_push_back(&v, y);
    vec_int w = vec_int_init();
    vec_int_push_back(&w, x);
    vec_int_push_back(&w, z);

    vec_int_it r1 = vec_int_begin(&v);
    vec_int_it r2 = vec_int_begin(&w);
    assert(vec_int_mismatch(&r1, &r2) == (y != z));
    if (y != z)
        assert(r1.ref == &v.vector[1] && r2.ref == &w.vector[1]);
    r1 = vec_int_begin(&v);
    r2 = vec_int_begin(&w);
    assert(vec_int_lexicographical_compare(&r1, &r2) == (y < z));

    r1 = vec_int_begin(&v);
    vec_int_it_advance(&r1, 1);
    r2 = vec_int_begin(&w);
    assert(vec_int_find_first_of_range(&r1, &r2) == (y == x || y == z));
    if (y == x || y == z)
        assert(r1.ref == &v.vector[1]);
    else
        assert(vec_int_it_done(&r1));
    vec_int_free(&v);
    vec_int_free(&w);
    return 0;
}
