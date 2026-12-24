/* vector sort of 3 values: ascending and a permutation of the input */
#include "verify.h"

#define POD
#define T int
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
    vec_int_sort(&v);
    assert(v.size == 3);
    assert(v.vector[0] <= v.vector[1] && v.vector[1] <= v.vector[2]);
    assert(v.vector[0] + v.vector[1] + v.vector[2] == a1 + a2 + a3);
    assert(v.vector[0] == a1 || v.vector[0] == a2 || v.vector[0] == a3);
    assert(v.vector[2] == a1 || v.vector[2] == a2 || v.vector[2] == a3);
    vec_int_free(&v);
    return 0;
}
