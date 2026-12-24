/* vector: capacity, reserve, fit, shrink_to_fit, data, front, end, set, wipe, resize, clear */
#include "verify.h"

#define POD
#define T int
#include "ctl/vector.h"

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    const int z = NONDET_INT(5);
    ASSUME(x > -8 && x < 8 && y > -8 && y < 8 && z > -8 && z < 8);
    vec_int v = vec_int_init();
    assert(vec_int_capacity(&v) == 0);
    vec_int_reserve(&v, 4);
    assert(vec_int_capacity(&v) == 4 && v.size == 0);
    vec_int_push_back(&v, x);
    vec_int_push_back(&v, y);
    vec_int_fit(&v, 3);
    assert(vec_int_capacity(&v) == 3 && v.size == 2);
    assert(*vec_int_front(&v) == x);
    assert(vec_int_data(&v)[1] == y);
    vec_int_set(&v, 1, z);
    assert(v.vector[1] == z);
    vec_int_it e = vec_int_end(&v);
    assert(vec_int_it_done(&e) && vec_int_it_index(&e) == 2);
    vec_int_resize(&v, 4, y);
    assert(v.size == 4 && v.vector[0] == x && v.vector[1] == z && v.vector[2] == y && v.vector[3] == y);
    vec_int_wipe(&v, 2);
    assert(v.size == 2 && v.vector[1] == z);
    vec_int_resize(&v, 1, 0);
    assert(v.size == 1 && v.vector[0] == x);
    vec_int_shrink_to_fit(&v);
    assert(vec_int_capacity(&v) == 1 && v.vector[0] == x);
    vec_int_clear(&v);
    assert(v.size == 0 && vec_int_empty(&v));
    vec_int_free(&v);
    return 0;
}
