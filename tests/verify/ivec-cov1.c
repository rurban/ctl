/* inplace_vector: size empty data get set begin end find push_back emplace_back pop_back wipe clear max_size reserve shrink_to_fit free */
#include "verify.h"

#define POD
#define N 4
#define T int
#include "ctl/inplace_vector.h"

int main(void)
{
    int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    ASSUME(x >= -8 && x <= 8 && y >= -8 && y <= 8 && x != y);
    inplace_vec4_int a = inplace_vec4_int_init();
    assert(inplace_vec4_int_empty(&a) && inplace_vec4_int_size(&a) == 0);
    assert(inplace_vec4_int_max_size() == 4);
    inplace_vec4_int_reserve(&a, 4);
    inplace_vec4_int_push_back(&a, x);
    inplace_vec4_int_emplace_back(&a, &x);
    inplace_vec4_int_push_back(&a, y);
    assert(inplace_vec4_int_size(&a) == 3 && !inplace_vec4_int_empty(&a));
    inplace_vec4_int_shrink_to_fit(&a);
    assert(inplace_vec4_int_capacity(&a) == 4);
    assert(inplace_vec4_int_data(&a) == &a.vector[0]);
    assert(inplace_vec4_int_get(&a, 1) == x && inplace_vec4_int_get(&a, 2) == y);
    inplace_vec4_int_set(&a, 1, y + 1);
    assert(a.vector[1] == y + 1);
    inplace_vec4_int_it b = inplace_vec4_int_begin(&a);
    inplace_vec4_int_it e = inplace_vec4_int_end(&a);
    assert(inplace_vec4_int_it_distance(&b, &e) == 3);
    inplace_vec4_int_it f = inplace_vec4_int_find(&a, y);
    assert(f.ref == &a.vector[2]);
    f = inplace_vec4_int_find(&a, 100);
    assert(inplace_vec4_int_it_done(&f));
    inplace_vec4_int_pop_back(&a);
    assert(a.size == 2 && a.vector[2] == 0);
    inplace_vec4_int_push_back(&a, y);
    inplace_vec4_int_wipe(&a, 2);
    assert(a.size == 1 && a.vector[0] == x);
    inplace_vec4_int_clear(&a);
    assert(a.size == 0);
    inplace_vec4_int_push_back(&a, x);
    inplace_vec4_int_free(&a);
    assert(a.size == 0);
    return 0;
}
