/* inplace_vector: try_push_back on full, insert, erase, sort */
#include "verify.h"

#define POD
#define N 4
#define T int
#include "ctl/inplace_vector.h"

int main(void)
{
    const int a1 = NONDET_INT(4);
    const int a2 = NONDET_INT(2);
    const int a3 = NONDET_INT(3);
    const int a4 = NONDET_INT(1);
    inplace_vec4_int a = inplace_vec4_int_init();
    assert(inplace_vec4_int_try_push_back(&a, a1));
    assert(inplace_vec4_int_try_push_back(&a, a2));
    assert(inplace_vec4_int_try_push_back(&a, a3));
    assert(inplace_vec4_int_try_push_back(&a, a4));
    assert(inplace_vec4_int_try_push_back(&a, 5) == NULL);
    assert(a.size == 4 && inplace_vec4_int_capacity(&a) == 4);
    inplace_vec4_int_erase_index(&a, 0);
    assert(*inplace_vec4_int_front(&a) == a2);
    inplace_vec4_int_sort(&a);
    for (size_t i = 1; i < a.size; i++)
        assert(*inplace_vec4_int_at(&a, i - 1) <= *inplace_vec4_int_at(&a, i));
    inplace_vec4_int_free(&a);
    return 0;
}
