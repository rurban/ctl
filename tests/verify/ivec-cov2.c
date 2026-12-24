/* inplace_vector: insert insert_index emplace erase erase_range insert_range resize */
#include "verify.h"

#define POD
#define N 4
#define T int
#include "ctl/inplace_vector.h"

int main(void)
{
    int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    ASSUME(x >= -8 && x <= 8 && y >= -8 && y <= 8);
    inplace_vec4_int a = inplace_vec4_int_init();
    inplace_vec4_int_insert_index(&a, 0, x);      /* x */
    inplace_vec4_int_insert_index(&a, 0, y);      /* y x */
    inplace_vec4_int_it p = inplace_vec4_int_begin(&a);
    inplace_vec4_int_it_next(&p);
    inplace_vec4_int_insert(&p, 7);               /* y 7 x */
    assert(a.size == 3 && a.vector[0] == y && a.vector[1] == 7 && a.vector[2] == x);
    p = inplace_vec4_int_end(&a);
    inplace_vec4_int_emplace(&p, &x);             /* y 7 x x */
    assert(a.size == 4 && a.vector[3] == x);
    p = inplace_vec4_int_begin(&a);
    inplace_vec4_int_erase(&p);                   /* 7 x x */
    assert(a.size == 3 && a.vector[0] == 7 && a.vector[3] == 0);
    p = inplace_vec4_int_begin(&a);
    p.end = &a.vector[2];
    inplace_vec4_int_erase_range(&p);             /* x */
    assert(a.size == 1 && a.vector[0] == x && a.vector[1] == 0);
    inplace_vec4_int b = inplace_vec4_int_init();
    inplace_vec4_int_push_back(&b, y);
    inplace_vec4_int_push_back(&b, 5);
    inplace_vec4_int_it r = inplace_vec4_int_begin(&b);
    p = inplace_vec4_int_begin(&a);
    inplace_vec4_int_insert_range(&p, &r);        /* y 5 x */
    assert(a.size == 3 && a.vector[0] == y && a.vector[1] == 5 && a.vector[2] == x);
    inplace_vec4_int_resize(&a, 4, y);
    assert(a.size == 4 && a.vector[3] == y);
    inplace_vec4_int_resize(&a, 1, 0);
    assert(a.size == 1 && a.vector[0] == y && a.vector[1] == 0);
    inplace_vec4_int_free(&a);
    inplace_vec4_int_free(&b);
    return 0;
}
