/* vector: copy, init_from, swap, assign_range, assign_generic, emplace, emplace_back */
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
    vec_int a = vec_int_init();
    vec_int_emplace_back(&a, (int *)&x);
    vec_int_emplace_back(&a, (int *)&y);
    assert(a.size == 2 && a.vector[0] == x && a.vector[1] == y);
    vec_int_it pos = vec_int_begin(&a);
    vec_int_emplace(&pos, (int *)&z); // z x y
    assert(a.size == 3 && a.vector[0] == z && a.vector[1] == x && a.vector[2] == y);

    vec_int b = vec_int_copy(&a);
    assert(b.size == 3 && b.vector[0] == z && b.vector[1] == x && b.vector[2] == y);
    vec_int c = vec_int_init_from(&a);
    assert(c.size == 0 && c.compare == a.compare);
    // assign_range grows c to x y
    vec_int_assign_range(&c, &a.vector[1], &a.vector[3]);
    assert(c.size == 2 && c.vector[0] == x && c.vector[1] == y);
    // assign_generic shrinks b to x y
    vec_int_it r = vec_int_begin(&c);
    vec_int_assign_generic(&b, &r);
    assert(b.size == 2 && b.vector[0] == x && b.vector[1] == y);
    // assign_generic grows c from a
    vec_int_it ra = vec_int_begin(&a);
    vec_int_assign_generic(&c, &ra);
    assert(c.size == 3 && c.vector[0] == z && c.vector[2] == y);

    vec_int_swap(&a, &b);
    assert(a.size == 2 && a.vector[0] == x && b.size == 3 && b.vector[0] == z);
    vec_int_free(&a);
    vec_int_free(&b);
    vec_int_free(&c);
    return 0;
}
