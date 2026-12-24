/* algorithm.h transform/reorder on vec: transform, transform_it, transform_range, transform_it_range, reverse_range, shuffle, shuffle_range */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/vector.h"

static int twice(int *a)
{
    return *a * 2;
}
static int add(int *a, int *b)
{
    return *a + *b;
}

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    const int z = NONDET_INT(1);
    ASSUME(x > -4 && x < 4 && y > -4 && y < 4 && z > -4 && z < 4);
    vec_int v = vec_int_init();
    vec_int_push_back(&v, x);
    vec_int_push_back(&v, y);

    vec_int t = vec_int_transform(&v, twice);
    assert(t.size == 2 && t.vector[0] == 2 * x && t.vector[1] == 2 * y);
    vec_int_it pos = vec_int_begin(&t);
    vec_int u = vec_int_transform_it(&v, &pos, add);
    assert(u.size == 2 && u.vector[0] == 3 * x && u.vector[1] == 3 * y);

    vec_int_it r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    vec_int_it d = vec_int_transform_range(&r, vec_int_begin(&u), twice);
    assert(d.ref == &u.vector[1] && u.vector[0] == 2 * y && u.vector[1] == 3 * y);
    r = vec_int_begin(&v);
    pos = vec_int_begin(&t);
    d = vec_int_transform_it_range(&r, &pos, vec_int_begin(&u), add);
    assert(vec_int_it_done(&d) && u.vector[0] == 3 * x && u.vector[1] == 3 * y);
    vec_int_free(&t);
    vec_int_free(&u);

    vec_int_push_back(&v, z);
    r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    vec_int_reverse_range(&r);
    assert(v.vector[0] == x && v.vector[1] == z && v.vector[2] == y);
    vec_int_shuffle(&v);
    assert(v.size == 3 && v.vector[0] + v.vector[1] + v.vector[2] == x + y + z);
    int a = v.vector[0], b = v.vector[1], c = v.vector[2];
    r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    vec_int_shuffle_range(&r);
    assert(v.vector[0] == a);
    assert((v.vector[1] == b && v.vector[2] == c) || (v.vector[1] == c && v.vector[2] == b));
    vec_int_free(&v);
    return 0;
}
