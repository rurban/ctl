/* algorithm.h copying/generating on vec: inserter, copy_range, copy_if, copy_if_range, generate, generate_n, generate_range, generate_n_range */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/vector.h"

static int is_neg(int *v)
{
    return *v < 0;
}
static int g;
static int gen(void)
{
    return g++;
}

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    ASSUME(x > -4 && x < 4 && y > -4 && y < 4);
    vec_int v = vec_int_init();
    vec_int_inserter(&v, x);
    vec_int_inserter(&v, y);
    assert(v.size == 2 && v.vector[0] == x && v.vector[1] == y);

    vec_int out = vec_int_init();
    vec_int_it r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    assert(vec_int_copy_range(&r, &out) == &out);
    assert(out.size == 1 && out.vector[0] == y);
    vec_int_free(&out);

    out = vec_int_copy_if(&v, is_neg);
    assert(out.size == (size_t)((x < 0) + (y < 0)));
    if (x < 0)
        assert(out.vector[0] == x);
    else if (y < 0)
        assert(out.vector[0] == y);
    vec_int_free(&out);
    r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    out = vec_int_copy_if_range(&r, is_neg);
    assert(out.size == (size_t)(y < 0));
    vec_int_free(&out);

    g = x;
    vec_int_generate(&v, gen);
    assert(v.vector[0] == x && v.vector[1] == x + 1);
    g = y;
    vec_int_generate_n(&v, 1, gen);
    assert(v.vector[0] == y && v.vector[1] == x + 1);
    r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    g = 7;
    vec_int_generate_range(&r, gen);
    assert(v.vector[0] == y && v.vector[1] == 7);
    r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    g = x;
    vec_int_generate_n_range(&r, 1, gen);
    assert(v.vector[0] == y && v.vector[1] == x);
    vec_int_free(&v);
    return 0;
}
