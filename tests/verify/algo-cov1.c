/* algorithm.h predicates on vec: find_if, find_if_not, none_of, find_if_range, find_if_not_range, all_of_range, any_of_range, none_of_range, count_if_range, count_range */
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
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    ASSUME(x > -4 && x < 4 && y > -4 && y < 4);
    vec_int v = vec_int_init();
    vec_int_push_back(&v, x);
    vec_int_push_back(&v, y);
    const int nx = x < 0, ny = y < 0;

    vec_int_it f = vec_int_find_if(&v, is_neg);
    if (nx)
        assert(f.ref == &v.vector[0]);
    else if (ny)
        assert(f.ref == &v.vector[1]);
    else
        assert(vec_int_it_done(&f));
    f = vec_int_find_if_not(&v, is_neg);
    if (!nx)
        assert(f.ref == &v.vector[0]);
    else if (!ny)
        assert(f.ref == &v.vector[1]);
    else
        assert(vec_int_it_done(&f));
    assert(vec_int_none_of(&v, is_neg) == (!nx && !ny));

    /* ranges over the 2nd element only */
    vec_int_it r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    vec_int_it r2 = r;
    f = vec_int_find_if_range(&r2, is_neg);
    assert(ny ? f.ref == &v.vector[1] : vec_int_it_done(&f));
    r2 = r;
    f = vec_int_find_if_not_range(&r2, is_neg);
    assert(!ny ? f.ref == &v.vector[1] : vec_int_it_done(&f));
    r2 = r;
    assert(vec_int_all_of_range(&r2, is_neg) == ny);
    r2 = r;
    assert(vec_int_any_of_range(&r2, is_neg) == ny);
    r2 = r;
    assert(vec_int_none_of_range(&r2, is_neg) == !ny);
    r2 = vec_int_begin(&v);
    assert(vec_int_count_if_range(&r2, is_neg) == (size_t)(nx + ny));
    r2 = vec_int_begin(&v);
    assert(vec_int_count_range(&r2, x) == (size_t)(1 + (x == y)));
    vec_int_free(&v);
    return 0;
}
