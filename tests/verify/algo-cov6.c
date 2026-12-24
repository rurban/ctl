/* algorithm.h searching on vec: adjacent_find, adjacent_find_range, search_n, search_n_range, search_range, find_end, find_end_range, equal_value */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/vector.h"

int main(void)
{
    const int x = NONDET_INT(2);
    const int y = NONDET_INT(2);
    ASSUME(x >= 0 && x < 4 && y >= 0 && y < 4);
    /* v = {x, y, x} */
    vec_int v = vec_int_init();
    vec_int_push_back(&v, x);
    vec_int_push_back(&v, y);
    vec_int_push_back(&v, x);
    const int eq = x == y;

    vec_int_it f = vec_int_adjacent_find(&v);
    assert(eq ? f.ref == &v.vector[0] : vec_int_it_done(&f));
    vec_int_it r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    assert(vec_int_adjacent_find_range(&r) == &r);
    assert(eq ? r.ref == &v.vector[1] : vec_int_it_done(&r));

    f = vec_int_search_n(&v, 2, y);
    assert(eq ? f.ref == &v.vector[0] : vec_int_it_done(&f));
    r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    vec_int_search_n_range(&r, 1, x);
    assert(r.ref == &v.vector[eq ? 1 : 2]);

    /* needle {x} */
    vec_int w = vec_int_init();
    vec_int_push_back(&w, x);
    vec_int_it n = vec_int_begin(&w);
    r = vec_int_begin(&v);
    vec_int_it_advance(&r, 1);
    assert(vec_int_search_range(&r, &n));
    assert(r.ref == &v.vector[eq ? 1 : 2]);
    n = vec_int_begin(&w);
    f = vec_int_find_end(&v, &n);
    assert(f.ref == &v.vector[2]);
    r = vec_int_begin(&v);
    n = vec_int_begin(&w);
    f = vec_int_find_end_range(&r, &n);
    assert(f.ref == &v.vector[2]);

    r = vec_int_begin(&v);
    assert(vec_int_equal_value(&r, x) == eq);
    r = vec_int_begin(&v);
    vec_int_it_advance(&r, 2);
    assert(vec_int_equal_value(&r, x));
    vec_int_free(&w);
    vec_int_free(&v);
    return 0;
}
