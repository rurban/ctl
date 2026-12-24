/* algorithm.h on vec: binary_search_range, lower_bound_range, upper_bound, upper_bound_range, is_sorted, is_sorted_until, unique_range */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/vector.h"

int main(void)
{
    const int x = NONDET_INT(1);
    const int y = NONDET_INT(3);
    ASSUME(x >= 0 && x < 4 && y >= 0 && y < 4);
    vec_int v = vec_int_init();
    vec_int_push_back(&v, x);
    vec_int_push_back(&v, y);

    vec_int_it r = vec_int_begin(&v);
    assert(vec_int_is_sorted(&r) == (x <= y));
    r = vec_int_begin(&v);
    vec_int_it e = vec_int_end(&v);
    vec_int_it *u = vec_int_is_sorted_until(&r, &e);
    assert(x <= y ? vec_int_it_done(u) : u->ref == &v.vector[1]);

    if (x <= y)
    {
        r = vec_int_begin(&v);
        assert(vec_int_binary_search_range(&r, y));
        r = vec_int_begin(&v);
        assert(!vec_int_binary_search_range(&r, 4));
        r = vec_int_begin(&v);
        vec_int_lower_bound_range(&r, x);
        assert(r.ref == &v.vector[0]);
        r = vec_int_begin(&v);
        vec_int_upper_bound_range(&r, x);
        assert(r.ref == &v.vector[x == y ? 2 : 1]);
        vec_int_it b = vec_int_upper_bound(&v, y);
        assert(vec_int_it_done(&b));
    }

    /* {x, x, y} -> {x, y} or {x} */
    vec_int_insert_index(&v, 0, x);
    r = vec_int_begin(&v);
    vec_int_unique_range(&r);
    assert(v.size == (size_t)(x == y ? 1 : 2));
    assert(v.vector[0] == x && v.vector[v.size - 1] == y);
    vec_int_free(&v);
    return 0;
}
