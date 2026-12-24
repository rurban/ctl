/* algorithm.h sorted set op on vec: symmetric_difference_range */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/vector.h"

int main(void)
{
    const int a = 1;
    const int b = 3;
    const int c = NONDET_BOOL(true) ? 3 : 2; /* in v or not */
    vec_int v = vec_int_init();
    vec_int_push_back(&v, a);
    vec_int_push_back(&v, b);
    vec_int w = vec_int_init();
    vec_int_push_back(&w, c);
    const int hasc = c == a || c == b;
    vec_int u;
    vec_int_it r1 = vec_int_begin(&v), r2 = vec_int_begin(&w);
    (void)hasc; (void)r1; (void)r2;
       r1 = vec_int_begin(&v);
    vec_int_it_advance(&r1, 1);
    r2 = vec_int_begin(&w);
    u = vec_int_symmetric_difference_range(&r1, &r2);
    assert(u.size == (size_t)(c == b ? 0 : 2));
    if (c != b)
        assert(u.vector[0] == (c < b ? c : b) && u.vector[1] == (c < b ? b : c));
    vec_int_free(&u);
    vec_int_free(&v);
    vec_int_free(&w);
    return 0;
}
