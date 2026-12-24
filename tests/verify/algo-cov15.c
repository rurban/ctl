/* algorithm.h sorted set op on vec: includes, includes_range */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/vector.h"

int main(void)
{
    const int a = 1;
    const int b = 3;
    const int c = NONDET_INT(3);
    ASSUME(c >= 0 && c < 5);
    vec_int v = vec_int_init();
    vec_int_push_back(&v, a);
    vec_int_push_back(&v, b);
    vec_int w = vec_int_init();
    vec_int_push_back(&w, c);
    const int hasc = c == a || c == b;
    vec_int_it r1 = vec_int_begin(&v), r2 = vec_int_begin(&w);
    (void)hasc; (void)r1; (void)r2;
    assert(vec_int_includes(&v, &w) == hasc);
    r1 = vec_int_begin(&v);
    vec_int_it_advance(&r1, 1);
    r2 = vec_int_begin(&w);
    assert(vec_int_includes_range(&r1, &r2) == (c == b));
    vec_int_free(&v);
    vec_int_free(&w);
    return 0;
}
