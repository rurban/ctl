/* algorithm.h sorted set op on vec: union */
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
    u = vec_int_union(&v, &w);
    assert(u.size == (size_t)(3 - hasc));
    for (size_t i = 1; i < u.size; i++)
        assert(u.vector[i - 1] < u.vector[i]);
    vec_int_free(&u);
    vec_int_free(&v);
    vec_int_free(&w);
    return 0;
}
