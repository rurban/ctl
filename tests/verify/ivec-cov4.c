/* inplace_vector: insert_count before a nondet position, clamped to N */
#include "verify.h"

#define POD
#define N 4
#define T int
#include "ctl/inplace_vector.h"

int main(void)
{
    const int x = NONDET_INT(7);
    const unsigned at = NONDET_UINT(1);
    const unsigned cnt = NONDET_UINT(2);
    ASSUME(x >= -8 && x <= 8 && at <= 2 && cnt <= 2);
    inplace_vec4_int a = inplace_vec4_int_init();
    inplace_vec4_int_push_back(&a, 10);
    inplace_vec4_int_push_back(&a, 20);
    inplace_vec4_int_it pos = inplace_vec4_int_begin(&a);
    inplace_vec4_int_it_advance(&pos, at);
    inplace_vec4_int_insert_count(&pos, cnt, x);
    assert(a.size == 2 + cnt);
    for (unsigned i = 0; i < cnt; i++)
        assert(a.vector[at + i] == x);
    assert(a.vector[at == 0 ? cnt : 0] == 10);
    assert(a.vector[at == 2 ? 1 : 1 + cnt] == 20);
    inplace_vec4_int_free(&a);
    return 0;
}
