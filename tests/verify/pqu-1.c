/* make tests/verify/pqu-1 */
#ifdef DEBUG
#include <stdio.h>
#endif
#include "verify.h"

#define POD
#define T int
#include "ctl/priority_queue.h"

int main(void)
{
    pqu_int a = pqu_int_init(NULL);
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(2);
    const int a3 = NONDET_INT(3);
    const int a4 = NONDET_INT(4);
    // the heap layout below depends only on the order of the values
    ASSUME(0 < a1 && a1 < a2 && a2 < a3 && a3 < a4);
    pqu_int_push(&a, a3);
    pqu_int_push(&a, 0);
    pqu_int_push(&a, a1);
    pqu_int_push(&a, a2);
    pqu_int_push(&a, a4);
    pqu_int_pop(&a);
    assert(a.size == 4);
    for (int i = 0; i < 4; i++)
        LOG("pqu[%d]: %d\n", i, a.vector[i]);
    assert(a.vector[0] == a3);
    assert(a.vector[1] == a2);
    assert(a.vector[2] == a1);
    assert(a.vector[3] == 0);
    pqu_int_free(&a);
}
