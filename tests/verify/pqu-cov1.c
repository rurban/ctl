/* priority_queue: emplace, up, down */
#include "verify.h"

#define POD
#define T int
#include "ctl/priority_queue.h"

static int less(int *a, int *b)
{
    return *a < *b;
}

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    const int z = NONDET_INT(5);
    ASSUME(x > -8 && x < 8 && y > -8 && y < 8 && z > -8 && z < 8);
    pqu_int q = pqu_int_init(less);
    pqu_int_emplace(&q, (int *)&x);
    pqu_int_emplace(&q, (int *)&y);
    pqu_int_emplace(&q, (int *)&z);
    int m = x > y ? x : y;
    m = m > z ? m : z;
    assert(q.size == 3 && *pqu_int_top(&q) == m);
    q.vector[0] = -9; // break the root, then sift it down
    int m2 = q.vector[1] > q.vector[2] ? q.vector[1] : q.vector[2];
    pqu_int_down(&q, 0);
    assert(*pqu_int_top(&q) == m2);
    assert(q.vector[1] <= q.vector[0] && q.vector[2] <= q.vector[0]);
    q.vector[2] = 9; // a leaf grows beyond the root, sift it up
    pqu_int_up(&q, 2);
    assert(*pqu_int_top(&q) == 9 && q.vector[1] <= 9 && q.vector[2] <= 9);
    pqu_int_free(&q);
    return 0;
}
