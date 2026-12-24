/* set: difference, symmetric_difference */
#include "verify.h"

#define POD
#define T int
#include "ctl/set.h"

int main(void)
{
    const int a1 = NONDET_INT(2);
    ASSUME(a1 >= 0 && a1 < 4);
    set_int a = set_int_init(NULL);
    set_int b = set_int_init(NULL);
    set_int_insert(&a, 1);
    set_int_insert(&a, 3);
    set_int_insert(&b, a1);
    set_int_insert(&b, 3);
    const int shared = 1 + (a1 == 1); // |a & b|
    const int bsize = 2 - (a1 == 3);

    set_int d = set_int_difference(&a, &b);
    assert((int)d.size == 2 - shared && !set_int_contains(&d, 3));
    set_int s = set_int_symmetric_difference(&a, &b);
    assert((int)s.size == 2 + bsize - 2 * shared);
    set_int_free(&d);
    set_int_free(&s);

    set_int_free(&a);
    set_int_free(&b);
    return 0;
}
