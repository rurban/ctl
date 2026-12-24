/* set: insert_generic, insert_range, erase_generic */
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

    set_int_it r1, r2;
    set_int c = set_int_init(NULL);
    r2 = set_int_begin(&b);
    set_int_insert_generic(&c, &r2);
    assert((int)c.size == bsize);
    r1 = set_int_begin(&a);
    set_int_insert_range(&c, &r1);
    assert((int)c.size == 2 + bsize - shared);
    r2 = set_int_begin(&b);
    set_int_erase_generic(&c, &r2);
    assert((int)c.size == 2 - shared && !set_int_contains(&c, 3));
    set_int_free(&c);
    set_int_free(&a);
    set_int_free(&b);
    return 0;
}
