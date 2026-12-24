/* set: union_range, intersection_range, find_first_of_range */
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

    set_int_it r1 = set_int_begin(&a);
    set_int_it r2 = set_int_begin(&b);
    set_int u = set_int_union_range(&r1, &r2);
    assert((int)u.size == 2 + bsize - shared);
    set_int_free(&u);
    r1 = set_int_begin(&a);
    r2 = set_int_begin(&b);
    set_int i = set_int_intersection_range(&r1, &r2);
    assert((int)i.size == shared);
    set_int_free(&i);
    r1 = set_int_begin(&a);
    r2 = set_int_begin(&b);
    assert(set_int_find_first_of_range(&r1, &r2));
    assert(*r1.ref == ((a1 == 1) ? 1 : 3));

    set_int_free(&a);
    set_int_free(&b);
    return 0;
}
