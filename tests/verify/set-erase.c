/* make tests/verify/set-erase */
//#define USE_INTERNAL_VERIFY
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/set.h"

void check(set_int *a)
{
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(2);
    const int a3 = NONDET_INT(3);
    ASSUME(a1 != 0 && a2 != 0 && a3 != 0 && a1 != a2 && a1 != a3 && a2 != a3);
    set_int_insert(a, a1);
    set_int_insert(a, 0);
    set_int_insert(a, a2);
    assert(a->size == 3);
    set_int_erase(a, a1);
    assert(a->size == 2);
    assert(set_int_count(a, 0) == 1);
    assert(set_int_count(a, a1) == 0);
    assert(set_int_count(a, a2) == 1);
    assert(set_int_count(a, a3) == 0);
    set_int_free(a);
}

int main(void)
{
    set_int a = set_int_init(_set_int__default_integral_compare);
    check(&a);
    a = set_int_init(_set_int__default_integral_compare3);
    check(&a);
}
