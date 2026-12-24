/* make tests/verify/uset-1 */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/unordered_set.h"

int main(void)
{
    uset_int a = uset_int_init(NULL, NULL);
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(2);
    const int a3 = NONDET_INT(3);
    ASSUME(a1 != a2 && a2 != a3 && a1 != a3);
    ASSUME(a1 >= 0 && a1 < 8 && a2 >= 0 && a2 < 8 && a3 >= 0 && a3 < 8);
    uset_int_insert(&a, a1);
    uset_int_insert(&a, a2);
    uset_int_insert(&a, a3);
    assert(a.size == 3);
    uset_int_erase(&a, a2);
    assert(a.size == 2);
    assert(!uset_int_contains(&a, a2));
    assert(uset_int_contains(&a, a3));
    uset_int_insert(&a, a2);
    uset_int_erase(&a, a3);
    assert(uset_int_count(&a, a1) == 1);
    assert(uset_int_count(&a, a2) == 1);
    assert(uset_int_count(&a, a3) == 0);
    uset_int_free(&a);
}
