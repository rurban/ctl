/* flat_set: sorted unique inserts, lower_bound, erase */
#include "verify.h"

#define POD
#define T int
#include "ctl/flat_set.h"

int main(void)
{
    const int a1 = NONDET_INT(3);
    const int a2 = NONDET_INT(1);
    const int a3 = NONDET_INT(2);
    fset_int s = fset_int_init(NULL);
    fset_int_insert(&s, a1);
    fset_int_insert(&s, a2);
    fset_int_insert(&s, a3);
    fset_int_insert(&s, a1);
    assert(s.size >= 1 && s.size <= 3);
    for (size_t i = 1; i < s.size; i++)
        assert(s.vector[i - 1] < s.vector[i]);
    assert(fset_int_contains(&s, a2));
    fset_int_it lb = fset_int_lower_bound(&s, a2);
    assert(*lb.ref == a2);
    fset_int_erase(&s, a2);
    assert(!fset_int_contains(&s, a2));
    fset_int_free(&s);
    return 0;
}
