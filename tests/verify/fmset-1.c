/* flat_multiset: keeps duplicates sorted, count, erase removes all */
#include "verify.h"

#define POD
#define T int
#include "ctl/flat_multiset.h"

int main(void)
{
    const int a1 = NONDET_INT(2);
    const int a2 = NONDET_INT(1);
    const int a3 = NONDET_INT(2);
    fmset_int s = fmset_int_init(NULL);
    fmset_int_insert(&s, a1);
    fmset_int_insert(&s, a2);
    fmset_int_insert(&s, a3);
    fmset_int_insert(&s, a1);
    assert(s.size == 4);
    for (size_t i = 1; i < s.size; i++)
        assert(s.vector[i - 1] <= s.vector[i]);
    const size_t n1 = fmset_int_count(&s, a1);
    assert(n1 == 2u + (a3 == a1) + (a2 == a1));
    assert(fmset_int_erase(&s, a1) == n1);
    assert(s.size == 4 - n1 && !fmset_int_contains(&s, a1));
    fmset_int_free(&s);
    return 0;
}
