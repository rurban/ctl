/* make tests/verify/set-1 */
#ifdef DEBUG
#include <stdio.h>
#endif
#include "verify.h"

#define POD
#define T int
//#define INCLUDE_ALGORITHM
#include "ctl/set.h"

int main(void)
{
    set_int a = set_int_init(NULL);
    int found;
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(2);
    ASSUME(a1 >= 0 && a1 < 8 && a2 >= 0 && a2 < 8);
    set_int_insert(&a, a1);
    set_int_insert_found(&a, a2, &found);
    assert(a.size == (found ? 1U : 2U));
    set_int_erase(&a, a2);
    assert(a.size == (found ? 0U : 1U));
    set_int_insert(&a, 3);
    set_int_insert(&a, 4);

    foreach(set_int, &a, it)
        LOG("%d\n", *it.ref);
    // a1 was erased with a2 when they were equal, unless re-inserted as 3 or 4
    const bool has_a1 = !found || a1 == 3 || a1 == 4;
    assert(set_int_count(&a, a1) == (has_a1 ? 1 : 0));
    set_int_it pos = set_int_begin(&a);
    assert(set_int_find_range(&pos, a1) == has_a1);
    if (has_a1)
    {
        set_int_erase_it(&pos);
        assert(set_int_count(&a, a1) == 0);
    }
    set_int_free(&a);
}
