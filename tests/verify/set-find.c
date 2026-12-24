/* make tests/verify/set-find */
//#define USE_INTERNAL_VERIFY
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/set.h"

int main(void)
{
    set_int a = set_int_init(NULL);
    set_int_insert(&a, 0);
    set_int_insert(&a, 1);
    assert(a.size == 2);
    assert(set_int_count(&a, -1) == 0);
    assert(set_int_count(&a, 0) == 1);
    assert(set_int_count(&a, 1) == 1);
    assert(set_int_count(&a, 2) == 0);
    set_int_free(&a);
}

/* See tests/verify/set-find.cbmc* */
