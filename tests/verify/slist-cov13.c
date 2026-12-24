/* forward_list: transform_it (result[i] = binop(self[i], pos[i]) while
   both have elements) */
#include "verify.h"

#define POD
#define T int
#include "ctl/forward_list.h"

static int add(int *a, int *b) { return *a + *b; }

int main(void)
{
    const int x = NONDET_INT(1);
    const int y = NONDET_INT(2);
    const int z = NONDET_INT(3);
    ASSUME(x > -100 && x < 100 && y > -100 && y < 100 && z > -100 && z < 100);
    slist_int a = slist_int_init();
    slist_int_push_front(&a, y);
    slist_int_push_front(&a, x); // a = x y
    slist_int b = slist_int_init();
    slist_int_push_front(&b, z);
    slist_int_push_front(&b, y);
    slist_int_push_front(&b, x); // b = x y z
    slist_int_it pos = slist_int_begin(&b);
    slist_int r = slist_int_transform_it(&a, &pos, add); // stops at a's end
    slist_int_it it = slist_int_begin(&r);
    assert(*it.ref == x + x);
    slist_int_it_next(&it);
    assert(*it.ref == y + y);
    slist_int_it_next(&it);
    assert(slist_int_it_done(&it));
    pos = slist_int_begin(&a);
    slist_int r2 = slist_int_transform_it(&b, &pos, add); // stops at pos end
    it = slist_int_begin(&r2);
    assert(*it.ref == x + x);
    slist_int_it_next(&it);
    assert(*it.ref == y + y);
    slist_int_it_next(&it);
    assert(slist_int_it_done(&it));
    slist_int_free(&r2);
    slist_int_free(&r);
    slist_int_free(&b);
    slist_int_free(&a);
    return 0;
}
