/* list: merge unique unique_range shuffle verify */
#include "verify.h"

#define USE_INTERNAL_VERIFY
#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/list.h"

int main(void)
{
    const int a1 = NONDET_INT(1);
    ASSUME(a1 >= 0 && a1 <= 3); // b must be sorted for merge
    list_int a = list_int_init();
    list_int b = list_int_init();
    list_int_push_back(&a, 1);
    list_int_push_back(&a, 3);
    list_int_push_back(&b, a1);
    list_int_push_back(&b, 3);
    list_int_merge(&a, &b);
    assert(a.size == 4 && b.size == 0);
    for (list_int_node *n = a.head; n->next; n = n->next)
        assert(n->value <= n->next->value);
    list_int_verify(&a);
    // unique: 1 1 1 2
    list_int_clear(&a);
    list_int_push_back(&a, 1);
    list_int_push_back(&a, 1);
    list_int_push_back(&a, 1);
    list_int_push_back(&a, 2);
    list_int_unique(&a);
    assert(a.size == 2 && *list_int_front(&a) == 1 && *list_int_back(&a) == 2);
    // unique_range: 5 5 5 a1
    list_int_push_back(&b, 5);
    list_int_push_back(&b, 5);
    list_int_push_back(&b, 5);
    list_int_push_back(&b, a1);
    list_int_it r = list_int_begin(&b);
    list_int_unique_range(&r);
    assert(b.size == 2 && *list_int_front(&b) == 5 && *list_int_back(&b) == a1);
    // shuffle keeps the elements
    list_int_shuffle(&a);
    assert(a.size == 2 && list_int_count(&a, 1) == 1 && list_int_count(&a, 2) == 1);
    list_int_verify(&a);
    list_int_free(&a);
    list_int_free(&b);
}
