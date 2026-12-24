/* list: erase_range erase_node erase_if remove_if insert_range insert_generic assign_generic erase_generic */
#include "verify.h"

#define POD
#define T int
#include "ctl/list.h"

static int is_neg(int *v) { return *v < 0; }

int main(void)
{
    const int a1 = NONDET_INT(1);
    ASSUME(a1 >= -8 && a1 <= 8 && a1 != 4);
    list_int a = list_int_init();
    list_int_push_back(&a, 1);
    list_int_push_back(&a, a1);
    list_int_push_back(&a, 3);
    list_int_push_back(&a, 4);
    // erase [1,3) => 1 4
    list_int_it r = list_int_begin(&a);
    list_int_it r2 = list_int_begin(&a);
    list_int_it_advance(&r, 1);
    list_int_it_advance(&r2, 3);
    list_int_it_range(&r, &r2);
    list_int_erase_range(&r);
    assert(a.size == 2 && *list_int_front(&a) == 1 && *list_int_back(&a) == 4);
    list_int_erase_node(&a, a.head);
    assert(a.size == 1 && *list_int_front(&a) == 4);
    list_int b = list_int_init();
    list_int_push_back(&b, -1);
    list_int_push_back(&b, a1);
    // insert_range b before 4 => -1 a1 4
    list_int_it it = list_int_begin(&a);
    list_int_it rb = list_int_begin(&b);
    list_int_insert_range(&it, &rb);
    assert(a.size == 3 && *list_int_front(&a) == -1 && a.head->next->value == a1 && *list_int_back(&a) == 4);
    // insert_generic b at end => -1 a1 4 -1 a1
    it = list_int_end(&a);
    rb = list_int_begin(&b);
    list_int_insert_generic(&it, &rb);
    assert(a.size == 5 && *list_int_back(&a) == a1 && a.tail->prev->value == -1);
    size_t neg = 2 + 2 * (a1 < 0);
    assert(list_int_remove_if(&a, is_neg) == neg && a.size == 5 - neg);
    list_int_push_front(&a, -3);
    assert(list_int_erase_if(&a, is_neg) == 1 && a.size == 5 - neg);
    // erase_generic: remove all values of b (-1, a1) => only 4 left
    rb = list_int_begin(&b);
    list_int_erase_generic(&a, &rb);
    assert(a.size == 1 && *list_int_front(&a) == 4);
    // assign_generic: a = b
    rb = list_int_begin(&b);
    list_int_assign_generic(&a, &rb);
    assert(a.size == 2 && *list_int_front(&a) == -1 && *list_int_back(&a) == a1);
    list_int_free(&a);
    list_int_free(&b);
}
