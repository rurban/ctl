/* list: init_from copy clear resize assign assign_range swap emplace emplace_back emplace_front end find insert insert_count remove */
#include "verify.h"

#define POD
#define T int
#include "ctl/list.h"

int main(void)
{
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(2);
    ASSUME(a1 >= -2 && a1 <= 2 && a2 >= -2 && a2 <= 2 && a1 != a2); // distinct from 3 4 5 6 7 9
    list_int a = list_int_init();
    list_int_emplace_back(&a, (int *)&a1);
    list_int_node *n = list_int_emplace_front(&a, (int *)&a2);
    assert(n == a.head && n->value == a2 && *list_int_back(&a) == a1);
    list_int_it e = list_int_end(&a);
    assert(e.node == NULL);
    list_int_it it = list_int_find(&a, a1);
    assert(it.node == a.tail);
    it = list_int_find(&a, 20);
    assert(it.node == NULL);
    // a2 a1 -> emplace before a1: a2 7 a1
    it = list_int_find(&a, a1);
    int v = 7;
    list_int_emplace(&it, &v);
    assert(a.size == 3 && a.head->next->value == 7);
    // insert 9 before head: 9 a2 7 a1
    it = list_int_begin(&a);
    list_int_insert(&it, 9);
    assert(a.size == 4 && *list_int_front(&a) == 9);
    // insert_count 2x 3 before tail: 9 a2 7 3 3 a1
    it = list_int_find(&a, a1);
    list_int_insert_count(&it, 2, 3);
    assert(a.size == 6 && a.tail->prev->value == 3 && a.tail->prev->prev->value == 3);
    assert(list_int_remove(&a, 3) == 2 && a.size == 4);
    list_int b = list_int_init_from(&a);
    assert(b.size == 0 && b.compare == a.compare);
    list_int c = list_int_copy(&a);
    assert(c.size == 4 && *list_int_front(&c) == 9 && *list_int_back(&c) == a1);
    list_int_resize(&c, 5, 4);
    assert(c.size == 5 && *list_int_back(&c) == 4);
    list_int_resize(&c, 2, 0);
    assert(c.size == 2 && *list_int_back(&c) == a2);
    list_int_assign(&b, 3, a1);
    assert(b.size == 3 && *list_int_front(&b) == a1 && *list_int_back(&b) == a1);
    int arr[2] = {5, 6};
    list_int_assign_range(&b, &arr[0], &arr[2]);
    assert(b.size == 2 && *list_int_front(&b) == 5 && *list_int_back(&b) == 6);
    list_int_swap(&b, &c);
    assert(c.size == 2 && *list_int_front(&c) == 5 && *list_int_front(&b) == 9);
    list_int_clear(&c);
    assert(c.size == 0 && list_int_empty(&c));
    list_int_free(&a);
    list_int_free(&b);
    list_int_free(&c);
}
