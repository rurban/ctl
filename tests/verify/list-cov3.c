/* list: splice splice_it splice_range move_range iter_swap transfer_before transfer_after connect_before connect_after disconnect */
#include "verify.h"

#define POD
#define T int
#include "ctl/list.h"

int main(void)
{
    const int a1 = NONDET_INT(1);
    ASSUME(a1 >= -8 && a1 <= 8);
    list_int a = list_int_init();
    list_int b = list_int_init();
    list_int_push_back(&a, 1);
    list_int_push_back(&a, 2);
    list_int_push_back(&b, a1);
    list_int_push_back(&b, 4);
    // splice all of b before 2 => 1 a1 4 2
    list_int_it pos = list_int_begin(&a);
    list_int_it_advance(&pos, 1);
    list_int_splice(&pos, &b);
    assert(a.size == 4 && b.size == 0 && a.head->next->value == a1 && a.tail->prev->value == 4);
    // move_range [1,3) to b => a = 1 2, b = a1 4
    list_int_it r = list_int_begin(&a);
    list_int_it r2 = list_int_begin(&a);
    list_int_it_advance(&r, 1);
    list_int_it_advance(&r2, 3);
    list_int_it_range(&r, &r2);
    list_int_move_range(&r, &b);
    assert(a.size == 2 && b.size == 2 && *list_int_back(&a) == 2 && *list_int_front(&b) == a1);
    // splice_it: move b's tail (4) before a's head => 4 1 2
    pos = list_int_begin(&a);
    list_int_it f2 = list_int_begin(&b);
    list_int_it_advance(&f2, 1);
    list_int_splice_it(&pos, &f2);
    assert(a.size == 3 && b.size == 1 && *list_int_front(&a) == 4);
    // splice_range: all of b at end of a => 4 1 2 a1
    pos = list_int_end(&a);
    list_int_it rb = list_int_begin(&b);
    list_int_splice_range(&pos, &rb);
    assert(a.size == 4 && b.size == 0 && *list_int_back(&a) == a1);
    // iter_swap within a: move 2 after head's prev (head) => 4 2 1 a1
    list_int_it i1 = list_int_begin(&a);
    list_int_it_advance(&i1, 1);
    list_int_it i2 = list_int_begin(&a);
    list_int_it_advance(&i2, 2);
    list_int_iter_swap(&i1, &i2);
    assert(a.size == 4 && a.head->next->value == 2 && a.head->next->next->value == 1);
    // transfer_before/after between lists
    list_int_node *t = a.tail;
    list_int_transfer_before(&b, &a, b.head, t);
    assert(b.size == 1 && a.size == 3 && b.head->value == a1);
    list_int_transfer_after(&b, &a, b.tail, a.head);
    assert(b.size == 2 && a.size == 2 && b.tail->value == 4 && *list_int_front(&a) == 2);
    // disconnect + connect_before/after by hand
    list_int_node *n = a.head;
    list_int_disconnect(&a, n);
    assert(a.size == 1 && *list_int_front(&a) == 1);
    list_int_connect_after(&a, a.tail, n);
    assert(a.size == 2 && *list_int_back(&a) == 2);
    n = b.tail;
    list_int_disconnect(&b, n);
    list_int_connect_before(&a, a.head, n);
    assert(a.size == 3 && *list_int_front(&a) == 4 && b.size == 1);
    list_int_free(&a);
    list_int_free(&b);
}
