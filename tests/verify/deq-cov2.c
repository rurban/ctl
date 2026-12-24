/* deque: end erase erase_range find insert_count insert_range insert_generic assign_generic move_range */
#include "verify.h"

#define DEQ_BUCKET_SIZE 4
#define POD
#define T int
#include "ctl/deque.h"

int main(void)
{
    const int a1 = NONDET_INT(12);
    ASSUME(a1 >= 10 && a1 <= 15);
    deq_int a = deq_int_init();
    deq_int_push_back(&a, 1);
    deq_int_push_back(&a, a1);
    deq_int_push_back(&a, 3);
    deq_int_it e = deq_int_end(&a);
    assert(e.index == 3 && deq_int_it_done(&e));
    deq_int_it it = deq_int_find(&a, a1);
    assert(!deq_int_it_done(&it) && it.index == 1);
    it = deq_int_find(&a, 4);
    assert(deq_int_it_done(&it));
    it = deq_int_begin(&a);
    deq_int_it_advance(&it, 1);
    deq_int_erase(&it);
    assert(a.size == 2 && *deq_int_at(&a, 1) == 3);
    // a = 1 3 -> insert 2 copies of 9 at 1 => 1 9 9 3
    it = deq_int_begin(&a);
    deq_int_it_advance(&it, 1);
    deq_int_insert_count(&it, 2, 9);
    assert(a.size == 4 && *deq_int_at(&a, 1) == 9 && *deq_int_at(&a, 2) == 9 && *deq_int_back(&a) == 3);
    // erase [1,3) => 1 3
    deq_int_it r = deq_int_begin(&a);
    deq_int_it r2 = deq_int_begin(&a);
    deq_int_it_advance(&r, 1);
    deq_int_it_advance(&r2, 3);
    deq_int_it_range(&r, &r2);
    deq_int_erase_range(&r);
    assert(a.size == 2 && *deq_int_front(&a) == 1 && *deq_int_back(&a) == 3);
    deq_int b = deq_int_init();
    deq_int_push_back(&b, 5);
    deq_int_push_back(&b, a1);
    // insert_range all of b at 1 => 1 5 a1 3
    it = deq_int_begin(&a);
    deq_int_it_advance(&it, 1);
    deq_int_it rb = deq_int_begin(&b);
    deq_int_insert_range(&it, &rb);
    assert(a.size == 4 && *deq_int_at(&a, 1) == 5 && *deq_int_at(&a, 2) == a1 && *deq_int_at(&a, 3) == 3);
    // insert_generic b at begin => 5 a1 1 5 a1 3
    it = deq_int_begin(&a);
    rb = deq_int_begin(&b);
    deq_int_insert_generic(&it, &rb);
    assert(a.size == 6 && *deq_int_at(&a, 0) == 5 && *deq_int_at(&a, 1) == a1 && *deq_int_at(&a, 2) == 1);
    // move_range [0,2) to end of b => a = 1 5 a1 3, b = 5 a1 5 a1
    r = deq_int_begin(&a);
    r2 = deq_int_begin(&a);
    deq_int_it_advance(&r2, 2);
    deq_int_it_range(&r, &r2);
    deq_int_move_range(&r, &b);
    assert(a.size == 4 && *deq_int_front(&a) == 1);
    assert(b.size == 4 && *deq_int_at(&b, 2) == 5 && *deq_int_at(&b, 3) == a1);
    // assign_generic shrinks a to b's content
    rb = deq_int_begin(&b);
    deq_int_it_advance(&rb, 2);
    deq_int_assign_generic(&a, &rb);
    assert(a.size == 2 && *deq_int_front(&a) == 5 && *deq_int_back(&a) == a1);
    deq_int_free(&a);
    deq_int_free(&b);
}
