/* deque: init_from copy clear resize assign assign_range set swap emplace_front emplace_back pop_back pop_front shrink_to_fit first last alloc */
#include "verify.h"

#define DEQ_BUCKET_SIZE 4
#define POD
#define T int
#include "ctl/deque.h"

int main(void)
{
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(2);
    ASSUME(a1 >= -8 && a1 <= 8 && a2 >= -8 && a2 <= 8);
    deq_int a = deq_int_init();
    deq_int_emplace_back(&a, (int *)&a1);
    deq_int_emplace_front(&a, (int *)&a2);
    assert(a.size == 2 && *deq_int_front(&a) == a2 && *deq_int_back(&a) == a1);
    deq_int_bucket **f = deq_int_first(&a);
    assert(&(*f)->value[(*f)->a] == deq_int_front(&a));
    deq_int_bucket **l = deq_int_last(&a);
    assert(&(*l)->value[(*l)->b - 1] == deq_int_back(&a));
    deq_int_alloc(&a, a.capacity * 2, a.mark_b);
    assert(*deq_int_front(&a) == a2 && *deq_int_back(&a) == a1);
    deq_int_set(&a, 1, 5);
    assert(*deq_int_at(&a, 1) == 5);
    deq_int b = deq_int_init_from(&a);
    assert(b.size == 0 && b.compare == a.compare);
    deq_int c = deq_int_copy(&a);
    assert(c.size == 2 && *deq_int_at(&c, 0) == a2 && *deq_int_at(&c, 1) == 5);
    deq_int_resize(&c, 3, 7);
    assert(c.size == 3 && *deq_int_back(&c) == 7);
    deq_int_resize(&c, 1, 0);
    assert(c.size == 1 && *deq_int_front(&c) == a2);
    deq_int_assign(&b, 2, a1);
    assert(b.size == 2 && *deq_int_at(&b, 0) == a1 && *deq_int_at(&b, 1) == a1);
    int arr[3] = {1, 2, 3};
    deq_int_assign_range(&c, &arr[0], &arr[3]);
    assert(c.size == 3 && *deq_int_front(&c) == 1 && *deq_int_back(&c) == 3);
    deq_int_swap(&b, &c);
    assert(b.size == 3 && c.size == 2 && *deq_int_back(&b) == 3 && *deq_int_back(&c) == a1);
    deq_int_pop_back(&b);
    deq_int_pop_front(&b);
    assert(b.size == 1 && *deq_int_front(&b) == 2);
    deq_int_shrink_to_fit(&b);
    assert(b.size == 1 && *deq_int_front(&b) == 2);
    deq_int_clear(&b);
    assert(b.size == 0 && deq_int_empty(&b));
    deq_int_free(&a);
    deq_int_free(&b);
    deq_int_free(&c);
}
