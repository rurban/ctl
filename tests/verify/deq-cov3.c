/* deque: sort_range (concrete values: nondet ones make the recursive sort time out) */
#include "verify.h"

#define DEQ_BUCKET_SIZE 4
#define POD
#define T int
#include "ctl/deque.h"

int main(void)
{
    deq_int a = deq_int_init();
    deq_int_push_back(&a, 9);
    deq_int_push_back(&a, 2);
    deq_int_push_back(&a, 1);
    deq_int_sort_range(&a, 1, 3);
    assert(*deq_int_at(&a, 0) == 9 && *deq_int_at(&a, 1) == 1 && *deq_int_at(&a, 2) == 2);
    deq_int_free(&a);
}
