/* deque: sort */
#include "verify.h"

#define DEQ_BUCKET_SIZE 4
#define POD
#define T int
#include "ctl/deque.h"

int main(void)
{
    deq_int a = deq_int_init();
    deq_int_push_back(&a, 2);
    deq_int_push_back(&a, 9);
    deq_int_push_back(&a, 1);
    deq_int_sort(&a);
    assert(*deq_int_at(&a, 0) == 1 && *deq_int_at(&a, 1) == 2 && *deq_int_at(&a, 2) == 9);
    deq_int_free(&a);
}
