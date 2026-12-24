/* deque: remove_if erase_if */
#include "verify.h"

#define DEQ_BUCKET_SIZE 4
#define POD
#define T int
#include "ctl/deque.h"

static int is_neg(int *v) { return *v < 0; }

int main(void)
{
    const int a1 = NONDET_INT(-1);
    ASSUME(a1 >= -1 && a1 <= 1);
    deq_int a = deq_int_init();
    deq_int_push_back(&a, 9);
    deq_int_push_back(&a, a1);
    size_t nneg = a1 < 0;
    size_t n = deq_int_remove_if(&a, is_neg);
    assert(n == nneg && a.size == 2 - nneg && *deq_int_front(&a) == 9);
    deq_int_push_front(&a, -2);
    n = deq_int_erase_if(&a, is_neg);
    assert(n == 1 && a.size == 2 - nneg && *deq_int_front(&a) == 9);
    deq_int_free(&a);
}
