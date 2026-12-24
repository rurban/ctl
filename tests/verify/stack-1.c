/* stack and queue adaptors: push, emplace, top/front/back, pop */
#include "verify.h"

#define POD
#define T int
#include "ctl/stack.h"

#define POD
#define T int
#include "ctl/queue.h"

int main(void)
{
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(2);
    int a3 = NONDET_INT(3);
    stack_int s = stack_int_init();
    queue_int q = queue_int_init();
    stack_int_push(&s, a1);
    stack_int_push(&s, a2);
    stack_int_emplace(&s, &a3);
    queue_int_push(&q, a1);
    queue_int_push(&q, a2);
    queue_int_emplace(&q, &a3);
    assert(s.size == 3 && q.size == 3);
    assert(*stack_int_top(&s) == a3);
    assert(*queue_int_front(&q) == a1);
    assert(*queue_int_back(&q) == a3);
    stack_int_pop(&s);
    queue_int_pop(&q);
    assert(*stack_int_top(&s) == a2);
    assert(*queue_int_front(&q) == a2);
    stack_int_free(&s);
    queue_int_free(&q);
    return 0;
}
