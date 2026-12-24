/* uset: copy, equal, swap, erase_if */
#include "verify.h"

#define POD
#define T int
#include "ctl/unordered_set.h"

// keys a1 < 4 <= a2: concrete buckets 0 and 1 keep the model small
static size_t int_hash(int *k) { return (size_t)(*k >> 2); }
static int int_equal(int *a, int *b) { return *a == *b; }
static int is_low(int *v) { return *v < 4; }

int main(void)
{
    const int a1 = NONDET_INT(1);
    ASSUME(a1 >= 0 && a1 < 4);
    const int a2 = a1 + 4;
    uset_int a = uset_int_init(int_hash, int_equal);
    uset_int_insert(&a, a1);
    uset_int_insert(&a, a2);
    uset_int b = uset_int_copy(&a);
    assert(b.size == 2 && uset_int_equal(&a, &b));
    assert(uset_int_erase_if(&b, is_low) == 1 && b.size == 1);
    assert(!uset_int_equal(&a, &b) && !uset_int_contains(&b, a1));
    uset_int_swap(&a, &b);
    assert(a.size == 1 && b.size == 2 && uset_int_contains(&b, a1));
    uset_int_free(&b);
    uset_int_free(&a);
    return 0;
}
