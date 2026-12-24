/* uset: remove_if */
#include "verify.h"

#define POD
#define T int
#include "ctl/unordered_set.h"

// keys a1 < 4 <= a2: concrete buckets 0 and 1 keep the model small
static size_t int_hash(int *k) { return (size_t)(*k >> 2); }
static int int_equal(int *a, int *b) { return *a == *b; }
static int is_odd(int *k) { return *k & 1; }

int main(void)
{
    const int a1 = NONDET_INT(1);
    ASSUME(a1 >= 0 && a1 < 4);
    const int a2 = a1 + 4; // same parity as a1
    uset_int a = uset_int_init(int_hash, int_equal);
    uset_int_insert(&a, a1);
    uset_int_insert(&a, a2);
    uset_int_insert(&a, 2);
    const size_t odd = (a1 & 1) ? 2 : 0;
    const size_t size = a.size;
    assert(uset_int_remove_if(&a, is_odd) == odd);
    assert(a.size == size - odd);
    assert(uset_int_contains(&a, a1) == !(a1 & 1));
    assert(uset_int_contains(&a, 2));
    uset_int_free(&a);
    return 0;
}
