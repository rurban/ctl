/* uset: merge_range, erase_generic, insert_generic */
#include "verify.h"

#define POD
#define T int
#include "ctl/unordered_set.h"

// keys a1 < 4 <= a2: concrete buckets 0 and 1 keep the model small
static size_t int_hash(int *k) { return (size_t)(*k >> 2); }
static int int_equal(int *a, int *b) { return *a == *b; }

int main(void)
{
    const int a1 = NONDET_INT(1);
    ASSUME(a1 >= 0 && a1 < 4);
    const int a2 = a1 + 4;
    uset_int a = uset_int_init(int_hash, int_equal);
    uset_int_insert(&a, a1);
    uset_int_insert(&a, a2);
    uset_int b = uset_int_init(int_hash, int_equal);
    uset_int_insert(&b, a2);
    uset_int_it r1 = uset_int_begin(&b), r2 = uset_int_begin(&a);
    uset_int m = uset_int_merge_range(&r1, &r2);
    assert(m.size == 2 && uset_int_contains(&m, a1));
    r2 = uset_int_begin(&b);
    uset_int_erase_generic(&m, &r2);
    assert(m.size == 1 && !uset_int_contains(&m, a2));
    r2 = uset_int_begin(&b);
    uset_int_insert_generic(&m, &r2);
    assert(m.size == 2 && uset_int_contains(&m, a2));
    uset_int_free(&m);
    uset_int_free(&b);
    uset_int_free(&a);
    return 0;
}
