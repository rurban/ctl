/* uset: union, intersection, difference */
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
    uset_int u = uset_int_union(&a, &b);
    assert(u.size == 2 && uset_int_contains(&u, a1) && uset_int_contains(&u, a2));
    uset_int i = uset_int_intersection(&a, &b);
    assert(i.size == 1 && uset_int_contains(&i, a2));
    uset_int d = uset_int_difference(&a, &b);
    assert(d.size == 1 && uset_int_contains(&d, a1));
    uset_int_free(&d);
    uset_int_free(&i);
    uset_int_free(&u);
    uset_int_free(&b);
    uset_int_free(&a);
    return 0;
}
