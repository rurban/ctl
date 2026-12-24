/* uset: init_from, insert_range, transform */
#include "verify.h"

#define POD
#define T int
#include "ctl/unordered_set.h"

// keys a1 < 4 <= a2: concrete buckets 0 and 1 keep the model small
static size_t int_hash(int *k) { return (size_t)(*k >> 2); }
static int int_equal(int *a, int *b) { return *a == *b; }
static int plus8(int *v) { return *v + 8; }

int main(void)
{
    const int a1 = NONDET_INT(1);
    ASSUME(a1 >= 0 && a1 < 4);
    const int a2 = a1 + 4;
    uset_int a = uset_int_init(int_hash, int_equal);
    uset_int_insert(&a, a1);
    uset_int_insert(&a, a2);
    uset_int c = uset_int_init_from(&a);
    assert(c.size == 0 && c.hash == a.hash && c.equal == a.equal);
    uset_int_it r = uset_int_begin(&a);
    uset_int_insert_range(&c, &r);
    assert(c.size == 2 && uset_int_contains(&c, a1) && uset_int_contains(&c, a2));
    uset_int t = uset_int_transform(&a, plus8);
    assert(t.size == 2 && uset_int_contains(&t, a1 + 8) && !uset_int_contains(&t, a1));
    uset_int_free(&t);
    uset_int_free(&c);
    uset_int_free(&a);
    return 0;
}
