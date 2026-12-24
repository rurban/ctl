/* uset: begin, end, find, find_node, clear */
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
    uset_int_node *n = uset_int_find_node(&a, a2);
    assert(n && n->value == a2 && !uset_int_find_node(&a, 9));
    uset_int_it f = uset_int_find(&a, a1);
    assert(*f.ref == a1);
    f = uset_int_find(&a, 9);
    uset_int_it e = uset_int_end(&a);
    assert(f.node == NULL && e.node == NULL);
    uset_int_it i = uset_int_begin(&a);
    assert(*i.ref == a1);
    uset_int_it_next(&i);
    assert(*i.ref == a2);
    uset_int_it_next(&i);
    assert(uset_int_it_done(&i));
    uset_int_clear(&a);
    assert(a.size == 0 && !uset_int_contains(&a, a1));
    uset_int_free(&a);
    return 0;
}
