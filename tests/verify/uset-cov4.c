/* uset: extract, inserter, equal_range, push_cached, emplace_found (new) */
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
    bool ok = false;
    assert(uset_int_extract(&a, a1, &ok) == a1 && ok && a.size == 0);
    uset_int_inserter(&a, a2);
    assert(uset_int_contains(&a, a2) && a.size == 1);
    uset_int_extract(&a, a1, &ok);
    assert(!ok);
    uset_int_it lo, hi;
    uset_int_equal_range(&a, a2, &lo, &hi);
    assert(*lo.ref == a2 && hi.node == NULL);
    uset_int_equal_range(&a, a1, &lo, &hi);
    assert(lo.node == NULL && hi.node == NULL);
    int v = a1;
    uset_int_node **bk = uset_int_push_cached(&a, &v);
    assert(*bk && (*bk)->value == a1 && a.size == 2 && uset_int_contains(&a, a1));
    uset_int_free(&a);
    return 0;
}
