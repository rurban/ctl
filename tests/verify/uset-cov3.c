/* uset: emplace, emplace_found, insert_found, emplace_hint */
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
    int v = a1, found = -1;
    uset_int_it it = uset_int_emplace(&a, &v);
    assert(*it.ref == a1 && a.size == 1);
    it = uset_int_emplace_found(&a, &v, &found);
    assert(found == 1 && *it.ref == a1 && a.size == 1);
    it = uset_int_insert_found(&a, a2, &found);
    assert(found == 0 && *it.ref == a2 && a.size == 2);
    it = uset_int_insert_found(&a, a2, &found);
    assert(found == 1 && a.size == 2);
    v = a2;
    it = uset_int_emplace_hint(&it, &v);
    assert(*it.ref == a2 && a.size == 2);
    uset_int_free(&a);
    return 0;
}
