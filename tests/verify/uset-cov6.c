/* uset: generate, generate_n, rehash, reserve */
#include "verify.h"

#define POD
#define T int
#include "ctl/unordered_set.h"

static size_t int_hash(int *k) { return (size_t)(unsigned)*k; }
static int int_equal(int *a, int *b) { return *a == *b; }
static int g;
static int gen(void) { return g++; }

int main(void)
{
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(2);
    ASSUME(a1 != a2 && a1 >= 0 && a1 < 8 && a2 >= 0 && a2 < 8);
    uset_int a = uset_int_init(int_hash, int_equal);
    uset_int_insert(&a, a1);
    uset_int_insert(&a, a2);
    uset_int_rehash(&a, 13);
    assert(uset_int_bucket_count(&a) == 13 && a.size == 2);
    assert(uset_int_contains(&a, a1) && uset_int_contains(&a, a2));
    uset_int_reserve(&a, 10); // 11 <= 13 buckets: no-op
    assert(uset_int_bucket_count(&a) == 13);
    uset_int_reserve(&a, 14);
    assert(uset_int_bucket_count(&a) == 17 && uset_int_contains(&a, a2));
    g = 4;
    uset_int_generate(&a, gen);
    assert(a.size == 2 && uset_int_contains(&a, 4) && uset_int_contains(&a, 5));
    g = 1;
    uset_int_generate_n(&a, 1, gen);
    assert(a.size == 1 && uset_int_contains(&a, 1));
    uset_int_free(&a);
    return 0;
}
