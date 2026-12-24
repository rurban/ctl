/* uset: bucket_count, hash_value, bucket, bucket_size, load_factor, max_load_factor, max_bucket_count */
#include "verify.h"

#define POD
#define T int
#include "ctl/unordered_set.h"

static size_t int_hash(int *k) { return (size_t)(unsigned)*k; }
static int int_equal(int *a, int *b) { return *a == *b; }

int main(void)
{
    const int a1 = NONDET_INT(1);
    ASSUME(a1 >= 0 && a1 < 4);
    const int a2 = a1 + 4;
    uset_int a = uset_int_init(int_hash, int_equal);
    uset_int_insert(&a, a1);
    uset_int_insert(&a, a2);
    assert(uset_int_bucket_count(&a) == 8);
    int x = a1;
    assert(uset_int_hash_value(&a, &x) == (size_t)a1);
    assert(uset_int_bucket(&a, a2) == (size_t)a2);
    assert(uset_int_bucket_size(&a, (size_t)a1) == 1);
    assert(uset_int_bucket_size(&a, (size_t)(a1 + 1)) == 0);
    assert(uset_int_load_factor(&a) == 0.25f);
    uset_int_max_load_factor(&a, 0.5f);
    assert(a.max_load_factor == 0.5f && uset_int_max_bucket_count(&a) == 4);
    uset_int_free(&a);
    return 0;
}
