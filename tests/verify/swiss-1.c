/* swisstable: insert keeps, insert_or_assign overwrites, find, erase, extract, at */
#include "verify.h"

#define POD
#define TK int
#define T int
#include "ctl/swisstable.h"

static size_t int_hash(int *key)
{
    return (size_t)(unsigned)*key * 2654435761u;
}

static int int_equal(int *a, int *b)
{
    return *a == *b;
}

int main(void)
{
    const int k1 = NONDET_INT(1);
    const int k2 = NONDET_INT(2);
    ASSUME(k1 != k2);
    swiss_int_int m = swiss_int_int_init(int_hash, int_equal);
    assert(swiss_int_int_insert(&m, k1, 10));
    assert(swiss_int_int_insert(&m, k2, 20));
    assert(!swiss_int_int_insert(&m, k1, 11));
    assert(m.size == 2 && *swiss_int_int_at(&m, k1) == 10);
    assert(!swiss_int_int_insert_or_assign(&m, k1, 11));
    assert(m.size == 2 && *swiss_int_int_at(&m, k1) == 11);
    int v = 0;
    assert(swiss_int_int_extract(&m, k2, &v) && v == 20);
    assert(!swiss_int_int_contains(&m, k2));
    assert(swiss_int_int_erase(&m, k1));
    assert(m.size == 0);
    swiss_int_int_free(&m);
    return 0;
}
