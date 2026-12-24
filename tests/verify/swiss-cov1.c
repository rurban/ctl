/* swiss: emplace, find, begin, end, equal_range */
#include "verify.h"

#define POD
#define TK int
#define T int
#include "ctl/swisstable.h"

static size_t int_hash(int *k) { return (size_t)(unsigned)*k; }
static int int_equal(int *a, int *b) { return *a == *b; }

int main(void)
{
    const int k1 = NONDET_INT(1);
    ASSUME(k1 >= 0 && k1 < 4);
    const int k2 = k1 + 4;
    swiss_int_int m = swiss_int_int_init(int_hash, int_equal);
    int v1 = 11, v2 = 20;
    swiss_int_int_it it = swiss_int_int_emplace(&m, k1, &v1);
    assert(*swiss_int_int_it_ref(&it) == 11 && *swiss_int_int_it_key(&it) == k1);
    swiss_int_int_emplace(&m, k2, &v2);
    assert(*swiss_int_int_find(&m, k2) == 20 && swiss_int_int_find(&m, 9) == NULL);
    swiss_int_int_it e = swiss_int_int_end(&m);
    swiss_int_int_it i = swiss_int_int_begin(&m);
    int sum = *swiss_int_int_it_ref(&i);
    swiss_int_int_it_next(&i);
    sum += *swiss_int_int_it_ref(&i);
    swiss_int_int_it_next(&i);
    assert(sum == 31 && i.entry == e.entry);
    swiss_int_int_it lo, hi;
    swiss_int_int_equal_range(&m, k1, &lo, &hi);
    assert(*swiss_int_int_it_ref(&lo) == 11 && lo.entry != hi.entry);
    swiss_int_int_equal_range(&m, 9, &lo, &hi);
    assert(lo.entry == e.entry && hi.entry == e.entry);
    swiss_int_int_free(&m);
    return 0;
}
