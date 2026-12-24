/* swiss: copy, equal, erase_if, clear */
#include "verify.h"

#define POD
#define TK int
#define T int
#include "ctl/swisstable.h"

static size_t int_hash(int *k) { return (size_t)(unsigned)*k; }
static int int_equal(int *a, int *b) { return *a == *b; }
static int is_odd_val(int *k, int *v) { (void)k; return *v & 1; }

int main(void)
{
    const int k1 = NONDET_INT(1);
    ASSUME(k1 >= 0 && k1 < 4);
    const int k2 = k1 + 4;
    swiss_int_int m = swiss_int_int_init(int_hash, int_equal);
    swiss_int_int_insert(&m, k1, 11);
    swiss_int_int_insert(&m, k2, 20);
    swiss_int_int c = swiss_int_int_copy(&m);
    assert(swiss_int_int_equal(&c, &m));
    assert(swiss_int_int_erase_if(&c, is_odd_val) == 1);
    assert(c.size == 1 && !swiss_int_int_contains(&c, k1));
    assert(!swiss_int_int_equal(&c, &m));
    swiss_int_int_clear(&m);
    assert(m.size == 0 && swiss_int_int_find(&m, k2) == NULL);
    swiss_int_int_free(&c);
    swiss_int_int_free(&m);
    return 0;
}
