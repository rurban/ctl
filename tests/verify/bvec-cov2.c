/* bvector: assign_range insert_range erase_if copy equal swap */
#include "verify.h"

#include "ctl/bvector.h"

static int is_true(bool b)
{
    return b;
}

int main(void)
{
    const bool b0 = NONDET_BOOL(true);
    const bool b1 = NONDET_BOOL(false);
    bool src[3] = {b0, b1, true};
    bool ins[2] = {false, b1};
    bvec v = bvec_init();
    bvec_assign_range(&v, src, src + 3);
    assert(v.size == 3 && bvec_at(&v, 0) == b0 && bvec_at(&v, 1) == b1 && bvec_at(&v, 2));
    bvec_insert_range(&v, 1, ins, ins + 2);
    /* b0 0 b1 b1 1 */
    assert(v.size == 5 && bvec_at(&v, 0) == b0 && !bvec_at(&v, 1) && bvec_at(&v, 2) == b1 &&
           bvec_at(&v, 3) == b1 && bvec_at(&v, 4));
    bvec c = bvec_copy(&v);
    assert(bvec_equal(&c, &v));
    bvec_flip_at(&c, 1);
    assert(!bvec_equal(&c, &v));
    size_t n = bvec_erase_if(&v, is_true);
    size_t ones = 1 + b0 + 2 * b1;
    assert(n == ones && v.size == 5 - ones);
    for (size_t i = 0; i < v.size; i++)
        assert(!bvec_at(&v, i));
    bvec_swap(&v, &c);
    assert(c.size == 5 - ones && v.size == 5 && bvec_at(&v, 1));
    bvec_free(&v);
    bvec_free(&c);
    return 0;
}
