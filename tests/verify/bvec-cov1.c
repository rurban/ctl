/* bvector: init_from empty size capacity max_size reserve shrink_to_fit front set flip_at emplace_back emplace pop_back resize assign clear */
#include "verify.h"

#include "ctl/bvector.h"

int main(void)
{
    const bool b0 = NONDET_BOOL(true);
    const bool b1 = NONDET_BOOL(false);
    bvec v = bvec_init();
    bvec w = bvec_init_from(&v);
    assert(bvec_empty(&w) && bvec_size(&w) == 0);
    assert(bvec_empty(&v));
    assert(bvec_max_size(&v) > 64);
    bvec_reserve(&v, 3);
    assert(bvec_capacity(&v) == 64 && bvec_size(&v) == 0);
    bvec_emplace_back(&v, b0);
    bvec_emplace(&v, 0, b1);
    assert(bvec_size(&v) == 2 && bvec_front(&v) == b1 && bvec_at(&v, 1) == b0);
    bvec_set(&v, 0, !b1);
    assert(bvec_front(&v) == !b1);
    bvec_flip_at(&v, 1);
    assert(bvec_at(&v, 1) == !b0);
    bvec_pop_back(&v);
    assert(bvec_size(&v) == 1 && !bvec_empty(&v));
    bvec_resize(&v, 3, b0);
    assert(bvec_size(&v) == 3 && bvec_at(&v, 2) == b0 && bvec_at(&v, 1) == b0);
    bvec_resize(&v, 1, b0);
    assert(bvec_size(&v) == 1 && bvec_front(&v) == !b1);
    bvec_assign(&v, 2, b1);
    assert(bvec_size(&v) == 2 && bvec_at(&v, 0) == b1 && bvec_at(&v, 1) == b1);
    bvec_shrink_to_fit(&v);
    assert(bvec_capacity(&v) == 64);
    bvec_clear(&v);
    assert(bvec_empty(&v));
    bvec_shrink_to_fit(&v);
    assert(bvec_capacity(&v) == 0);
    bvec_free(&v);
    bvec_free(&w);
    return 0;
}
