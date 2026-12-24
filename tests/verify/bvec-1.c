/* bvector: push_back across a word boundary, insert, erase, flip */
#include "verify.h"

#include "ctl/bvector.h"

int main(void)
{
    const bool b0 = NONDET_BOOL(true);
    const bool b1 = NONDET_BOOL(false);
    bvec v = bvec_init();
    for (int i = 0; i < 64; i++)
        bvec_push_back(&v, i & 1);
    bvec_push_back(&v, b0);
    assert(v.size == 65 && bvec_at(&v, 64) == b0);
    bvec_insert(&v, 0, b1);
    assert(v.size == 66);
    assert(bvec_at(&v, 0) == b1 && bvec_at(&v, 65) == b0);
    assert(bvec_at(&v, 2) == 1);
    bvec_erase(&v, 0);
    assert(bvec_at(&v, 64) == b0 && bvec_at(&v, 1) == 1);
    bvec_flip(&v);
    assert(bvec_at(&v, 64) == !b0 && bvec_at(&v, 1) == 0);
    bvec_free(&v);
    return 0;
}
