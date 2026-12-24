/* bvector: iterators begin end it_iter it_done it_next it_ref it_set it_flip it_index it_range it_advance it_distance */
#include "verify.h"

#include "ctl/bvector.h"

int main(void)
{
    const bool b0 = NONDET_BOOL(true);
    bvec v = bvec_init();
    bvec_push_back(&v, b0);
    bvec_push_back(&v, false);
    bvec_push_back(&v, true);
    bvec_it b = bvec_begin(&v);
    bvec_it e = bvec_end(&v);
    assert(bvec_it_distance(&b, &e) == 3);
    assert(bvec_it_ref(&b) == b0);
    int cnt = 0;
    for (bvec_it it = bvec_begin(&v); !bvec_it_done(&it); bvec_it_next(&it))
        cnt += bvec_it_ref(&it);
    assert(cnt == b0 + 1);
    bvec_it i1 = bvec_it_iter(&v, 1);
    assert(bvec_it_index(&i1) == 1 && !bvec_it_ref(&i1));
    bvec_it_set(&i1, true);
    assert(bvec_at(&v, 1));
    bvec_it_flip(&i1);
    assert(!bvec_at(&v, 1));
    bvec_it_advance(&i1, 1);
    assert(bvec_it_index(&i1) == 2);
    bvec_it_advance(&i1, -2);
    assert(bvec_it_index(&i1) == 0);
    bvec_it_advance(&i1, 5);
    assert(bvec_it_done(&i1));
    bvec_it f = bvec_begin(&v);
    bvec_it l = bvec_it_iter(&v, 2);
    bvec_it_range(&f, &l);
    bvec_it_next(&f);
    bvec_it_next(&f);
    assert(bvec_it_done(&f));
    bvec_free(&v);
    return 0;
}
