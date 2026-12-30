/* uset with an indexed CTL_USET_SECURITY_COLLCOUNTING policy (1, 4 or 5, set
   by the including test): all keys collide, the threshold is 2 collisions, so
   three inserts already switch 4 and 5 to the ordered index.
   2 buckets (instead of the 8 of init) keep all loops within the default
   unwind; max_bucket_count keeps them from growing.
   One nondet key with the others derived from it (a1 < a3 < a2 < a4) fixes
   their order: independent keys make the checker explore every ordering
   through the index sort and binary search, which does not finish. They are
   still inserted out of order, so the sort has work to do. */
#include "verify.h"

#define CTL_USET_SECURITY_COLLISIONS 2
#define POD
#define T int
#include "ctl/unordered_set.h"

static size_t zero_hash(int *k)
{
    (void)k;
    return 0;
}

int main(void)
{
    const int a1 = NONDET_INT(1);
    ASSUME(a1 >= 0 && a1 < 2);
    const int a2 = a1 + 4;
    const int a3 = a1 + 2;
    const int a4 = a1 + 6;
    uset_int a = uset_int_init(zero_hash, NULL);
    uset_int__rehash(&a, 2);
    a.max_bucket_count = 4; // no growth for up to 4 keys
    assert(a.bucket_max == 1);
    uset_int_insert(&a, a1);
    uset_int_insert(&a, a2);
    uset_int_insert(&a, a3);
    uset_int_insert(&a, a2); // duplicate, found by the index
    assert(a.idx != NULL);
    assert(a.size == 3 && a.idx->index.size == 3);
    assert(uset_int_contains(&a, a1) && uset_int_contains(&a, a2) && uset_int_contains(&a, a3));
    assert(!uset_int_contains(&a, a4));
    uset_int_erase(&a, a2);
    assert(a.size == 2 && a.idx->index.size == 2);
    assert(!uset_int_contains(&a, a2) && uset_int_contains(&a, a3));
    bool found = false;
    int e = uset_int_extract(&a, a3, &found);
    assert(found && e == a3 && a.size == 1);
    uset_int_it pos = uset_int_begin(&a);
    int v = a4;
    uset_int_it it = uset_int_emplace_hint(&pos, &v);
    assert(*it.ref == a4 && a.size == 2 && a.idx->index.size == 2);
    assert(uset_int_contains(&a, a4) && uset_int_contains(&a, a1));
    assert(a.bucket_max == 1); // never grown, so the loops were complete
    uset_int_free(&a);
    return 0;
}
