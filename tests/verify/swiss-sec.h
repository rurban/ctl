/* swiss with CTL_USET_SECURITY_COLLCOUNTING 0 or 2 (set by the including
   test) and a threshold of 2 probes: all keys collide, so each find, insert
   or erase walk passing 2 other keys runs the action exactly once. The
   action only counts; policy 3 differs only in its default action abort().
   Keys are one nondet value and fixed offsets of it, as in uset-sec.h. */
#include "verify.h"

#define CTL_USET_SECURITY_COLLISIONS 2
static int acted;
#define CTL_USET_SECURITY_ACTION acted++
#define POD
#define TK int
#define T int
#include "ctl/swisstable.h"

static size_t zero_hash(int *k)
{
    (void)k;
    return 0;
}
static int int_equal(int *a, int *b) { return *a == *b; }

#if CTL_USET_SECURITY_COLLCOUNTING
#define ACTS(n) (n)
#else
#define ACTS(n) 0
#endif

int main(void)
{
    const int k1 = NONDET_INT(1);
    ASSUME(k1 >= 0 && k1 < 4);
    const int k2 = k1 + 4, k3 = k1 + 8, k4 = k1 + 12;
    swiss_int_int m = swiss_int_int_init(zero_hash, int_equal); // 8 slots
    assert(swiss_int_int_insert(&m, k1, 1) && swiss_int_int_insert(&m, k2, 2));
    assert(acted == 0);
    assert(swiss_int_int_insert(&m, k3, 3)); // passes k1, k2
    assert(acted == ACTS(1));
    assert(swiss_int_int_insert(&m, k4, 4)); // passes 3 keys: still once
    assert(acted == ACTS(2) && m.size == 4 && m.capacity == 8);
    assert(*swiss_int_int_find(&m, k2) == 2); // passes 1 key
    assert(acted == ACTS(2));
    assert(*swiss_int_int_find(&m, k4) == 4);
    assert(acted == ACTS(3));
    assert(!swiss_int_int_erase(&m, k1 + 16)); // absent: walks all 4
    assert(acted == ACTS(4));
    assert(swiss_int_int_erase(&m, k1)); // first key: no action
    assert(acted == ACTS(4) && m.size == 3);
    assert(*swiss_int_int_find(&m, k4) == 4); // shifted back: 2 keys before it
    assert(acted == ACTS(5));
    swiss_int_int_free(&m);
    return 0;
}
