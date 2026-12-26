// Test that we detect DDOS attacks (excessive probe runs from a
// degenerate hash) in the open-addressing <ctl/hashmap.h>.
#include "../test.h"

// default CTL_USET_SECURITY_COLLCOUNTING 2
#define POD
#define TK int
#define T int
#include <ctl/hashmap.h>

static int _slept = 0;

#ifndef _WIN32
// catch default CTL_USET_SECURITY_ACTION sleep(1)
inline unsigned int sleep(unsigned int seconds)
{
    (void)seconds;
    LOG("sleep() %d\n", _slept);
    return ++_slept;
}
#else
// catch default CTL_USET_SECURITY_ACTION Sleep(500)
inline void Sleep(uint32_t milliseconds)
{
    (void)milliseconds;
    LOG("Sleep() %d\n", _slept);
    return ++_slept;
}
#endif

static inline size_t
broken_hash(int *a)
{
    (void)a;
    return 0;
}

static inline int
int_equal(int *a, int *b)
{
    return *a == *b;
}

int main(void)
{
    srand(0xbebe);
    const int size = 148;
    hmap_int_int a = hmap_int_int_init_with(broken_hash, int_equal);
    hmap_int_int_reserve(&a, size);
    for (int i = 0; i < size; i++)
    {
        const int vb = TEST_RAND(1000);
        hmap_int_int_insert(&a, vb, vb);
    }
    assert(_slept > 0);
    // a probe run of at least 128 colliding keys
    for (int i = 1000; i < 1128; i++)
        hmap_int_int_insert(&a, i, i);
    size_t old_size = a.size;

    // unsuccessful find and erase walk the whole run
    int before = _slept;
    assert(!hmap_int_int_find(&a, 2000));
    assert(_slept > before);
    before = _slept;
    assert(!hmap_int_int_erase(&a, 2000));
    assert(_slept > before);
    assert(a.size == old_size);
    // as do the successful ones of the last key
    before = _slept;
    assert(*hmap_int_int_find(&a, 1127) == 1127);
    assert(_slept > before);
    before = _slept;
    assert(hmap_int_int_erase(&a, 1127));
    assert(_slept > before);
    assert(a.size == old_size - 1 && !hmap_int_int_contains(&a, 1127));
    hmap_int_int_free(&a);
}
