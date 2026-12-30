// DDOS detection (long probe runs from a degenerate hash) in the
// open-addressing <ctl/swisstable.h>, for every supported
// CTL_USET_SECURITY_COLLCOUNTING policy, set by the build (default 2):
// 0 ignore, 2 sleep, 3 abort. The default actions sleep() and abort() are
// caught. A walk that passes CTL_USET_SECURITY_COLLISIONS other keys runs
// the action exactly once; with abort the operation is interrupted and
// leaves the table unchanged.
#ifndef _GNU_SOURCE
#define _GNU_SOURCE // sigsetjmp with -std=c11
#endif
#include "../test.h"

#ifndef CTL_USET_SECURITY_COLLCOUNTING
#define CTL_USET_SECURITY_COLLCOUNTING 2
#endif
#define POD
#define TK int
#define T int
#include <ctl/swisstable.h>

#define N CTL_USET_SECURITY_COLLISIONS
#define MODE CTL_USET_SECURITY_COLLCOUNTING

static int _acted = 0;

#if MODE == 2
// catch the default CTL_USET_SECURITY_ACTION sleep(1)
unsigned int sleep(unsigned int seconds)
{
    (void)seconds;
    _acted++;
    return 0;
}
#define RUN(op) op
#elif MODE == 3
// catch the default CTL_USET_SECURITY_ACTION abort(): the handler jumps
// back out of the interrupted operation
#include <setjmp.h>
#include <signal.h>
static sigjmp_buf _env;
static void on_abort(int sig)
{
    (void)sig;
    _acted++;
    siglongjmp(_env, 1);
}
#define RUN(op)                                                                                                        \
    do                                                                                                                 \
    {                                                                                                                  \
        if (!sigsetjmp(_env, 1))                                                                                       \
        {                                                                                                              \
            op;                                                                                                        \
        }                                                                                                              \
    } while (0)
#else
#define RUN(op) op
#endif

static size_t zero_hash(int *a)
{
    (void)a;
    return 0;
}

static int int_equal(int *a, int *b)
{
    return *a == *b;
}

// walks that passed the threshold so far, and their expected effect
static int _walks = 0;
#define WALKED() _walks++
#define CHECK_ACTED() assert(_acted == (MODE ? _walks : 0))
// an operation passing the threshold completes, except with abort
#define COMPLETES (MODE != 3)

int main(void)
{
#if MODE == 3
    signal(SIGABRT, on_abort);
#endif
    swiss_int_int a = swiss_int_int_init(zero_hash, int_equal);
    swiss_int_int_reserve(&a, 4 * N); // no resize during the test
    const size_t capacity = a.capacity;

    // keys 0 .. N-1 form one probe run from slot 0; inserting key i passes
    // i other keys, all below the threshold
    for (int i = 0; i < N; i++)
        assert(swiss_int_int_insert(&a, i, i));
    assert(a.size == N);
    CHECK_ACTED();

    // the last key is found after N-1 other keys: below the threshold
    assert(swiss_int_int_contains(&a, N - 1));
    // a duplicate insert of it also stops there
    assert(!swiss_int_int_insert(&a, N - 1, 0));
    assert(*swiss_int_int_find(&a, N - 1) == N - 1);
    CHECK_ACTED();

    // an absent key walks all N keys: the action runs once
    volatile int found = -1;
    RUN(found = swiss_int_int_find(&a, 9999) != NULL);
    WALKED();
    CHECK_ACTED();
    assert(COMPLETES ? found == 0 : found == -1);

    // inserting key N passes N other keys: once
    volatile int inserted = -1;
    RUN(inserted = swiss_int_int_insert(&a, N, N));
    WALKED();
    CHECK_ACTED();
    assert(COMPLETES ? inserted == 1 && a.size == N + 1 : inserted == -1 && a.size == N);

    // key N + 1 passes N + 1 keys (N with abort): still only once
    inserted = -1;
    RUN(inserted = swiss_int_int_insert(&a, N + 1, N + 1));
    WALKED();
    CHECK_ACTED();
    assert(COMPLETES ? inserted == 1 && a.size == N + 2 : inserted == -1 && a.size == N);

    // erase of an absent key walks the whole run: once
    volatile int erased = -1;
    RUN(erased = swiss_int_int_erase(&a, 9999));
    WALKED();
    CHECK_ACTED();
    assert(COMPLETES ? erased == 0 : erased == -1);

#if MODE != 3
    // erase and extract of the keys behind the threshold: once each
    const size_t size = a.size;
    assert(swiss_int_int_erase(&a, N + 1));
    WALKED();
    CHECK_ACTED();
    int value = -1;
    assert(swiss_int_int_extract(&a, N, &value) && value == N);
    WALKED();
    CHECK_ACTED();
    assert(a.size == size - 2);
#endif

    // keys below the threshold are erased without any action; the backward
    // shift keeps the rest of the run reachable
    assert(swiss_int_int_erase(&a, 0));
    assert(swiss_int_int_erase(&a, N - 1));
    CHECK_ACTED();
    for (int i = 1; i < N - 1; i++)
        assert(*swiss_int_int_find(&a, i) == i);
    assert(!swiss_int_int_contains(&a, 0) && !swiss_int_int_contains(&a, N - 1));
    CHECK_ACTED();
    assert(a.capacity == capacity); // the run was never rehashed

    swiss_int_int_free(&a);
    printf("CTL_USET_SECURITY_COLLCOUNTING %d: %d actions\n", MODE, _acted);
    return 0;
}
