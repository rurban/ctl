/* libFuzzer harness: ctl/unordered_set.h vs std::unordered_set, with a POD
   int and a heap-owning element type, strong and weak (key % 8) hashes.
   SPDX-License-Identifier: MIT */
#include "fuzz.h"

#include <algorithm>
#include <unordered_set>
#include <vector>

#ifdef FUZZ_USET_CACHED
#define CTL_USET_CACHED_HASH
#endif
/* the security policies, with a low collision threshold so that the weak
   hash (key % 8) builds the ordered index of 1, 4 and 5 */
#ifdef FUZZ_USET_MODE
#define CTL_USET_SECURITY_COLLCOUNTING FUZZ_USET_MODE
#define CTL_USET_SECURITY_COLLISIONS 3
#define CTL_USET_SECURITY_ACTION ((void)0)
#if FUZZ_USET_MODE == 1 || FUZZ_USET_MODE == 4 || FUZZ_USET_MODE == 5
#define FZ_INDEXED
#endif
#endif

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include <ctl/unordered_set.h>

typedef struct
{
    int *p;
} hint;
static inline void hint_free(hint *h)
{
    free(h->p);
}
static inline hint hint_copy(hint *h)
{
    hint c = {(int *)malloc(sizeof(int))};
    *c.p = *h->p;
    return c;
}
static inline hint hint_mk(int v)
{
    hint c = {(int *)malloc(sizeof(int))};
    *c.p = v;
    return c;
}

#define T hint
#define INCLUDE_ALGORITHM
#include <ctl/unordered_set.h>

#define FZ_T int
#define FZ_A uset_int
#define FZ_MK(v) (v)
#define FZ_VAL(x) (*(x))
#define FZ_DEL(x) ((void)(x))
#define FZ_RUN fuzz_uset_int
#include "fuzz_uset_driver.h"

#define FZ_T hint
#define FZ_A uset_hint
#define FZ_MK(v) hint_mk(v)
#define FZ_VAL(x) (*(x)->p)
#define FZ_DEL(x) hint_free(&(x))
#define FZ_RUN fuzz_uset_hint
#include "fuzz_uset_driver.h"

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    if (fuzz_u8(&in) & 1)
        fuzz_uset_hint(&in);
    else
        fuzz_uset_int(&in);
    return 0;
}
