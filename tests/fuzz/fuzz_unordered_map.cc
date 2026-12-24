/* libFuzzer harness: ctl/unordered_map.h vs std::unordered_map, with a POD
   {int key, int value} pair and a {str key, int value} pair owning its key,
   strong and weak (key % 8) hashes.
   Deviation from the STL modelled here: umap equal compares keys only.
   SPDX-License-Identifier: MIT */
#include "fuzz.h"

#include <algorithm>
#include <unordered_map>
#include <vector>

#include <ctl/string.h>

typedef struct
{
    int key;
    int value;
} kv;

typedef struct
{
    str key;
    int value;
} skv;
static inline void skv_free(skv *x)
{
    str_free(&x->key);
}
static inline skv skv_copy(skv *x)
{
    skv c = {str_copy(&x->key), x->value};
    return c;
}
static inline skv skv_mk(int k, int v)
{
    char buf[16];
    snprintf(buf, sizeof buf, "%d", k);
    skv c = {str_init(buf), v};
    return c;
}

/* POD needs an integral T (ctl/bits/integral.h), so a plain struct gets
   trivial copy/free */
static inline void kv_free(kv *x)
{
    (void)x;
}
static inline kv kv_copy(kv *x)
{
    return *x;
}

#define T kv
#define INCLUDE_ALGORITHM
#include <ctl/unordered_map.h>

#define T skv
#define INCLUDE_ALGORITHM
#include <ctl/unordered_map.h>

typedef std::unordered_map<int, int> model;

#define FZ_IT JOIN(FZ_A, it)
#define FZ_F(name) JOIN(FZ_A, name)

#define FZ_T kv
#define FZ_A umap_kv
#define FZ_MK(k, v) (kv{(k), (v)})
#define FZ_KEY(x) ((x)->key)
#define FZ_DEL(x) ((void)(x))
#define FZ_RUN fuzz_umap_kv
#include "fuzz_umap_driver.h"

#define FZ_T skv
#define FZ_A umap_skv
#define FZ_MK(k, v) skv_mk((k), (v))
#define FZ_KEY(x) atoi((x)->key.vector)
#define FZ_DEL(x) skv_free(&(x))
#define FZ_RUN fuzz_umap_skv
#include "fuzz_umap_driver.h"

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    if (fuzz_u8(&in) & 1)
        fuzz_umap_skv(&in);
    else
        fuzz_umap_kv(&in);
    return 0;
}
