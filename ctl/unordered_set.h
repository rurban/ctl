/* Unordered set as hashtable.
   This closed, linked list hashing has the advantage of keeping pointers
   into the set valid.
   The faster open addressing moves pointers. Maybe add another class for open
   hashes (hmap, hashtable, open_hashtable, ohash).

   SPDX-License-Identifier: MIT

   Tunable policies:

Growth policies:
  - CTL_USET_GROWTH_PRIMED:  slower but more secure. uses all hash
                             bits. (default)
  - CTL_USET_GROWTH_POWER2:  faster, but less secure. uses only some left-most
                             bits. not recommended with inet access.

- CTL_USET_CACHED_HASH:      store the hash in the bucket. faster find when
                             unsuccesful (eg on high load factor), but needs a bit more space.

- CTL_USET_GROWTH_FACTOR defaults to 2.0 for CTL_USET_GROWTH_POWER2 and
`1.618` for CTL_USET_GROWTH_PRIMED.

Security policies against DDOS attacks, overflowing the chained list:

A seeded hash might need a 2nd hash arg (esp. with threads), but random hash
seeds are only security theatre.

  0: ignore: `CTL_USET_SECURITY_COLLCOUNTING 0`
  1: sorted vector `CTL_USET_SECURITY_COLLCOUNTING 1`
  2: collision counting with sleep: `CTL_USET_SECURITY_COLLCOUNTING 2`
  3: collision counting with abort: `CTL_USET_SECURITY_COLLCOUNTING 3`
  4: collision counting with change to sorted vector `CTL_USET_SECURITY_COLLCOUNTING 4`
  5: collision counting with change to tree (as in java) `CTL_USET_SECURITY_COLLCOUNTING 5`

1, 4 and 5 keep the chains (so pointers, iterators and buckets stay valid) and
add an ordered index of all nodes by `compare` (a less-than, defaulting for
integral POD types): a flat_set (sorted vector) from the start (1) or from the
first chain with 128 collisions (4), or a red-black tree set (5). Lookups then
use the index, with O(log n) compares. Without a compare they fall back to 2.
A chain walk with `CTL_USET_SECURITY_COLLISIONS` (128) collisions is an attack.

Planned:
- CTL_USET_MOVE_TO_FRONT moves a bucket in a chain not at the top
position to the top in each access, such as find and contains, not only insert.

*/
#ifndef T
#error "Template type T undefined for <unordered_set.h>"
#endif

#ifdef CTL_USET_GROWTH_PRIMED // the default
#undef CTL_USET_GROWTH_POWER2
#endif
#ifdef CTL_USET_GROWTH_POWER2
#undef CTL_USET_GROWTH_PRIMED
#endif
#ifndef CTL_USET_GROWTH_FACTOR
#ifdef CTL_USET_GROWTH_POWER2
#define CTL_USET_GROWTH_FACTOR 2
#else
#define CTL_USET_GROWTH_FACTOR 1.618
#endif
#endif
// speeds up subsequent accesses to the same key (i.e. find + erase)
// not yet enabled
#ifndef CTL_USET_MOVE_TO_FRONT
#define CTL_USET_MOVE_TO_FRONT 0
#endif
#ifndef CTL_USET_SECURITY_COLLCOUNTING // defaults to sleep
#define CTL_USET_SECURITY_COLLCOUNTING 2
#endif
#if CTL_USET_SECURITY_COLLCOUNTING == 1 || CTL_USET_SECURITY_COLLCOUNTING == 4 || \
    CTL_USET_SECURITY_COLLCOUNTING == 5
#define CTL_USET_INDEXED
#endif
// collisions in one chain walk considered an attack
#ifndef CTL_USET_SECURITY_COLLISIONS
#define CTL_USET_SECURITY_COLLISIONS 128
#endif

// TODO merge (C++17 node-moving variant)

// the indexed policies sleep when they have no compare
#if CTL_USET_SECURITY_COLLCOUNTING == 2 || defined CTL_USET_INDEXED // sleep
#ifndef _WIN32
#include <unistd.h>
#ifndef CTL_USET_SECURITY_ACTION
#define CTL_USET_SECURITY_ACTION sleep(1)
#endif
#else
#define WIN32_LEAN_AND_MEAN
#define VC_EXTRALEAN
#include <windows.h>
#ifndef CTL_USET_SECURITY_ACTION
#define CTL_USET_SECURITY_ACTION  Sleep(500)
#endif
#endif
#elif CTL_USET_SECURITY_COLLCOUNTING == 3 // abort
#include <stdlib.h>
#ifndef CTL_USET_SECURITY_ACTION
#define CTL_USET_SECURITY_ACTION abort()
#endif
#endif

#include <stdbool.h>
#include <string.h>
#include <ctl/bits/prime.h>

#define CTL_USET
#define A JOIN(uset, T)
#define B JOIN(A, node)
#define I JOIN(A, it)
#define GI JOIN(A, it)

#include <ctl/ctl.h>

#ifdef CTL_USET_INDEXED
/* The ordered node index of the policies 1, 4 (flat_set) and 5 (set),
   instantiated once per translation unit for the generic ctl_uset_idx: a
   pointer to the node value plus its owning index, which holds the typed
   compare. The caller's template macros are saved around it. */
#include <stddef.h>
#ifndef CTL_USET_IDX_ELEM
#define CTL_USET_IDX_ELEM
typedef struct ctl_uset_idx
{
    void *value;
    const void *owner;
} ctl_uset_idx;
#endif
#if CTL_USET_SECURITY_COLLCOUNTING == 5
#define CTL_USET_IDX set_ctl_uset_idx
#ifndef CTL_USET_IDX_SET
#define CTL_USET_IDX_SET
#define CTL_USET_IDX_INCLUDE <ctl/set.h>
#endif
#else
#define CTL_USET_IDX fset_ctl_uset_idx
#ifndef CTL_USET_IDX_FSET
#define CTL_USET_IDX_FSET
#define CTL_USET_IDX_INCLUDE <ctl/flat_set.h>
#endif
#endif
#ifdef CTL_USET_IDX_INCLUDE
#pragma push_macro("T")
#pragma push_macro("POD")
#pragma push_macro("NOT_INTEGRAL")
#pragma push_macro("HOLD")
#pragma push_macro("INCLUDE_ALGORITHM")
#pragma push_macro("CTL_UMAP")
#pragma push_macro("CTL_USET")
#pragma push_macro("A")
#pragma push_macro("B")
#pragma push_macro("I")
#pragma push_macro("GI")
#undef T
#undef POD
#undef NOT_INTEGRAL
#undef HOLD
#undef INCLUDE_ALGORITHM
#undef CTL_UMAP
#undef CTL_USET
#undef A
#undef B
#undef I
#undef GI
#define T ctl_uset_idx
#define POD
#define NOT_INTEGRAL
#include CTL_USET_IDX_INCLUDE
#pragma pop_macro("GI")
#pragma pop_macro("I")
#pragma pop_macro("B")
#pragma pop_macro("A")
#pragma pop_macro("CTL_USET")
#pragma pop_macro("CTL_UMAP")
#pragma pop_macro("INCLUDE_ALGORITHM")
#pragma pop_macro("HOLD")
#pragma pop_macro("NOT_INTEGRAL")
#pragma pop_macro("POD")
#pragma pop_macro("T")
#undef CTL_USET_IDX_INCLUDE
#endif
#endif // CTL_USET_INDEXED

#ifdef CTL_USET_HASH
#define CTL_USET_STATIC_HASH
#endif

typedef struct B
{
    struct B *next;
    T value;
#ifdef CTL_USET_CACHED_HASH
    size_t cached_hash;
#endif
} B;

typedef struct A
{
    B **buckets;
    size_t size;
    // in STL as rehash_policy: growth_factor, max_load_factor, next_resize
    size_t bucket_max; // index of last bucket. bucket_count - 1
    size_t max_bucket_count;
    float max_load_factor;
    void (*free)(T *);
    T (*copy)(T *);
#ifndef CTL_USET_STATIC_HASH
    size_t (*hash)(T *);
#endif
    int (*equal)(T *, T *);
#ifdef CTL_UMAP
    int (*value_equal)(T *, T *); // optional: compares the mapped values
#endif
#ifdef CTL_USET_INDEXED
    int (*compare)(T *, T *);  // less-than, for the index
    struct JOIN(A, _idx) *idx; // the ordered node index, or NULL
#endif
} A;

#ifdef CTL_USET_INDEXED
typedef struct JOIN(A, _idx)
{
    int (*compare)(T *, T *);
    CTL_USET_IDX index;
} JOIN(A, _idx);
#endif

#include <ctl/bits/iterator_vtable.h>

typedef struct I
{
    CTL_USET_ITER_FIELDS;
} I;

#include <ctl/bits/iterators.h>

static inline size_t JOIN(A, bucket_count)(A *self)
{
    return self->buckets ? self->bucket_max + 1 : 0;
}

static inline size_t JOIN(A, hash_value)(A *self, T *value)
{
#ifdef CTL_USET_STATIC_HASH
    (void)self;
    return CTL_USET_HASH(value);
#else
    return self->hash(value);
#endif
}

static inline size_t JOIN(I, index)(A *self, T value)
{
#ifdef CTL_USET_GROWTH_POWER2
    return JOIN(A, hash_value)(self, &value) & self->bucket_max;
#elif __WORDSIZE == 127
    return ((uint64_t)JOIN(A, hash_value)(self, &value) * ((uint64_t)self->bucket_max + 1)) >> 32;
#else
    return JOIN(A, hash_value)(self, &value) % (self->bucket_max + 1);
#endif
}

#ifdef CTL_USET_CACHED_HASH
static inline size_t JOIN(I, cached_index)(A *self, B *node)
{
#ifdef CTL_USET_GROWTH_POWER2
    return node->cached_hash & self->bucket_max;
#elif __WORDSIZE == 127
    return ((uint64_t) node->cached_hash * ((uint64_t) self->bucket_max + 1)) >> 32;
#else
    return node->cached_hash % (self->bucket_max + 1);
#endif
}
#define BUCKET_INDEX(iter) JOIN(I, cached_index)((iter)->container, (iter)->node)

#else
#define BUCKET_INDEX(iter) JOIN(I, index)((iter)->container, (iter)->node->value)
#endif

static inline I JOIN(I, iter)(A *self, B *node);
static inline I JOIN(A, begin)(A *self);
static inline I JOIN(A, end)(A *self);

static inline T *JOIN(I, ref)(I *iter)
{
    return iter->node ? &iter->node->value : NULL;
}

// We don't support uset ranges
static inline int JOIN(I, done)(I *iter)
{
    return iter->node == NULL; /* iter->end */
}

static inline void JOIN(I, update)(I *iter)
{
    ASSERT(iter);
    ASSERT(iter->node);
    ASSERT(iter->buckets - iter->container->buckets <= (long)iter->container->bucket_max);
    iter->ref = &iter->node->value;
    //iter->next = iter->node->next;
}

/* Need two states: if next is not empty, we are still in the bucket chain.
 * if empty, we need to advance to the next bucket: buckets++.
 */
static inline void JOIN(I, next)(I *iter)
{
    ASSERT(iter->node);
    ASSERT(iter->buckets);
    if (!iter->node->next)
    {
        A *self = iter->container;
        B **b_last = &self->buckets[self->bucket_max];
        for (B **b = ++iter->buckets; b <= b_last; b++)
        {
            if (*b)
            {
                iter->node = *b;
                iter->buckets = b;
                JOIN(I, update)(iter);
                return;
            }
        }
        iter->node = NULL;
    }
    else
    {
        iter->node = iter->node->next;
        JOIN(I, update)(iter);
    }
}

static inline I *JOIN(I, advance)(I *iter, long i)
{
    if (i < 0)
    {
        i = iter->container->size + i;
        JOIN(A, it) it = JOIN(A, begin)(iter->container);
        iter->buckets = it.buckets;
        iter->node = it.node;
        iter->ref = it.ref;
        //iter->next = it.node->next;
    }
    for (int j = 0; j < i; j++)
        JOIN(I, next)(iter);
    return iter;
}

// advance end only (*_n algos)
static inline void JOIN(I, advance_end)(I *iter, long n)
{
    (void)iter; // ignore ranges
    (void)n;    // ignore ranges
}

static inline T *JOIN(B, ref)(B *node)
{
    return &node->value;
}

// no ranges, ignore last iters
static inline void JOIN(I, range)(I *begin, I *end)
{
    (void)begin;
    (void)end;
}

static inline void JOIN(I, set_end)(I *iter, I *last)
{
    (void)iter; // ignore ranges
    (void)last; // ignore ranges
}

static inline void JOIN(I, set_pos)(I *iter, I* other)
{
    iter->node = other->node;
    iter->buckets = other->buckets;
}

static inline void JOIN(I, set_done)(I *iter)
{
    iter->node = NULL;
}

// ignore
static inline void JOIN(I, prev)(I *iter)
{
    (void)iter;
}

static inline B *JOIN(B, next)(A *container, B *node)
{
    if (node->next)
        return node->next;
    else
    {
        size_t i = JOIN(I, index)(container, node->value) + 1;
        for (; i <= container->bucket_max; i++)
        {
            B *n = container->buckets[i];
            if (n)
                return n;
        }
        return NULL;
    }
}
/*
static inline I
JOIN(I, range)(A* container, I* begin, I* end)
{
    static I zero;
    I iter = zero;
    if(begin)
    {
        iter.node = begin->node;
        iter.ref = &iter.node->value;
        //iter.next = iter.node->next;
        iter.end = end->node;
        iter.container = container;
        iter.buckets = begin->buckets;
        iter.vtable = { JOIN(I, next), JOIN(I, ref), JOIN(I, done) };
    }
    else
    {
        iter.node = NULL;
        iter.end = NULL;
    }
    return iter;
}
*/

static inline int JOIN(A, _equal)(A *self, T *a, T *b)
{
    ASSERT(self->equal || !"equal undefined");
    return self->equal(a, b);
}

static inline A JOIN(A, init_from)(A *copy);
static inline A JOIN(A, copy)(A *self);
static inline void JOIN(A, insert)(A *self, T value);

static inline void JOIN(A, inserter)(A *self, T value)
{
    JOIN(A, insert)(self, value);
}

#include <ctl/bits/container.h>

static inline I JOIN(A, begin)(A *self)
{
    static I zero;
    I iter = zero;
    iter.container = self;
    iter.vtable.next = JOIN(I, next);
    iter.vtable.ref = JOIN(I, ref);
    iter.vtable.done = JOIN(I, done);
    if (!self->buckets)
        return iter;
    B **b_last = &self->buckets[self->bucket_max];
    for (B **b = self->buckets; b <= b_last; b++)
    {
        if (*b)
        {
            B *node = *b;
            iter.ref = &node->value;
            iter.node = node;
            //iter.next = node->next;
            iter.buckets = b;
            return iter;
        }
    }
    return iter;
}

static inline I JOIN(A, end)(A *self)
{
    static I zero;
    I iter = zero;
    iter.container = self;
    //iter.vtable = { JOIN(I, next), JOIN(I, ref), JOIN(I, done) };
    iter.vtable.next = JOIN(I, next);
    iter.vtable.ref = JOIN(I, ref);
    iter.vtable.done = JOIN(I, done);    
    return iter;
}

static inline I JOIN(I, iter)(A *self, B *node)
{
    static I zero;
    I iter = zero;
    iter.node = node;
    if (node)
    {
        //iter.next = node->next;
        iter.ref = &node->value;
    }
    iter.container = self;
    //iter.vtable = { JOIN(I, next), JOIN(I, ref), JOIN(I, done) };
    iter.vtable.next = JOIN(I, next);
    iter.vtable.ref = JOIN(I, ref);
    iter.vtable.done = JOIN(I, done);
    iter.buckets = &self->buckets[BUCKET_INDEX(&iter)];
    return iter;
}


static inline B *JOIN(B, init)(T value)
{
    B *n = (B *)malloc(sizeof(B));
    n->value = value;
    n->next = NULL;
    return n;
}

#ifdef CTL_USET_CACHED_HASH
static inline B *JOIN(B, init_cached)(T value, size_t hash)
{
    B *n = (B *)malloc(sizeof(B));
    n->value = value;
    n->cached_hash = hash;
    n->next = NULL;
    return n;
}
#endif

static inline size_t JOIN(B, bucket_size)(B *self)
{
    size_t size = 0;
    for (B *n = self; n; n = n->next)
        size += 1;
    return size;
}

static inline void JOIN(B, push)(B **bucketp, B *n)
{
#ifdef DEBUG_COLL
    if (n->next)
        LOG("push collision %zu\n", JOIN(B, bucket_size)(n));
#endif
    n->next = *bucketp;
    *bucketp = n;
}

static inline B **JOIN(A, _cached_bucket)(A *self, B *node)
{
#ifdef CTL_USET_CACHED_HASH
    const size_t hash = JOIN(I, cached_index)(self, node);
#else
    const size_t hash = JOIN(I, index)(self, node->value);
#endif
    //LOG ("hash -> buckets[%lu]\n", hash);
    return &self->buckets[hash];
}

#ifdef CTL_USET_CACHED_HASH

static inline B **JOIN(A, _bucket_hash)(A *self, size_t hash)
{
    //LOG ("buckets %lx %% %lu\n", hash, self->bucket_max);
#ifdef CTL_USET_GROWTH_POWER2
    return &self->buckets[hash & self->bucket_max];
#elif __WORDSIZE == 127
    return &self->buckets[((uint64_t) hash * (uint64_t) (self->bucket_max + 1)) >> 32];
#else
    return &self->buckets[hash % (self->bucket_max + 1)];
#endif
}

#else

static inline B **JOIN(A, _bucket)(A *self, T value)
{
    const size_t hash = JOIN(I, index)(self, value);
    //LOG ("_bucket %lx %% %lu => %zu\n", self->hash(&value), self->bucket_max + 1, hash);
    return &self->buckets[hash];
}
#endif

static inline size_t JOIN(A, bucket)(A *self, T value)
{
    const size_t hash = JOIN(I, index)(self, value);
    //LOG ("bucket %lx %% %lu => %zu\n", self->hash(&value), self->bucket_max + 1, hash);
    return hash;
}

static inline size_t JOIN(A, bucket_size)(A *self, size_t index)
{
    size_t size = 0;
    for (B *n = self->buckets[index]; n; n = n->next)
        size++;
    return size;
}

static inline void JOIN(A, _free_node)(A *self, B *n)
{
#ifndef POD
    ASSERT(self->free || !"no uset free without POD");
    if (self->free)
        self->free(&n->value);
#else
    ASSERT(!self->free || !"uset free with POD");
#endif
    free(n);
    self->size--;
}

static inline void JOIN(A, max_load_factor)(A *self, float f)
{
    self->max_load_factor = f;
}

static inline size_t JOIN(A, max_bucket_count)(A *self)
{
    return (size_t)(self->size / self->max_load_factor);
}

static inline float JOIN(A, load_factor)(A *self)
{
    return (float)self->size / (float)(self->bucket_max + 1);
}

// new_size must fit the growth policy: power2 or prime
static inline void JOIN(A, _reserve)(A *self, const size_t new_size)
{
    size_t bucket_count = self->bucket_max + 1;
    if (bucket_count == new_size)
        return;
#ifdef CTL_USET_GROWTH_POWER2
    ASSERT((bucket_count & self->bucket_max) == 0);
#endif
    if (self->buckets)
    {
        // LOG("_reserve %zu realloc => %zu\n", self->bucket_count, new_size);
        self->buckets = (B **)realloc(self->buckets, new_size * sizeof(B *));
        if (new_size > bucket_count)
            memset(&self->buckets[bucket_count], 0, (new_size - bucket_count) * sizeof(B *));
    }
    else
    {
        // LOG("_reserve %zu calloc => %zu\n", self->bucket_count, new_size);
        self->buckets = (B **)calloc(new_size, sizeof(B *));
    }
    self->bucket_max = new_size - 1;
    if (self->size > 127)
        self->max_bucket_count = JOIN(A, max_bucket_count(self)); /* LCOV_EXCL_LINE all callers reserve an empty set */
    else
        self->max_bucket_count = new_size; // ignore custom load factors here
    ASSERT(self->buckets && "out of memory");
}

static inline void JOIN(A, _rehash)(A *self, size_t count);

static inline void JOIN(A, reserve)(A *self, size_t desired_count)
{
    if ((int32_t)desired_count <= 0)
        return;
#ifdef CTL_USET_GROWTH_POWER2
    const size_t new_size = ctl_next_power2((uint32_t)desired_count);
    // LOG("power2 growth policy %zu => %zu ", desired_count, new_size);
#else
    const size_t new_size = ctl_next_prime(desired_count);
    // LOG("primed growth policy %zu => %zu ", desired_count, new_size);
#endif
    if (new_size <= (self->bucket_max + 1))
        return;
    JOIN(A, _rehash)(self, new_size);
}

#ifdef CTL_USET_STATIC_HASH
static inline A JOIN(A, init)(int (*_equal)(T *, T *))
#else
static inline A JOIN(A, init)(size_t (*_hash)(T *), int (*_equal)(T *, T *))
#endif
{
    static A zero;
    A self = zero;
#ifndef CTL_USET_STATIC_HASH
    self.hash = _hash;
#endif
    self.equal = _equal;
#ifdef POD
    self.copy = JOIN(A, implicit_copy);
    _JOIN(A, _set_default_methods)(&self);
#else
    self.free = JOIN(T, free);
    self.copy = JOIN(T, copy);
#endif
    JOIN(A, max_load_factor)(&self, 1.0f); // better would be 0.95
    JOIN(A, _reserve)(&self, 8);
    return self;
}

static inline A JOIN(A, init_from)(A *copy)
{
    static A zero;
    A self = zero;
#ifdef POD
    self.copy = JOIN(A, implicit_copy);
#else
    self.free = JOIN(T, free);
    self.copy = JOIN(T, copy);
#endif
#ifndef CTL_USET_STATIC_HASH
    self.hash = copy->hash;
#endif
    self.equal = copy->equal;
#ifdef CTL_UMAP
    self.value_equal = copy->value_equal;
#endif
#ifdef CTL_USET_INDEXED
    self.compare = copy->compare;
#endif
    return self;
}

static inline A JOIN(A, _init_like)(A *source)
{
#ifdef CTL_USET_STATIC_HASH
    A self = JOIN(A, init)(source->equal);
#else
    A self = JOIN(A, init)(source->hash, source->equal);
#endif
#ifdef CTL_UMAP
    self.value_equal = source->value_equal;
#endif
#ifdef CTL_USET_INDEXED
    self.compare = source->compare;
#endif
    return self;
}

static inline void JOIN(A, rehash)(A *self, size_t desired_count)
{
    if (desired_count == (self->bucket_max + 1))
        return;
    A rehashed = JOIN(A, _init_like)(self);
    JOIN(A, reserve)(&rehashed, desired_count);
    if (LIKELY(self->buckets && self->size)) // if desired_count 0
    {
        B **b_last = &self->buckets[self->bucket_max];
        for (B **b = self->buckets; b <= b_last; b++)
        {
            B* node = *b;
            while (node)
            {
                B* next = node->next;
                B **buckets = JOIN(A, _cached_bucket)(&rehashed, node);
                JOIN(B, push)(buckets, node);
                node = next;
            }
        }
    }
    rehashed.size = self->size;
#ifdef CTL_USET_INDEXED
    rehashed.idx = self->idx; // the index holds the nodes, not the buckets
#endif
    // LOG ("rehash temp. from %lu to %lu, load %f\n", rehashed.size, rehashed.bucket_count,
    //     JOIN(A, load_factor)(self));
    free(self->buckets);
    // LOG ("free old\n");
    *self = rehashed;
}

// count: guaranteed growth policy (power2 or prime)
static inline void JOIN(A, _rehash)(A *self, size_t count)
{
    // we do allow shrink here
    if (count == self->bucket_max + 1)
        return;
    A rehashed = JOIN(A, _init_like)(self);
    //LOG("_rehash %zu => %zu\n", self->size, count);
    JOIN(A, _reserve)(&rehashed, count);

    if (LIKELY(self->buckets && self->size)) // if desired_count 0
    {
        B **b_last = &self->buckets[self->bucket_max];
        for (B **b = self->buckets; b <= b_last; b++)
        {
            B* node = *b;
            while (node)
            {
                B* next = node->next;
                B **buckets = JOIN(A, _cached_bucket)(&rehashed, node);
                JOIN(B, push)(buckets, node);
                node = next;
            }
        }
    }
    rehashed.size = self->size;
#ifdef CTL_USET_INDEXED
    rehashed.idx = self->idx;
#endif
    //LOG ("_rehash from %lu to %lu, load %f\n", rehashed.size, count,
    //     JOIN(A, load_factor)(self));
    free(self->buckets);
    *self = rehashed;
}

#ifdef CTL_USET_INDEXED
// The ordered index of all nodes, for the policies 1, 4 and 5.

static inline int JOIN(A, _idx_less)(ctl_uset_idx *a, ctl_uset_idx *b)
{
    const JOIN(A, _idx) *h = (const JOIN(A, _idx) *)a->owner;
    return h->compare((T *)a->value, (T *)b->value);
}

static inline B *JOIN(A, _idx_node)(void *value)
{
    return (B *)((char *)value - offsetof(B, value));
}

static inline void JOIN(A, _idx_add)(JOIN(A, _idx) *h, B *node)
{
    ctl_uset_idx e = {&node->value, h};
    JOIN(CTL_USET_IDX, insert)(&h->index, e);
}

// Index all nodes. Needs the compare.
static inline void JOIN(A, _idx_build)(A *self)
{
    ASSERT(self->compare && !self->idx);
    JOIN(A, _idx) *h = (JOIN(A, _idx) *)malloc(sizeof(JOIN(A, _idx)));
    ASSERT(h && "out of memory");
    h->compare = self->compare;
    h->index = JOIN(CTL_USET_IDX, init)(JOIN(A, _idx_less));
#if CTL_USET_SECURITY_COLLCOUNTING != 5
    // a sorted vector: append all, sort once
    JOIN(CTL_USET_IDX, reserve)(&h->index, self->size);
#endif
    if (self->buckets)
        for (size_t i = 0; i <= self->bucket_max; i++)
            for (B *n = self->buckets[i]; n; n = n->next)
            {
#if CTL_USET_SECURITY_COLLCOUNTING == 5
                JOIN(A, _idx_add)(h, n);
#else
                ctl_uset_idx e = {&n->value, h};
                JOIN(CTL_USET_IDX, push_back)(&h->index, e);
#endif
            }
#if CTL_USET_SECURITY_COLLCOUNTING != 5
    JOIN(CTL_USET_IDX, sort)(&h->index);
#endif
    self->idx = h;
}

static inline B *JOIN(A, _idx_find)(A *self, T *value)
{
    JOIN(A, _idx) *h = self->idx;
    ctl_uset_idx key = {value, h};
#if CTL_USET_SECURITY_COLLCOUNTING == 5
    JOIN(CTL_USET_IDX, node) *n = JOIN(CTL_USET_IDX, find_node)(&h->index, key);
    return n ? JOIN(A, _idx_node)(n->value.value) : NULL;
#else
    size_t i = JOIN(CTL_USET_IDX, _lower_bound_i)(&h->index, &key);
    if (i < h->index.size && !JOIN(A, _idx_less)(&key, &h->index.vector[i]))
        return JOIN(A, _idx_node)(h->index.vector[i].value);
    return NULL;
#endif
}

static inline void JOIN(A, _idx_remove)(A *self, B *node)
{
    ctl_uset_idx key = {&node->value, self->idx};
    JOIN(CTL_USET_IDX, erase)(&self->idx->index, key);
}

static inline void JOIN(A, _idx_free)(A *self)
{
    if (self->idx)
    {
        JOIN(CTL_USET_IDX, free)(&self->idx->index);
        free(self->idx);
        self->idx = NULL;
    }
}

// a node was pushed into its chain
static inline void JOIN(A, _idx_added)(A *self, B *node)
{
#if CTL_USET_SECURITY_COLLCOUNTING == 1
    if (!self->idx)
    {
        if (self->compare)
            JOIN(A, _idx_build)(self); // with the new node
        return;
    }
#endif
    if (self->idx)
        JOIN(A, _idx_add)(self->idx, node);
}

// Remove a node found by the index from its chain. Compares only pointers.
static inline void JOIN(A, _unlink)(A *self, B *node)
{
    for (B **p = JOIN(A, _cached_bucket)(self, node); *p; p = &(*p)->next)
        if (*p == node)
        {
            *p = node->next;
            return;
        }
}
#endif // CTL_USET_INDEXED

// Note: As this is used internally a lot, don't consume (free) the key.
// The user must free it by himself.
static inline B *JOIN(A, find_node)(A *self, T value)
{
    if (self->size)
    {
#ifdef CTL_USET_INDEXED
        if (self->idx)
            return JOIN(A, _idx_find)(self, &value);
#endif
#ifdef CTL_USET_CACHED_HASH
        size_t hash = JOIN(A, hash_value)(self, &value);
        B **buckets = JOIN(A, _bucket_hash)(self, hash);
#else
        B **buckets = JOIN(A, _bucket)(self, value);
#endif
#if CTL_USET_SECURITY_COLLCOUNTING
        unsigned int count = 0;
#endif
        for (B *n = *buckets; n; n = n->next)
        {
#ifdef CTL_USET_CACHED_HASH
            // faster unsucessful searches
            if (n->cached_hash != hash)
                continue;
#endif
            if (self->equal(&value, &n->value))
            {
#if 0 // not yet
                // speedup subsequent read accesses?
#if CTL_USET_MOVE_TO_FRONT
                if (n != *buckets)
                {
                    /* |*buckets ... -> n -> next => |n -> *buckets ... -> next */
                    B* tmp = (*buckets)->next;
                    *buckets = n;
                    n->next = *buckets;
                    (*buckets)->next = tmp;
                    ASSERT(n != n->next);
                }
#endif
#endif
                return n;
            }
#if CTL_USET_SECURITY_COLLCOUNTING
            // with max 2^32 keys, 128 collisions is safely considered a DDOS attack.
            if (++count >= CTL_USET_SECURITY_COLLISIONS)
            {
# ifdef CTL_USET_INDEXED
                if (self->compare)
                {
                    JOIN(A, _idx_build)(self);
                    return JOIN(A, _idx_find)(self, &value);
                }
# endif
                CTL_USET_SECURITY_ACTION;
            }
#endif
        }
    }
    return NULL;
}

static inline I JOIN(A, find)(A *self, T value)
{
    B *node = JOIN(A, find_node)(self, value);
    if (node)
        return JOIN(I, iter)(self, node);
    else
        return JOIN(A, end)(self);
}

static inline B **JOIN(A, push_cached)(A *self, T *value)
{
#ifdef CTL_USET_CACHED_HASH
    size_t hash = JOIN(A, hash_value)(self, value);
    B **buckets = JOIN(A, _bucket_hash)(self, hash);
    JOIN(B, push)(buckets, JOIN(B, init_cached)(*value, hash));
#else
    B **buckets = JOIN(A, _bucket)(self, *value);
    JOIN(B, push)(buckets, JOIN(B, init)(*value));
#endif
    // LOG ("push_bucket[%zu]\n", JOIN(B, bucket_size)(*buckets));
    self->size++;
#ifdef CTL_USET_INDEXED
    JOIN(A, _idx_added)(self, *buckets);
#endif
    return buckets;
}

// the various growth polices before insert
static inline void JOIN(A, _pre_insert_grow)(A *self)
{
    if (!self->bucket_max)
        JOIN(A, rehash)(self, 8);
    if (self->size + 1 > self->max_bucket_count)
    {
#ifdef CTL_USET_GROWTH_POWER2
        const size_t bucket_count = CTL_USET_GROWTH_FACTOR * (self->bucket_max + 1);
        // LOG ("rehash from %lu to %lu, load %f\n", self->size, self->bucket_count,
        //     JOIN(A, load_factor)(self));
        JOIN(A, _rehash)(self, bucket_count);
#else
        // The natural growth factor is the golden ratio. libstc++ v3 and
        // libc++ use 2.0 here.
        size_t const bucket_count = CTL_USET_GROWTH_FACTOR * (double)(self->bucket_max + 1);
        JOIN(A, rehash)(self, bucket_count);
#endif
    }
}

static inline void JOIN(A, insert)(A *self, T value)
{
    if (JOIN(A, find_node)(self, value))
    {
        FREE_VALUE(self, value);
    }
    else
    {
        JOIN(A, _pre_insert_grow)(self);
        JOIN(A, push_cached)(self, &value);
    }
}

static inline I JOIN(A, insert_found)(A *self, T value, int *foundp)
{
    B *node;
    if ((node = JOIN(A, find_node)(self, value)))
    {
        FREE_VALUE(self, value);
        *foundp = 1;
        return JOIN(I, iter)(self, node);
    }
    *foundp = 0;
    JOIN(A, _pre_insert_grow)(self);
    node = *JOIN(A, push_cached)(self, &value);
    return JOIN(I, iter)(self, node);
}

static inline I JOIN(A, emplace)(A *self, T *value)
{
    B *node;
    if ((node = JOIN(A, find_node)(self, *value)))
    {
        FREE_VALUE(self, *value);
        return JOIN(I, iter)(self, node);
    }

    JOIN(A, _pre_insert_grow)(self);
    node = *JOIN(A, push_cached)(self, value);
    return JOIN(I, iter)(self, node);
}

static inline I JOIN(A, emplace_found)(A *self, T *value, int *foundp)
{
    B *node;
    if ((node = JOIN(A, find_node)(self, *value)))
    {
        *foundp = 1;
        FREE_VALUE(self, *value);
        return JOIN(I, iter)(self, node);
    }

    JOIN(A, _pre_insert_grow)(self);
    *foundp = 0;
    node = *JOIN(A, push_cached)(self, value);
    return JOIN(I, iter)(self, node);
}

static inline I JOIN(A, emplace_hint)(I *pos, T *value)
{
    A *self = pos->container;
    if (!JOIN(I, done)(pos))
    {
#ifdef CTL_USET_CACHED_HASH
        size_t hash = JOIN(A, hash_value)(self, value);
        B **buckets = JOIN(A, _bucket_hash)(self, hash);
#else
        B **buckets = JOIN(A, _bucket)(self, *value);
#endif
        B *found = NULL;
#ifdef CTL_USET_INDEXED
        if (self->idx)
            found = JOIN(A, _idx_find)(self, value);
        else
#endif
        {
#if CTL_USET_SECURITY_COLLCOUNTING
            unsigned int count = 0;
#endif
            for (B *n = *buckets; n; n = n->next)
            {
#ifdef CTL_USET_CACHED_HASH
                if (n->cached_hash != hash)
                    continue;
#endif
                if (self->equal(value, &n->value))
                {
                    found = n;
                    break;
                }
#if CTL_USET_SECURITY_COLLCOUNTING
                // with max 2^32 keys, 128 collisions is safely considered a DDOS attack.
                if (++count >= CTL_USET_SECURITY_COLLISIONS)
                {
# ifdef CTL_USET_INDEXED
                    if (self->compare)
                    {
                        JOIN(A, _idx_build)(self);
                        found = JOIN(A, _idx_find)(self, value);
                        break;
                    }
# endif
                    CTL_USET_SECURITY_ACTION;
                }
#endif
            }
        }
        if (found)
        {
            FREE_VALUE(self, *value);
            return JOIN(I, iter)(self, found);
        }
        B *node = (B *)calloc(1, sizeof(B));
        memcpy(&node->value, value, sizeof(T));
#ifdef CTL_USET_CACHED_HASH
        node->cached_hash = hash;
#endif
        JOIN(B, push)(buckets, node);
        pos->container->size++;
#ifdef CTL_USET_INDEXED
        JOIN(A, _idx_added)(self, node);
#endif
        pos->node = node;
        JOIN(I, update)(pos);
        pos->buckets = buckets;
        return *pos;
    }
    else
        return JOIN(A, emplace)(self, value);
}

static inline void JOIN(A, clear)(A *self)
{
    if (LIKELY(self->buckets))
    {
        for (size_t i = 0; i <= self->bucket_max; i++)
        {
            B *next;
            B *n = self->buckets[i];
            if (!n)
                continue;
            while ((next = n->next))
            {
                JOIN(A, _free_node)(self, n);
                n = next;
            }
            JOIN(A, _free_node)(self, n);
        }
        memset(self->buckets, 0, (self->bucket_max + 1) * sizeof(B *));
        /* for(size_t i = 0; i <= self->bucket_max; i++)
           self->buckets[i] = NULL; */
    }
#ifdef CTL_USET_INDEXED
    JOIN(A, _idx_free)(self);
#endif
    self->size = 0;
    // self->max_bucket_count = 0;
}

static inline void JOIN(A, free)(A *self)
{
    // LOG("free calloc %zu, %zu\n", self->bucket_max, self->size);
    JOIN(A, clear)(self);
    free(self->buckets);
    self->buckets = NULL;
    self->bucket_max = 0;
}

static inline size_t JOIN(A, count)(A *self, T value)
{
    if (JOIN(A, find_node)(self, value))
    {
        FREE_VALUE(self, value);
        // TODO: the popular move-to-front strategy
        return 1UL;
    }
    else
    {
        FREE_VALUE(self, value);
        return 0UL;
    }
}

// C++20
static inline bool JOIN(A, contains)(A *self, T value)
{
    if (JOIN(A, find_node)(self, value))
    {
        FREE_VALUE(self, value);
        // TODO: the popular move-to-front strategy
        return true;
    }
    else
    {
        FREE_VALUE(self, value);
        return false;
    }
}

static inline void JOIN(A, _linked_erase)(A *self, B **bucket, B *n, B *prev, B *next)
{
#ifdef CTL_USET_INDEXED
    if (self->idx)
        JOIN(A, _idx_remove)(self, n);
#endif
    JOIN(A, _free_node)(self, n);
    if (prev)
        prev->next = next;
    else
        *bucket = next;
}

static inline void JOIN(A, erase)(A *self, T value)
{
    if (!self->size) // also no buckets yet, after init_from
        return;
#ifdef CTL_USET_INDEXED
    if (self->idx)
    {
        B *n = JOIN(A, _idx_find)(self, &value);
        if (n)
        {
            JOIN(A, _idx_remove)(self, n);
            JOIN(A, _unlink)(self, n);
            JOIN(A, _free_node)(self, n);
        }
        return;
    }
#endif
#ifdef CTL_USET_CACHED_HASH
    size_t hash = JOIN(A, hash_value)(self, &value);
    B **buckets = JOIN(A, _bucket_hash)(self, hash);
#else
    B **buckets = JOIN(A, _bucket)(self, value);
#endif
    B *prev = NULL;
    B *n = *buckets;
    while (n)
    {
        B *next = n->next;
#ifdef CTL_USET_CACHED_HASH
        if (n->cached_hash != hash)
        {
            prev = n;
            n = next;
            continue;
        }
#endif
        if (self->equal(&value, &n->value))
        {
            JOIN(A, _linked_erase)(self, buckets, n, prev, next);
            break;
        }
        prev = n;
        n = next;
    }
}

// Removes the element equal to value and returns it without freeing it.
// The caller owns the returned value. The key is borrowed. If not found,
// *found (if not NULL) is set to false and a zeroed T is returned.
static inline T JOIN(A, extract)(A *self, T value, bool *found)
{
    static T zero;
    if (found)
        *found = false;
    if (!self->size)
        return zero;
#ifdef CTL_USET_INDEXED
    if (self->idx)
    {
        B *n = JOIN(A, _idx_find)(self, &value);
        if (!n)
            return zero;
        T result = n->value;
        JOIN(A, _idx_remove)(self, n);
        JOIN(A, _unlink)(self, n);
        free(n);
        self->size--;
        if (found)
            *found = true;
        return result;
    }
#endif
#ifdef CTL_USET_CACHED_HASH
    size_t hash = JOIN(A, hash_value)(self, &value);
    B **buckets = JOIN(A, _bucket_hash)(self, hash);
#else
    B **buckets = JOIN(A, _bucket)(self, value);
#endif
    B *prev = NULL;
    for (B *n = *buckets; n; prev = n, n = n->next)
    {
#ifdef CTL_USET_CACHED_HASH
        if (n->cached_hash != hash)
            continue;
#endif
        if (self->equal(&value, &n->value))
        {
            T result = n->value;
            if (prev)
                prev->next = n->next;
            else
                *buckets = n->next;
            free(n);
            self->size--;
            if (found)
                *found = true;
            return result;
        }
    }
    return zero;
}

// Sets [lower, upper) to the range of elements equal to key: one or none.
// The key is borrowed, not freed.
static inline void JOIN(A, equal_range)(A *self, T key, I *lower, I *upper)
{
    *lower = JOIN(A, find)(self, key);
    *upper = *lower;
    if (!JOIN(I, done)(upper))
        JOIN(I, next)(upper);
}

// Inserts copies of all elements of range.
static inline void JOIN(A, insert_range)(A *self, I *range)
{
    if (range->container == self)
        return;
    foreach_range_(A, it, range)
        JOIN(A, insert)(self, self->copy(it.ref));
}

static inline size_t JOIN(A, erase_if)(A *self, int (*_match)(T *))
{
    size_t erases = 0;
    for (size_t i = 0; i <= self->bucket_max; i++)
    {
        B **buckets = &self->buckets[i];
        B *prev = NULL;
        B *n = *buckets;
        while (n)
        {
            B *next = n->next;
            if (_match(&n->value))
            {
                JOIN(A, _linked_erase)(self, buckets, n, prev, next);
                erases += 1;
            }
            else
                prev = n;
            n = next;
        }
    }
    return erases;
}

static inline size_t JOIN(A, remove_if)(A *self, int (*_match)(T *))
{
    return JOIN(A, erase_if)(self, _match);
}

static inline A JOIN(A, copy)(A *self)
{
    // LOG ("copy\norig size: %lu\n", self->size);
    A other = JOIN(A, _init_like)(self);
    JOIN(A, _reserve)(&other, self->bucket_max + 1);
    foreach (A, self, it)
    {
        // LOG ("size: %lu\n", other.size);
        JOIN(A, insert)(&other, self->copy(it.ref));
    }
    // LOG ("final size: %lu\n", other.size);
    return other;
}

static inline void JOIN(A, insert_generic)(A* self, GI *range)
{
    void (*next)(struct I*) = range->vtable.next;
    T* (*ref)(struct I*) = range->vtable.ref;
    int (*done)(struct I*) = range->vtable.done;

    while (!done(range))
    {
        JOIN(A, insert)(self, self->copy(ref(range)));
        next(range);
    }
}

static inline void JOIN(A, erase_generic)(A* self, GI *range)
{
    void (*next)(struct I*) = range->vtable.next;
    T* (*ref)(struct I*) = range->vtable.ref;
    int (*done)(struct I*) = range->vtable.done;

    while (!done(range))
    {
        JOIN(A, erase)(self, *ref(range));
        next(range);
    }
}

static inline A JOIN(A, union)(A *a, A *b)
{
    A self = JOIN(A, _init_like)(a);
    JOIN(A, _reserve)(&self, 1 + MAX(a->bucket_max, b->bucket_max));
    foreach (A, a, it1)
        JOIN(A, insert)(&self, self.copy(it1.ref));
    foreach (A, b, it2)
        JOIN(A, insert)(&self, self.copy(it2.ref));
    return self;
}

static inline A JOIN(A, union_range)(I *r1, GI *r2)
{
    A self = JOIN(A, init_from)(r1->container);
    void (*next2)(struct I*) = r2->vtable.next;
    T* (*ref2)(struct I*) = r2->vtable.ref;
    int (*done2)(struct I*) = r2->vtable.done;

    foreach_range_ (A, it1, r1)
        JOIN(A, insert)(&self, self.copy(it1.ref));
    while(!done2(r2))
    {
        JOIN(A, insert)(&self, self.copy(ref2(r2)));
        next2(r2);
    }
    return self;
}

static inline A JOIN(A, intersection)(A *a, A *b)
{
    A self = JOIN(A, _init_like)(a);
    foreach (A, a, it)
        if (JOIN(A, find_node)(b, *it.ref))
            JOIN(A, insert)(&self, self.copy(it.ref));
    return self;
}

static inline A JOIN(A, intersection_range)(I *r1, GI *r2)
{
    A *a = r1->container;
    A self = JOIN(A, _init_like)(a);
    void (*next2)(struct I*) = r2->vtable.next;
    T* (*ref2)(struct I*) = r2->vtable.ref;
    int (*done2)(struct I*) = r2->vtable.done;

    // works only with full r1. which is basically ok.
    while(!done2(r2))
    {
        if (JOIN(A, find_node)(a, *ref2(r2)))
            JOIN(A, insert)(&self, self.copy(ref2(r2)));
        next2(r2);
    }
    /*
    foreach (A, a, it)
        if (JOIN(A, find_node)(b, *it.ref))
            JOIN(A, insert)(&self, self.copy(it.ref));
    */
    return self;
}

static inline A JOIN(A, difference)(A *a, A *b)
{
    A self = JOIN(A, _init_like)(a);
    foreach (A, a, it)
        if (!JOIN(A, find_node)(b, *it.ref))
            JOIN(A, insert)(&self, self.copy(it.ref));
    /*
    A self = JOIN(A, copy)(a);
    foreach(A, b, it)
        JOIN(A, erase)(&self, *it.ref);
    */
    return self;
}

static inline A JOIN(A, symmetric_difference)(A *a, A *b)
{
    A self = JOIN(A, union)(a, b);
    foreach (A, a, it)
        if (JOIN(A, find_node)(b, *it.ref))
            JOIN(A, erase)(&self, *it.ref);
    return self;
}

// different to the shared equal
static inline int JOIN(A, equal)(A *self, A *other)
{
    if (self->size != other->size)
        return 0;
    foreach (A, self, it)
#ifdef CTL_UMAP
    {
        B *found = JOIN(A, find_node)(other, *it.ref);
        if (!found)
            return 0;
        if (self->value_equal)
        {
            if (!self->value_equal(&found->value, it.ref))
                return 0;
        }
#ifdef POD
        else if (memcmp(&found->value, it.ref, sizeof(T)) != 0)
            return 0;
#endif
    }
#else
        if (!JOIN(A, find_node)(other, *it.ref))
            return 0;
#endif
    return 1;
}

#ifdef CTL_UMAP
// std::unordered_map operator== also compares the mapped values.
static inline void JOIN(A, set_value_equal)(A *self, int (*value_equal)(T *, T *))
{
    self->value_equal = value_equal;
}
#endif

static inline void JOIN(A, swap)(A *self, A *other)
{
    A temp = *self;
    *self = *other;
    *other = temp;
}

// i.e. insert_range
static inline A JOIN(A, merge_range)(I *r1, GI *r2)
{
    A self = JOIN(A, copy)(r1->container);
    void (*next2)(struct I*) = r2->vtable.next;
    T* (*ref2)(struct I*) = r2->vtable.ref;
    int (*done2)(struct I*) = r2->vtable.done;

    while (!done2(r2))
    {
        JOIN(A, inserter)(&self, self.copy(ref2(r2)));
        next2(r2);
    }
    return self;
}

static inline A JOIN(A, merge)(A *self, A* other)
{
    return JOIN(A, union)(self, other);
}

// specialize, using our inserter (i.e. replace if different)
// This one changes in place.
static inline void JOIN(A, generate)(A *self, T _gen(void))
{
    size_t size = self->size;
    JOIN(A, clear)(self);
    for (size_t i = 0; i < size; i++)
        JOIN(A, inserter)(self, _gen());
}

// These just insert in-place.
// The STL can be considered broken here, as it relies on the random iteration
// order to keep the rest. We shrink to n.
static inline void JOIN(A, generate_n)(A *self, size_t n, T _gen(void))
{
    JOIN(A, clear)(self);
    for (size_t i = 0; i < n; i++)
    {
        T tmp = _gen();
        JOIN(A, insert)(self, tmp);
    }
}

// non-destructive, returns a copy
static inline A JOIN(A, transform)(A *self, T _unop(T *))
{
    A other = JOIN(A, init_from)(self);
    foreach (A, self, it)
    {
        T copy = self->copy(it.ref);
        T tmp = _unop(&copy);
        JOIN(A, insert)(&other, tmp);
        if (self->free)
            self->free(&copy);
    }
    return other;
}

// transform_it with binop makes no sense with random ordering.

// Drop the uset_T_ prefix for common self-pointer methods via clang's
// __attribute__((overloadable)), automatically when the compiler supports
// it. `free` is intentionally not wrapped: it would collide with the
// standard library free(void*). See docs/overload.md.
#if defined(__has_attribute) && __has_attribute(overloadable)
static inline __attribute__((overloadable)) size_t size(A *self) { return JOIN(A, size)(self); }
static inline __attribute__((overloadable)) int empty(A *self) { return JOIN(A, empty)(self); }
static inline __attribute__((overloadable)) size_t bucket_count(A *self) { return JOIN(A, bucket_count)(self); }
static inline __attribute__((overloadable)) float load_factor(A *self) { return JOIN(A, load_factor)(self); }
static inline __attribute__((overloadable)) void max_load_factor(A *self, float f) { JOIN(A, max_load_factor)(self, f); }
static inline __attribute__((overloadable)) void reserve(A *self, size_t n) { JOIN(A, reserve)(self, n); }
static inline __attribute__((overloadable)) void rehash(A *self, size_t n) { JOIN(A, rehash)(self, n); }
static inline __attribute__((overloadable)) I begin(A *self) { return JOIN(A, begin)(self); }
static inline __attribute__((overloadable)) I end(A *self) { return JOIN(A, end)(self); }
static inline __attribute__((overloadable)) void insert(A *self, T value) { JOIN(A, insert)(self, value); }
static inline __attribute__((overloadable)) void erase(A *self, T value) { JOIN(A, erase)(self, value); }
static inline __attribute__((overloadable)) I find(A *self, T value) { return JOIN(A, find)(self, value); }
static inline __attribute__((overloadable)) size_t count(A *self, T value) { return JOIN(A, count)(self, value); }
static inline __attribute__((overloadable)) bool contains(A *self, T value) { return JOIN(A, contains)(self, value); }
static inline __attribute__((overloadable)) void clear(A *self) { JOIN(A, clear)(self); }
static inline __attribute__((overloadable)) A copy(A *self) { return JOIN(A, copy)(self); }
static inline __attribute__((overloadable)) void swap(A *self, A *other) { JOIN(A, swap)(self, other); }
#endif
#if defined CTL_UMAP && defined INCLUDE_ALGORITHM
#include <ctl/algorithm.h>
#endif

#undef POD
#ifndef HOLD
#undef A
#undef B
#undef I
#undef GI
#undef T
#else
#undef HOLD
#endif
#undef CTL_USET
#undef CTL_USET_STATIC_HASH
#undef CTL_USET_HASH
#undef CTL_USET_INDEXED
#undef CTL_USET_IDX

#ifdef USE_INTERNAL_VERIFY
#undef USE_INTERNAL_VERIFY
#endif
