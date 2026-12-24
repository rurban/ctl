/* Non-POD element types for the harnesses: an int key owned on the heap
   (plus a plain int value), with copy/free/compare to exercise ownership.
   SPDX-License-Identifier: MIT */
#ifndef FUZZ_OWN_H
#define FUZZ_OWN_H

#include <stdlib.h>

typedef struct
{
    int *k;
    int v;
} own;

static inline own own_make(int k, int v)
{
    own o;
    o.k = (int *)malloc(sizeof(int));
    *o.k = k;
    o.v = v;
    return o;
}
/* a lookup key borrowing *kp, never freed */
static inline own own_borrow(int *kp)
{
    own o;
    o.k = kp;
    o.v = 0;
    return o;
}
static inline void own_free(own *o)
{
    free(o->k);
    o->k = NULL;
}
static inline own own_copy(own *o)
{
    return own_make(*o->k, o->v);
}
static inline int own_less(own *a, own *b)
{
    return *a->k < *b->k;
}
static inline int own_key_equal(own *a, own *b)
{
    return *a->k == *b->k;
}
static inline int own_mod3(own *a)
{
    return *a->k % 3 == 0;
}
static inline int int_mod3(int *a)
{
    return *a % 3 == 0;
}

/* POD key/value pair ordered by key */
typedef struct
{
    int key;
    int value;
} intint;

static inline intint intint_make(int k, int v)
{
    intint p;
    p.key = k;
    p.value = v;
    return p;
}
static inline int intint_less(intint *a, intint *b)
{
    return a->key < b->key;
}
static inline int intint_mod3(intint *a)
{
    return a->key % 3 == 0;
}

#endif
