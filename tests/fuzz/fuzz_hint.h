/* A non-POD element type for the fuzz harnesses: an int on the heap, so
   that LeakSanitizer and ASan catch missing or double copy/free calls.
   SPDX-License-Identifier: MIT */
#ifndef FUZZ_HINT_H
#define FUZZ_HINT_H

#include <stdlib.h>

typedef struct
{
    int *p;
} hint;

static inline hint hint_mk(int v)
{
    hint h;
    h.p = (int *)malloc(sizeof(int));
    *h.p = v;
    return h;
}

static inline void hint_free(hint *h)
{
    free(h->p);
    h->p = NULL;
}

static inline hint hint_copy(hint *h)
{
    return hint_mk(*h->p);
}

static inline int hint_compare(hint *a, hint *b)
{
    return *a->p < *b->p;
}

static inline int hint_equal(hint *a, hint *b)
{
    return *a->p == *b->p;
}

/* postfix increment for iota: returns a copy of the old value */
static inline hint hint_inc(hint *h)
{
    hint old = hint_mk(*h->p);
    (*h->p)++;
    return old;
}

#endif
