/* red-black tree from set.h with a key-value struct as T
   SPDX-License-Identifier: MIT */

#ifndef T
#error "Template struct type T undefined for <ctl/map.h>"
#endif

#include <ctl/ctl.h>

// TODO C++17: try_emplace, merge

#define CTL_MAP
#define HOLD
#define C map
#define set map
#define _set _map
#include <ctl/set.h>

// Returns the stored pair with the key of the given pair, or NULL (asserting)
// if missing. The key is borrowed, not freed.
static inline T *JOIN(A, at)(A *self, T key)
{
    B *node = JOIN(A, find_node)(self, key);
    ASSERT(node || !"map.at: key not found");
    return node ? &node->value : NULL;
}

// Inserts key, or replaces the stored pair with an equivalent key (freeing
// it). Works with 2-way and 3-way compare. Takes ownership of key.
static inline I JOIN(A, insert_or_assign_found)(A *self, T key, int *foundp)
{
    B *node = JOIN(A, find_node)(self, key);
    *foundp = node != NULL;
    if (!node)
        return JOIN(I, iter)(self, JOIN(A, insert)(self, key));
#ifndef POD
    if (self->free)
        self->free(&node->value);
#endif
    node->value = key;
    return JOIN(I, iter)(self, node);
}

static inline I JOIN(A, insert_or_assign)(A *self, T key)
{
    int found;
    return JOIN(A, insert_or_assign_found)(self, key, &found);
}

#undef _set
#undef set
#undef T
#undef A
#undef B
#undef I
#undef GI
#undef CTL_SET
#undef CTL_MAP
#undef POD
#undef NOT_INTEGRAL
