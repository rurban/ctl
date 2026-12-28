/* B-tree set.
   SPDX-License-Identifier: MIT */

#ifndef T
#error "Template type T undefined for <ctl/btree_set.h>"
#endif

#ifndef BTSET_MAX_KEYS
#define BTSET_MAX_KEYS 7
#endif

#if BTSET_MAX_KEYS < 3 || !(BTSET_MAX_KEYS & 1)
#error "BTSET_MAX_KEYS must be an odd integer of at least 3"
#endif

#define CTL_BTSET
#define A JOIN(btset, T)
#define B JOIN(A, node)
#define I JOIN(A, it)
#define GI JOIN(A, it)
#define BTSET_MIN_KEYS (BTSET_MAX_KEYS / 2)

#include <ctl/ctl.h>
#include <stdbool.h>

typedef struct B
{
    size_t count;
    struct B *parent;
    struct B *children[BTSET_MAX_KEYS + 1];
    T keys[BTSET_MAX_KEYS];
    bool leaf;
} B;

typedef struct A
{
    B *root;
    size_t size;
    void (*free)(T *);
    T (*copy)(T *);
    int (*compare)(T *, T *);
    int (*equal)(T *, T *);
} A;

#include <ctl/bits/iterator_vtable.h>

// A position is a node and a slot in it, as std::set and absl::btree_set.
// node == NULL is the end position. end is the ref of the range end,
// NULL for the container end. next and prev are O(1) amortized.
typedef struct I
{
    struct JOIN(I, vtable_t) vtable;
    T *ref;
    A *container;
    T *end;
    B *node;
    size_t slot;
} I;

static inline B *JOIN(B, leftmost)(B *node)
{
    while (node && !node->leaf)
        node = node->children[0];
    return node;
}

static inline B *JOIN(B, rightmost)(B *node)
{
    while (node && !node->leaf)
        node = node->children[node->count];
    return node;
}

// Position of child in its parent's children.
static inline size_t JOIN(B, child_index)(B *child)
{
    size_t i = 0;
    while (child->parent->children[i] != child)
        i++;
    return i;
}

static inline void JOIN(I, set_node)(I *iter, B *node, size_t slot)
{
    iter->node = node;
    iter->slot = slot;
    iter->ref = node ? &node->keys[slot] : NULL;
}

static inline T *JOIN(I, ref)(I *iter)
{
    return iter->ref;
}

static inline int JOIN(I, done)(I *iter)
{
    return iter->ref == iter->end;
}

static inline void JOIN(I, set_done)(I *iter)
{
    // a sub-range end keeps its ref but has no node to continue from
    iter->node = NULL;
    iter->slot = 0;
    iter->ref = iter->end;
}

static inline void JOIN(I, next)(I *iter)
{
    B *node = iter->node;
    if (!node)
        return;
    if (!node->leaf)
    {
        JOIN(I, set_node)(iter, JOIN(B, leftmost)(node->children[iter->slot + 1]), 0);
        return;
    }
    size_t slot = iter->slot + 1;
    while (slot >= node->count && node->parent)
    {
        slot = JOIN(B, child_index)(node);
        node = node->parent;
    }
    JOIN(I, set_node)(iter, slot < node->count ? node : NULL, slot);
}

// From end, moves to the last value. Before the first value, moves to end.
static inline void JOIN(I, prev)(I *iter)
{
    B *node = iter->node;
    if (!node)
    {
        node = JOIN(B, rightmost)(iter->container->root);
        if (node)
            JOIN(I, set_node)(iter, node, node->count - 1);
        return;
    }
    if (!node->leaf)
    {
        node = JOIN(B, rightmost)(node->children[iter->slot]);
        JOIN(I, set_node)(iter, node, node->count - 1);
        return;
    }
    size_t slot = iter->slot;
    while (slot == 0 && node->parent)
    {
        slot = JOIN(B, child_index)(node);
        node = node->parent;
    }
    JOIN(I, set_node)(iter, slot ? node : NULL, slot ? slot - 1 : 0);
}

static inline I JOIN(I, iter)(A *self, B *node, size_t slot)
{
    static I zero;
    I iter = zero;
    iter.container = self;
    JOIN(I, set_node)(&iter, node, slot);
    iter.vtable.next = JOIN(I, next);
    iter.vtable.ref = JOIN(I, ref);
    iter.vtable.done = JOIN(I, done);
    return iter;
}

static inline I JOIN(A, begin)(A *self)
{
    return JOIN(I, iter)(self, JOIN(B, leftmost)(self->root), 0);
}

static inline I JOIN(A, end)(A *self)
{
    return JOIN(I, iter)(self, NULL, 0);
}

#include <ctl/bits/iterators.h>

static inline void JOIN(I, range)(I *first, I *last)
{
    last->end = first->end = last->ref;
}

static inline void JOIN(I, set_pos)(I *iter, I *other)
{
    JOIN(I, set_node)(iter, other->node, other->slot);
}

static inline void JOIN(I, set_end)(I *iter, I *last)
{
    iter->end = last->ref;
}

// Moves i steps, O(i). Stops at end; moving before the first value gives end.
static inline I *JOIN(I, advance)(I *iter, long i)
{
    for (; i > 0 && iter->node && !JOIN(I, done)(iter); i--)
        JOIN(I, next)(iter);
    for (; i < 0; i++)
    {
        JOIN(I, prev)(iter);
        if (!iter->ref) // moved before the first value
            break;
    }
    if (i)
        JOIN(I, set_done)(iter);
    return iter;
}

// Moves the range end n values past the current position, O(n).
static inline void JOIN(I, advance_end)(I *iter, long n)
{
    I last = *iter;
    last.end = NULL;
    JOIN(I, advance)(&last, n);
    iter->end = last.ref;
}

// O(distance)
static inline long JOIN(I, distance)(I *iter, I *other)
{
    long d = 0;
    I it = *iter;
    for (; it.node && it.ref != other->ref; d++)
        JOIN(I, next)(&it);
    if (it.ref == other->ref)
        return d;
    d = 0;
    it = *other;
    for (; it.node && it.ref != iter->ref; d++)
        JOIN(I, next)(&it);
    return -d;
}

static inline size_t JOIN(I, distance_range)(I *range)
{
    size_t d = 0;
    I it = *range;
    for (; it.node && !JOIN(I, done)(&it); d++)
        JOIN(I, next)(&it);
    return d;
}

// Sorted position, O(n).
static inline size_t JOIN(I, index)(I *iter)
{
    I begin = JOIN(A, begin)(iter->container);
    return (size_t)JOIN(I, distance)(&begin, iter);
}

static inline bool JOIN(A, less)(A *self, T *left, T *right)
{
    const int forward = self->compare(left, right);
    const int reverse = self->compare(right, left);
    return forward < 0 || (forward > 0 && reverse == 0);
}

static inline bool JOIN(A, equivalent)(A *self, T *left, T *right)
{
    return self->equal ? self->equal(left, right) : !JOIN(A, less)(self, left, right) && !JOIN(A, less)(self, right, left);
}

static inline B *JOIN(B, init)(bool leaf)
{
    B *node = (B *)calloc(1, sizeof(B));
    if (node)
        node->leaf = leaf;
    return node;
}

static inline T *JOIN(B, find)(A *self, B *node, T *key)
{
    while (node)
    {
        size_t index = 0;
        while (index < node->count && JOIN(A, less)(self, &node->keys[index], key))
            index++;
        if (index < node->count && JOIN(A, equivalent)(self, &node->keys[index], key))
            return &node->keys[index];
        if (node->leaf)
            return NULL;
        node = node->children[index];
    }
    return NULL;
}

static inline T *JOIN(A, find_value)(A *self, T key)
{
    CTL_ASSERT_COMPARE
    return JOIN(B, find)(self, self->root, &key);
}

static inline int JOIN(A, contains)(A *self, T key)
{
    return JOIN(A, find_value)(self, key) != NULL;
}

static inline size_t JOIN(A, count)(A *self, T key)
{
    return JOIN(A, contains)(self, key) ? 1 : 0;
}

static inline T *JOIN(B, nth)(B *node, size_t *index)
{
    if (!node)
        return NULL;
    for (size_t i = 0; i < node->count; i++)
    {
        if (!node->leaf)
        {
            T *value = JOIN(B, nth)(node->children[i], index);
            if (value)
                return value;
        }
        if (*index == 0)
            return &node->keys[i];
        (*index)--;
    }
    return node->leaf ? NULL : JOIN(B, nth)(node->children[node->count], index);
}

static inline T *JOIN(A, at)(A *self, size_t index)
{
    if (index >= self->size)
        return NULL;
    return JOIN(B, nth)(self->root, &index);
}

static inline T *JOIN(A, front)(A *self)
{
    B *node = JOIN(B, leftmost)(self->root);
    return node ? &node->keys[0] : NULL;
}

static inline T *JOIN(A, back)(A *self)
{
    B *node = JOIN(B, rightmost)(self->root);
    return node ? &node->keys[node->count - 1] : NULL;
}

static inline A JOIN(A, init_from)(A *source);
static inline void JOIN(A, clear)(A *self);

#include <ctl/bits/container.h>

static inline A JOIN(A, init)(int _compare(T *, T *))
{
    static A zero;
    A self = zero;
    self.compare = _compare;
#ifdef POD
    self.copy = JOIN(A, implicit_copy);
    _JOIN(A, _set_default_methods)(&self);
#else
    self.free = JOIN(T, free);
    self.copy = JOIN(T, copy);
#endif
    return self;
}

static inline A JOIN(A, init_from)(A *source)
{
    static A zero;
    A self = zero;
#ifdef POD
    self.copy = JOIN(A, implicit_copy);
#else
    self.free = JOIN(T, free);
    self.copy = JOIN(T, copy);
#endif
    self.compare = source->compare;
    self.equal = source->equal;
    return self;
}

static inline void JOIN(B, free)(A *self, B *node)
{
    if (!node)
        return;
    for (size_t i = 0; i <= node->count && !node->leaf; i++)
        JOIN(B, free)(self, node->children[i]);
#ifndef POD
    if (self->free)
        for (size_t i = 0; i < node->count; i++)
            self->free(&node->keys[i]);
#endif
    free(node);
}

static inline void JOIN(A, clear)(A *self)
{
    JOIN(B, free)(self, self->root);
    self->root = NULL;
    self->size = 0;
}

static inline void JOIN(A, free)(A *self)
{
    int (*compare)(T *, T *) = self->compare;
    JOIN(A, clear)(self);
    *self = JOIN(A, init)(compare);
}

static inline void JOIN(B, split_child)(B *parent, size_t index)
{
    B *left = parent->children[index];
    B *right = JOIN(B, init)(left->leaf);
    right->parent = parent;
    right->count = BTSET_MIN_KEYS;
    for (size_t i = 0; i < BTSET_MIN_KEYS; i++)
        right->keys[i] = left->keys[i + BTSET_MIN_KEYS + 1];
    if (!left->leaf)
        for (size_t i = 0; i <= BTSET_MIN_KEYS; i++)
        {
            right->children[i] = left->children[i + BTSET_MIN_KEYS + 1];
            right->children[i]->parent = right;
        }

    left->count = BTSET_MIN_KEYS;
    for (size_t i = parent->count + 1; i > index + 1; i--)
        parent->children[i] = parent->children[i - 1];
    parent->children[index + 1] = right;
    for (size_t i = parent->count; i > index; i--)
        parent->keys[i] = parent->keys[i - 1];
    parent->keys[index] = left->keys[BTSET_MIN_KEYS];
    parent->count++;
}

static inline T *JOIN(B, insert_nonfull)(A *self, B *node, T key)
{
    size_t index = node->count;
    if (node->leaf)
    {
        while (index > 0 && JOIN(A, less)(self, &key, &node->keys[index - 1]))
        {
            node->keys[index] = node->keys[index - 1];
            index--;
        }
        node->keys[index] = key;
        node->count++;
        return &node->keys[index];
    }

    while (index > 0 && JOIN(A, less)(self, &key, &node->keys[index - 1]))
        index--;
    if (node->children[index]->count == BTSET_MAX_KEYS)
    {
        JOIN(B, split_child)(node, index);
        if (JOIN(A, less)(self, &node->keys[index], &key))
            index++;
    }
    return JOIN(B, insert_nonfull)(self, node->children[index], key);
}

static inline T *JOIN(A, insert)(A *self, T key)
{
    CTL_ASSERT_COMPARE
    T *existing = JOIN(A, find_value)(self, key);
    if (existing)
    {
#ifndef POD
        if (self->free)
            self->free(&key);
#endif
        return existing;
    }

    if (!self->root)
    {
        self->root = JOIN(B, init)(true);
        if (!self->root)
            return NULL;
        self->root->keys[0] = key;
        self->root->count = 1;
        self->size = 1;
        return &self->root->keys[0];
    }

    if (self->root->count == BTSET_MAX_KEYS)
    {
        B *root = JOIN(B, init)(false);
        if (!root)
            return NULL;
        root->children[0] = self->root;
        self->root->parent = root;
        JOIN(B, split_child)(root, 0);
        self->root = root;
    }
    T *inserted = JOIN(B, insert_nonfull)(self, self->root, key);
    if (inserted)
        self->size++;
    return inserted;
}

// Moves every value of node into keep, or removes (frees) it when _match.
// Frees the nodes, not the moved values.
static inline size_t JOIN(B, drain)(A *self, B *node, A *keep, int (*_match)(T *))
{
    size_t removed = 0;
    if (!node)
        return 0;
    for (size_t i = 0; i <= node->count; i++)
    {
        if (!node->leaf)
            removed += JOIN(B, drain)(self, node->children[i], keep, _match);
        if (i == node->count)
            break;
        T *value = &node->keys[i];
        if (!_match(value))
            JOIN(A, insert)(keep, *value);
        else
        {
            removed++;
#ifndef POD
            if (self->free)
                self->free(value);
#endif
        }
    }
    free(node);
    return removed;
}

// Merges children[index + 1] and the separator keys[index] into children[index].
static inline void JOIN(B, merge_children)(B *node, size_t index)
{
    B *left = node->children[index];
    B *right = node->children[index + 1];
    left->keys[left->count] = node->keys[index];
    for (size_t i = 0; i < right->count; i++)
        left->keys[left->count + 1 + i] = right->keys[i];
    if (!left->leaf)
        for (size_t i = 0; i <= right->count; i++)
        {
            left->children[left->count + 1 + i] = right->children[i];
            right->children[i]->parent = left;
        }
    left->count += right->count + 1;
    for (size_t i = index; i + 1 < node->count; i++)
    {
        node->keys[i] = node->keys[i + 1];
        node->children[i + 1] = node->children[i + 2];
    }
    node->count--;
    free(right);
}

// Gives children[index] at least BTSET_MIN_KEYS + 1 keys, by rotating one key
// through the separator from a sibling with spare keys, else by merging with a
// sibling. Returns the index of the child now holding its keys.
static inline size_t JOIN(B, fill_child)(B *node, size_t index)
{
    B *child = node->children[index];
    if (index > 0 && node->children[index - 1]->count > BTSET_MIN_KEYS)
    {
        B *left = node->children[index - 1];
        for (size_t i = child->count; i > 0; i--)
            child->keys[i] = child->keys[i - 1];
        child->keys[0] = node->keys[index - 1];
        if (!child->leaf)
        {
            for (size_t i = child->count + 1; i > 0; i--)
                child->children[i] = child->children[i - 1];
            child->children[0] = left->children[left->count];
            child->children[0]->parent = child;
        }
        child->count++;
        node->keys[index - 1] = left->keys[left->count - 1];
        left->count--;
        return index;
    }
    if (index < node->count && node->children[index + 1]->count > BTSET_MIN_KEYS)
    {
        B *right = node->children[index + 1];
        child->keys[child->count] = node->keys[index];
        if (!child->leaf)
        {
            child->children[child->count + 1] = right->children[0];
            child->children[child->count + 1]->parent = child;
            for (size_t i = 0; i < right->count; i++)
                right->children[i] = right->children[i + 1];
        }
        child->count++;
        node->keys[index] = right->keys[0];
        for (size_t i = 0; i + 1 < right->count; i++)
            right->keys[i] = right->keys[i + 1];
        right->count--;
        return index;
    }
    if (index < node->count)
    {
        JOIN(B, merge_children)(node, index);
        return index;
    }
    JOIN(B, merge_children)(node, index - 1);
    return index - 1;
}

// Removes the value equivalent to *key from the subtree of node, descending
// once: every child entered has a spare key, so no underflow travels back up.
// The removed value goes into *out if out, else it is freed.
// node is the root or has more than BTSET_MIN_KEYS keys.
static inline bool JOIN(B, remove)(A *self, B *node, T *key, T *out)
{
    while (1)
    {
        size_t index = 0;
        while (index < node->count && JOIN(A, less)(self, &node->keys[index], key))
            index++;
        if (index < node->count && JOIN(A, equivalent)(self, &node->keys[index], key))
        {
            B *left = node->leaf ? NULL : node->children[index];
            B *right = node->leaf ? NULL : node->children[index + 1];
            if (left && left->count <= BTSET_MIN_KEYS && right->count <= BTSET_MIN_KEYS)
            {
                // no spare key around it: merge it down into left and go on there
                JOIN(B, merge_children)(node, index);
                node = left;
                continue;
            }
            if (out)
                *out = node->keys[index];
#ifndef POD
            else if (self->free)
                self->free(&node->keys[index]);
#endif
            if (node->leaf)
            {
                for (size_t i = index; i + 1 < node->count; i++)
                    node->keys[i] = node->keys[i + 1];
                node->count--;
                return true;
            }
            // replace it by its predecessor or successor, moved up unfreed
            // from the child with a spare key
            bool pred = left->count > BTSET_MIN_KEYS;
            B *leaf = pred ? JOIN(B, rightmost)(left) : JOIN(B, leftmost)(right);
            T moved = leaf->keys[pred ? leaf->count - 1 : 0];
            return JOIN(B, remove)(self, pred ? left : right, &moved, &node->keys[index]);
        }
        if (node->leaf)
            return false;
        if (node->children[index]->count <= BTSET_MIN_KEYS)
            index = JOIN(B, fill_child)(node, index);
        node = node->children[index];
    }
}

// Removes key and puts the stored value into *out, or frees it if !out.
// O(log n). Key is borrowed and not freed.
static inline bool JOIN(A, _remove)(A *self, T *key, T *out)
{
    if (!self->root)
        return false;
    bool removed = JOIN(B, remove)(self, self->root, key, out);
    if (removed)
        self->size--;
    // a merge of its last two children empties the root, also for a missing key
    B *root = self->root;
    if (!root->count)
    {
        self->root = root->leaf ? NULL : root->children[0];
        if (self->root)
            self->root->parent = NULL;
        free(root);
    }
    return removed;
}

// Removes and frees the value equivalent to key. O(log n). Key is borrowed.
static inline bool JOIN(A, erase)(A *self, T key)
{
    CTL_ASSERT_COMPARE
    return JOIN(A, _remove)(self, &key, NULL);
}

// Removes all values matching _match, by rebuilding the tree in one pass.
// Returns the number of removed values.
static inline size_t JOIN(A, erase_if)(A *self, int (*_match)(T *))
{
    if (!self->size)
        return 0;
    A replacement = JOIN(A, init_from)(self);
    replacement.free = self->free;
    replacement.copy = self->copy;
    size_t removed = JOIN(B, drain)(self, self->root, &replacement, _match);
    *self = replacement;
    return removed;
}

// Removes key and returns the stored value without freeing it; the caller owns it.
// Key is borrowed and not freed. Returns a zeroed T and sets *found to false if missing.
static inline T JOIN(A, extract)(A *self, T key, bool *found)
{
    CTL_ASSERT_COMPARE
    static T zero;
    T result = zero;
    bool present = JOIN(A, _remove)(self, &key, &result);
    if (found)
        *found = present;
    return result;
}

// Returns a new set with copies of the values of a and b (as algorithm.h's
// merge). Values of b equivalent to a value in a are not added.
static inline A JOIN(A, copy)(A *self);
static inline A JOIN(A, merge)(A *a, A *b)
{
    A self = JOIN(A, copy)(a);
    if (a == b)
        return self;
    foreach (A, b, it)
        JOIN(A, insert)(&self, self.copy(it.ref));
    return self;
}

// First value not less than key, or greater than key if upper. O(log n).
static inline I JOIN(A, _bound)(A *self, T *key, bool upper)
{
    B *found = NULL;
    size_t slot = 0;
    B *node = self->root;
    while (node)
    {
        size_t index = 0;
        while (index < node->count && (upper ? !JOIN(A, less)(self, key, &node->keys[index])
                                             : JOIN(A, less)(self, &node->keys[index], key)))
            index++;
        if (index < node->count)
        {
            found = node;
            slot = index;
        }
        node = node->leaf ? NULL : node->children[index];
    }
    return JOIN(I, iter)(self, found, slot);
}

// Lookups borrow the key; they never free it.
static inline I JOIN(A, lower_bound)(A *self, T key)
{
    CTL_ASSERT_COMPARE
    return JOIN(A, _bound)(self, &key, false);
}

static inline I JOIN(A, upper_bound)(A *self, T key)
{
    CTL_ASSERT_COMPARE
    return JOIN(A, _bound)(self, &key, true);
}

// Returns the iterator to the value equivalent to key, or end. Key is borrowed.
static inline I JOIN(A, find)(A *self, T key)
{
    CTL_ASSERT_COMPARE
    I it = JOIN(A, _bound)(self, &key, false);
    if (it.ref && !JOIN(A, equivalent)(self, it.ref, &key))
        JOIN(I, set_node)(&it, NULL, 0);
    return it;
}

// Fills lower/upper with the [first,last) range equivalent to key.
static inline void JOIN(A, equal_range)(A *self, T key, I *lower, I *upper)
{
    CTL_ASSERT_COMPARE
    *lower = JOIN(A, _bound)(self, &key, false);
    *upper = *lower;
    if (lower->ref && JOIN(A, equivalent)(self, lower->ref, &key))
        JOIN(I, next)(upper);
}

// Takes ownership of *value. Returns the iterator to the stored value.
static inline I JOIN(A, emplace)(A *self, T *value)
{
    T *stored = JOIN(A, insert)(self, *value);
    if (!stored)
        return JOIN(A, end)(self); /* LCOV_EXCL_LINE */
    return JOIN(A, _bound)(self, stored, false);
}

// The hint is ignored.
static inline I JOIN(A, emplace_hint)(I *pos, T *value)
{
    return JOIN(A, emplace)(pos->container, value);
}

// Inserts copies of the values in range.
static inline void JOIN(A, insert_range)(A *self, I *range)
{
    if (range->container == self)
        return;
    I it = *range;
    for (; it.node && !JOIN(I, done)(&it); JOIN(I, next)(&it))
        JOIN(A, insert)(self, self->copy(it.ref));
}

static inline A JOIN(A, copy)(A *self)
{
    A result = JOIN(A, init_from)(self);
    foreach (A, self, it)
        JOIN(A, insert)(&result, self->copy(it.ref));
    return result;
}

static inline void JOIN(A, swap)(A *left, A *right)
{
    A temporary = *left;
    *left = *right;
    *right = temporary;
}

// Sorted variants of the algorithm.h generate/transform family: values are
// inserted, never written in place. Generated and transformed values are owned.

// Replaces all values by self->size generated values.
static inline void JOIN(A, generate)(A *self, T _gen(void))
{
    size_t count = self->size;
    JOIN(A, clear)(self);
    for (size_t i = 0; i < count; i++)
        JOIN(A, insert)(self, _gen());
}

// Replaces the values of range by as many generated values.
static inline void JOIN(A, generate_range)(I *range, T _gen(void))
{
    A *self = range->container;
    size_t count = JOIN(I, distance_range)(range);
    if (!count)
        return;
    // collect the remaining values, the range removed
    A keep = JOIN(A, init_from)(self);
    keep.free = self->free;
    keep.copy = self->copy;
    size_t index = 0, first = JOIN(I, index)(range);
    foreach (A, self, it)
    {
        if (index < first || index >= first + count)
            JOIN(A, insert)(&keep, self->copy(it.ref));
        index++;
    }
    JOIN(A, clear)(self);
    *self = keep;
    for (size_t i = 0; i < count; i++)
        JOIN(A, insert)(self, _gen());
}

// Inserts count generated values.
static inline void JOIN(A, generate_n)(A *self, size_t count, T _gen(void))
{
    for (size_t i = 0; i < count; i++)
        JOIN(A, insert)(self, _gen());
}

static inline void JOIN(A, generate_n_range)(I *range, size_t count, T _gen(void))
{
    JOIN(A, generate_n)(range->container, count, _gen);
}

// Returns a new set of the transformed values; self is unchanged.
static inline A JOIN(A, transform)(A *self, T _unop(T *))
{
    A other = JOIN(A, init_from)(self);
    foreach (A, self, it)
        JOIN(A, insert)(&other, _unop(it.ref));
    return other;
}

// Inserts the transformed values of range into dest's container.
static inline I JOIN(A, transform_range)(I *range, I dest, T _unop(T *))
{
    for (I it = *range; it.node && !JOIN(I, done)(&it); JOIN(I, next)(&it))
        JOIN(A, insert)(dest.container, _unop(it.ref));
    return dest;
}

static inline I JOIN(A, transform_it_range)(I *range, I *pos, I dest, T _binop(T *, T *))
{
    for (I it = *range; it.node && !JOIN(I, done)(&it) && !JOIN(I, done)(pos); JOIN(I, next)(&it))
    {
        JOIN(A, insert)(dest.container, _binop(it.ref, pos->ref));
        JOIN(I, next)(pos);
    }
    return dest;
}

#ifdef INCLUDE_ALGORITHM
// after all btset methods
#include <ctl/algorithm.h>
#endif

#undef BTSET_MIN_KEYS
#undef BTSET_MAX_KEYS
#undef T
#undef A
#undef B
#undef I
#undef GI
#undef POD
#undef NOT_INTEGRAL
#undef CTL_BTSET
