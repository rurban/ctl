/* List containers are implemented as doubly-linked lists
   SPDX-License-Identifier: MIT
 */

#ifndef T
#error "Template type T undefined for <ctl/list.h>"
#endif

#define CTL_LIST
#define A JOIN(list, T)
#define B JOIN(A, node)
#define I JOIN(A, it)
#define GI JOIN(A, it)

#include <ctl/ctl.h>

typedef struct B
{
    struct B *next;
    struct B *prev;
    T value;
} B;

typedef struct A
{
    B *head;
    B *tail;
    size_t size;
    void (*free)(T *);
    T (*copy)(T *);
    int (*compare)(T *, T *); // 2-way operator<
    int (*equal)(T *, T *);
} A;

#include <ctl/bits/iterator_vtable.h>

typedef struct I
{
    CTL_B_ITER_FIELDS;
} I;

#include <ctl/bits/iterators.h>

typedef int (*JOIN(A, compare_fn))(T *, T *);

static inline T *JOIN(A, front)(A *self)
{
    return self->head ? &self->head->value : NULL;
}

static inline T *JOIN(A, back)(A *self)
{
    return self->tail ? &self->tail->value : NULL;
}

static inline I JOIN(I, iter)(A *self, B *node);

static inline I JOIN(A, begin)(A *self)
{
    return JOIN(I, iter)(self, self->head);
}

static inline I JOIN(A, end)(A *self)
{
    return JOIN(I, iter)(self, NULL);
}

static inline int JOIN(I, done)(I *iter)
{
    return iter->node == iter->end;
}

static inline B *JOIN(B, next)(B *node)
{
    return node->next;
}

static inline void JOIN(I, next)(I *iter)
{
    if (LIKELY(iter->node))
    {
        iter->node = iter->node->next;
        if (iter->node)
            iter->ref = &iter->node->value;
    }
}

// from end() (NULL) to the last element
static inline void JOIN(I, prev)(I *iter)
{
    iter->node = LIKELY(iter->node) ? iter->node->prev : iter->container->tail;
    if (iter->node)
        iter->ref = &iter->node->value;
}

static inline void JOIN(I, range)(I *first, I *last)
{
    last->end = first->end = last->node;
}

static inline void JOIN(I, set_done)(I *iter)
{
    iter->node = iter->end;
}

static inline void JOIN(I, set_pos)(I *iter, I *other)
{
    iter->node = other->node;
}

static inline void JOIN(I, set_end)(I *iter, I *last)
{
    iter->end = last->node;
}

static inline T *JOIN(I, ref)(I *iter)
{
    return &iter->node->value;
}

static inline I *JOIN(I, advance)(I *self, long i);

// the only way to keep the iter struct intact
static inline I *JOIN(I, advance)(I *iter, long i)
{
    A *a = iter->container;
    B *node = iter->node;
    if (UNLIKELY(i < 0))
    {
        // move back from the node (from end() if NULL). NULL before begin
        for (long j = 0; j < -i; j++)
        {
            node = node ? node->prev : a->tail;
            if (!node)
                return NULL;
        }
        iter->node = node;
        iter->ref = &node->value;
        return iter;
    }
    for (long j = 0; node != NULL && j < i; j++)
        node = node->next;
    iter->node = node;
    if (LIKELY(node))
        iter->ref = &node->value;
    return iter;
}

// move the range end by n nodes. Unchanged if the new end would leave
// [node, list end] (end NULL is the list end).
static inline void JOIN(I, advance_end)(I *iter, long n)
{
    B *end = iter->end;
    if (n >= 0)
    {
        for (long i = 0; i < n; i++)
        {
            if (!end)
                return;
            end = end->next;
        }
    }
    else
    {
        for (long i = 0; i < -n; i++)
        {
            if (end == iter->node)
                return;
            end = end ? end->prev : iter->container->tail;
        }
    }
    iter->end = end;
}

static inline long JOIN(I, distance)(I *iter, I *other)
{
    long d = 0;
    if (UNLIKELY(iter == other || iter->node == other->node))
        return 0;
    B *i = iter->node;
    for (; i != NULL && i != other->node; d++)
        i = i->next;
    if (i == other->node)
        return d;
    // other before self, negative result. in STL undefined
    return -1L;
}

static inline size_t JOIN(I, index)(I *iter)
{
    I begin = JOIN(A, begin)(iter->container);
    return (size_t)JOIN(I, distance)(&begin, iter);
}

static inline size_t JOIN(I, distance_range)(I *range)
{
    size_t d = 0;
    B *n = range->node;
    if (n == range->end)
        return 0;
    for (; n != NULL && n != range->end; d++)
        n = n->next;
    return d;
}

static inline void JOIN(A, disconnect)(A *self, B *node)
{
    ASSERT(self->size);
    if (node == self->tail)
        self->tail = self->tail->prev;
    if (node == self->head)
        self->head = self->head->next;
    if (node->prev)
        node->prev->next = node->next;
    if (node->next)
        node->next->prev = node->prev;
    node->prev = node->next = NULL;
    self->size--;
}

// forwards for algorithm
static inline A JOIN(A, copy)(A *self);
static inline A JOIN(A, init_from)(A *copy);
static inline void JOIN(A, push_back)(A *self, T value);
static inline I JOIN(A, find)(A *self, T key);
static inline A *JOIN(A, move_range)(I *range, A *out);
#ifdef USE_INTERNAL_VERIFY
static inline void JOIN(A, verify)(A *self);
#endif

#include <ctl/bits/container.h>

static inline I JOIN(I, iter)(A *self, B *node)
{
    static I zero;
    I iter = zero;
    iter.node = node;
    if (LIKELY(node))
        iter.ref = &node->value;
    // iter.end = NULL;
    iter.container = self;
    //iter.vtable = { JOIN(I, next), JOIN(I, ref), JOIN(I, done) };
    iter.vtable.next = JOIN(I, next);
    iter.vtable.ref = JOIN(I, ref);
    iter.vtable.done = JOIN(I, done);
    return iter;
}

static inline A JOIN(A, init)(void)
{
    static A zero;
    A self = zero;
#ifdef POD
    self.copy = JOIN(A, implicit_copy);
    _JOIN(A, _set_default_methods)(&self);
#else
    self.free = JOIN(T, free);
    self.copy = JOIN(T, copy);
#endif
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
    self.compare = copy->compare;
    self.equal = copy->equal;
    return self;
}

static inline B *JOIN(B, init)(T value)
{
    B *self = (B *)malloc(sizeof(B));
    self->prev = self->next = NULL;
    self->value = value;
    return self;
}

static inline int JOIN(A, connect_after)(A *self, B *position, B *node);

/* LCOV_EXCL_START needs max_size nodes */
// the list is full: the node is not linked but freed, with its value
static inline int JOIN(A, _drop_node)(A *self, B *node)
{
    ASSERT(!"list max_size exceeded");
    if (self->free)
        self->free(&node->value);
    free(node);
    return 0;
}
/* LCOV_EXCL_STOP */

// returns 0 if the list is full. Then the node is freed.
static inline int JOIN(A, connect_before)(A *self, B *position, B *node)
{
    if (position == NULL && !JOIN(A, empty)(self)) // before end()
        return JOIN(A, connect_after)(self, self->tail, node);
    else if (JOIN(A, empty)(self))
    {
        self->head = self->tail = node;
        self->size++;
    }
    else if (LIKELY(self->size < JOIN(A, max_size)()))
    {
        node->next = position;
        node->prev = position->prev;
        if (position->prev)
            position->prev->next = node;
        position->prev = node;
        if (position == self->head)
            self->head = node;
        self->size++;
    }
    else
        return JOIN(A, _drop_node)(self, node); /* LCOV_EXCL_LINE */
    return 1;
}

static inline void JOIN(A, push_front)(A *self, T value)
{
    B *node = JOIN(B, init)(value);
    JOIN(A, connect_before)(self, self->head, node);
}

static inline void JOIN(A, transfer_before)(A *self, A *other, B *position, B *node)
{
    if (LIKELY(other->size))
        JOIN(A, disconnect)(other, node);
    JOIN(A, connect_before)(self, position, node);
}

static inline void JOIN(A, erase_node)(A *self, B *node)
{
    if (LIKELY(self->size))
        JOIN(A, disconnect)(self, node);
    if (self->free)
        self->free(&node->value);
    free(node);
}

static inline void JOIN(A, erase)(I *it)
{
    if (LIKELY(it->node))
        JOIN(A, erase_node)(it->container, it->node);
#ifdef USE_INTERNAL_VERIFY
    JOIN(A, verify)(it->container);
#endif
}

static inline void JOIN(A, pop_back)(A *self)
{
    JOIN(A, erase_node)(self, self->tail);
}

static inline void JOIN(A, pop_front)(A *self)
{
    JOIN(A, erase_node)(self, self->head);
}

static inline I *JOIN(A, insert)(I *pos, T value)
{
    B *node = JOIN(B, init)(value);
    if (!JOIN(A, connect_before)(pos->container, pos->node, node))
        return pos; /* LCOV_EXCL_LINE */
    pos->node = node;
    pos->ref = &node->value;
#ifdef USE_INTERNAL_VERIFY
    JOIN(A, verify)(pos->container);
#endif
    return pos;
}

static inline void JOIN(A, clear)(A *self)
{
    while (!JOIN(A, empty)(self))
        JOIN(A, pop_back)(self);
}

static inline void JOIN(A, free)(A *self)
{
    JOIN(A, compare_fn) compare = self->compare;
    JOIN(A, compare_fn) equal = self->equal;
    JOIN(A, clear)(self);
    *self = JOIN(A, init)();
    self->compare = compare;
    self->equal = equal;
}

static inline int JOIN(A, connect_after)(A *self, B *position, B *node)
{
    if (JOIN(A, empty)(self))
    {
        self->head = self->tail = node;
        self->size++;
    }
    else if (LIKELY(self->size < JOIN(A, max_size)()))
    {
        node->prev = position;
        node->next = position->next;
        if (position->next)
            position->next->prev = node;
        position->next = node;
        if (position == self->tail)
            self->tail = node;
        self->size++;
    }
    else
        return JOIN(A, _drop_node)(self, node); /* LCOV_EXCL_LINE */
    return 1;
}

static inline void JOIN(A, push_back)(A *self, T value)
{
    B *node = JOIN(B, init)(value);
    JOIN(A, connect_after)(self, self->tail, node);
}

static inline void JOIN(A, resize)(A *self, size_t size, T value)
{
    if (LIKELY(size != self->size && size < JOIN(A, max_size)()))
        while (size != self->size)
            (size < self->size) ? JOIN(A, pop_back)(self) : JOIN(A, push_back)(self, self->copy(&value));
    if (self->free)
        self->free(&value);
}

static inline A JOIN(A, copy)(A *self)
{
    A other = JOIN(A, init_from)(self);
    for (B *node = self->head; node; node = node->next)
        JOIN(A, push_back)(&other, self->copy(&node->value));
    return other;
}

static inline void JOIN(A, assign)(A *self, size_t size, T value)
{
    JOIN(A, resize)(self, size, self->copy(&value));
    list_foreach_ref(A, self, it)
    {
#ifndef POD
        if (self->free)
            self->free(it.ref);
#endif
        *it.ref = self->copy(&value);
    }
    FREE_VALUE(self, value);
}

static inline void JOIN(A, assign_range)(A *self, T *from, T *last)
{
    JOIN(A, clear)(self);
    for (; from != last; from++)
        JOIN(A, push_back)(self, self->copy(from));
}

static inline void JOIN(A, assign_generic)(A *self, GI *range)
{
    //A *other = range->container;
    B *node;
    void (*next2)(struct I*) = range->vtable.next;
    T* (*ref2)(struct I*) = range->vtable.ref;
    int (*done2)(struct I*) = range->vtable.done;

    JOIN(A, clear)(self);
    while (!done2(range))
    {
        node = JOIN(B, init)(self->copy(ref2(range)));
        JOIN(A, connect_after)(self, self->tail, node);
        next2(range);
    }
}

static inline void JOIN(A, reverse)(A *self)
{
    if (self->size < 2)
        return;
    B *tail = self->tail;
    B *head = self->head;
    B *node = self->head;
    while (node)
    {
        B *next = node->next;
        B *prev = node->prev;
        node->prev = next;
        node->next = prev;
        node = next;
    }
    self->tail = head;
    self->head = tail;
#ifdef USE_INTERNAL_VERIFY
    JOIN(A, verify)(self);
#endif
}

static inline size_t JOIN(A, remove)(A *self, T value)
{
    size_t erased = 0;
    B *node = self->head;
    while (node)
    {
        B *next = node->next;
        if (JOIN(A, _equal)(self, &node->value, &value))
        {
            JOIN(A, erase_node)(self, node);
            erased++;
        }
        node = next;
    }
    FREE_VALUE(self, value);
    return erased;
}

static inline I *JOIN(A, emplace)(I *pos, T *value)
{
    A *self = pos->container;
    B *node = JOIN(B, init)(self->copy(value));
    if (!JOIN(A, connect_before)(self, pos->node, node))
        return pos; /* LCOV_EXCL_LINE */
    // like insert: pos points to the new element
    pos->node = node;
    pos->ref = &node->value;
    return pos;
}

static inline B *JOIN(A, emplace_front)(A *self, T *value)
{
    B *node = JOIN(B, init)(self->copy(value));
    JOIN(A, connect_before)(self, self->head, node);
    // FIXME return iter
    return self->head;
}

static inline B *JOIN(A, emplace_back)(A *self, T *value)
{
    B *node = JOIN(B, init)(self->copy(value));
    JOIN(A, connect_after)(self, self->tail, node);
    // FIXME return iter
    return self->tail;
}

static inline I *JOIN(A, insert_count)(I *pos, size_t count, T value)
{
    A *self = pos->container;
    B *first = NULL;
    for (size_t i = 0; i < count; i++)
    {
        B *node = JOIN(B, init)(self->copy(&value));
        if (!(pos->node ? JOIN(A, connect_before)(self, pos->node, node)
                        : JOIN(A, connect_after)(self, self->tail, node)))
            break; /* LCOV_EXCL_LINE */
        if (!first)
            first = node;
    }
    if (self->free)
        self->free(&value);
    // pos points to the first inserted element, or stays if none
    if (first)
    {
        pos->node = first;
        pos->ref = &first->value;
    }
    return pos;
}

static inline I *JOIN(A, insert_range)(I *pos, I *range)
{
    B *node = range->node;
    A *self = pos->container;
    B *first = NULL;
    while (node != range->end)
    {
        B *copy = JOIN(B, init)(self->copy(&node->value));
        if (!(pos->node ? JOIN(A, connect_before)(self, pos->node, copy)
                        : JOIN(A, connect_after)(self, self->tail, copy)))
            break; /* LCOV_EXCL_LINE */
        if (!first)
            first = copy;
        node = node->next;
    }
    // pos points to the first inserted element, or stays if none
    if (first)
    {
        pos->node = first;
        pos->ref = &first->value;
    }
    return pos;
}

static inline void JOIN(A, insert_generic)(I *pos, GI *range)
{
    void (*next)(struct I*) = range->vtable.next;
    T* (*ref)(struct I*) = range->vtable.ref;
    int (*done)(struct I*) = range->vtable.done;

    A *self = pos->container;
    if (range->container == self)
        return;
    if (!pos->node)
    {
        while (!done(range))
        {
            JOIN(A, connect_after)(self, self->tail, JOIN(B, init)(self->copy(ref(range))));
            next(range);
        }
    }
    else
    {
        while (!done(range))
        {
            JOIN(A, connect_before)(self, pos->node, JOIN(B, init)(self->copy(ref(range))));
            next(range);
        }
    }
}

static inline size_t JOIN(A, remove_if)(A *self, int _match(T *))
{
    if (!self->size)
        return 0;
    size_t erases = 0;
    B *node = self->head;
    while (node)
    {
        B *next = node->next;
        if (_match(&node->value))
        {
            JOIN(A, erase_node)(self, node);
            erases++;
        }
        node = next;
    }
    return erases;
}

static inline size_t JOIN(A, erase_if)(A *self, int _match(T *))
{
    return JOIN(A, remove_if)(self, _match);
}

static inline I *JOIN(A, erase_range)(I *range)
{
    B *node = range->node;
    A *self = range->container;
    while (node != range->end)
    {
        B *next = node->next;
        JOIN(A, erase_node)(self, node);
        node = next;
    }
    return range;
}

static inline void JOIN(A, erase_generic)(A* self, GI *range)
{
    void (*next)(struct I*) = range->vtable.next;
    T* (*ref)(struct I*) = range->vtable.ref;
    int (*done)(struct I*) = range->vtable.done;

    if (range->container == self)
        return;
    while (!done(range))
    {
        // remove() consumes its value: pass a copy, the range is not ours
        JOIN(A, remove)(self, self->copy(ref(range)));
        next(range);
    }
}

static inline void JOIN(A, swap)(A *self, A *other)
{
    A temp = *self;
    *self = *other;
    *other = temp;
}

// FIXME return B*
static inline void JOIN(A, splice)(I *pos, A *other)
{
    A *self = pos->container;
    if (self->size == 0 && pos->node == NULL)
        JOIN(A, swap)(self, other);
    else if (other->size)
    {
        B *node = other->head;
        B *next;
        while (node)
        {
            next = node->next;
            JOIN(A, transfer_before)(self, other, pos->node, node);
            node = next;
        }
    }
}

static inline void JOIN(A, splice_it)(I *pos, I *first2)
{
    A *self = pos->container;
    A *other = first2->container;
    if (LIKELY(first2->node))
        JOIN(A, transfer_before)(self, other, pos->node, first2->node);
}

static inline void JOIN(A, splice_range)(I *pos, I *range2)
{
    A *self = pos->container;
    A *other = range2->container;
    if (UNLIKELY(self->size == 0 && pos->node == NULL && range2->node == other->head && range2->end == NULL))
        JOIN(A, swap)(self, other);
    else if (other->size)
    {
        B *node = range2->node;
        B *next;
        while (node != range2->end)
        {
            next = node->next;
            JOIN(A, transfer_before)(self, other, pos->node, node);
            node = next;
        }
    }
}

// only needed for merge, move and iter_swap (shuffle)
static inline void JOIN(A, transfer_after)(A *self, A *other, B *position, B *node)
{
    ASSERT(other->size);
    JOIN(A, disconnect)(other, node);
    JOIN(A, connect_after)(self, position, node);
}

//#ifdef DEBUG
//void p_lst(A *a)
//{
//    list_foreach_ref(A, a, it) printf("%d ", *it.ref->value);
//    printf("\n");
//}
//#endif

// swaps the positions of the two nodes (in the same or in two lists).
// The iters keep their positions, so afterwards iter1 points to node2.
static inline void JOIN(A, iter_swap)(I *iter1, I *iter2)
{
    A* self = iter1->container;
    A* other = iter2->container;
    B* node1 = iter1->node;
    B* node2 = iter2->node;
    ASSERT(node1);
    ASSERT(node2);
    if (node1 == node2)
        return;
    if (node1->next == node2)
        JOIN(A, transfer_before)(self, self, node1, node2);
    else if (node2->next == node1)
        JOIN(A, transfer_before)(self, self, node2, node1);
    else
    {
        B *prev1 = node1->prev, *next1 = node1->next;
        B *prev2 = node2->prev, *next2 = node2->next;
        JOIN(A, disconnect)(self, node1);
        JOIN(A, disconnect)(other, node2);
        if (next2)
            JOIN(A, connect_before)(other, next2, node1);
        else
            JOIN(A, connect_after)(other, prev2, node1);
        if (next1)
            JOIN(A, connect_before)(self, next1, node2);
        else
            JOIN(A, connect_after)(self, prev1, node2);
    }
    iter1->node = node2;
    iter1->ref = &node2->value;
    iter2->node = node1;
    iter2->ref = &node1->value;
#ifdef USE_INTERNAL_VERIFY
    JOIN(A, verify)(self);
    if (self != other)
        JOIN(A, verify)(other);
#endif
}

// move elements from range to the end of out. range is left empty, as with
// the other containers.
static inline A *JOIN(A, move_range)(I *range, A *out)
{
    A *self = range->container;
    B *node = range->node;
    while (node != range->end)
    {
        B *next = node->next;
        JOIN(A, transfer_after)(out, self, out->tail, node);
        node = next;
    }
    range->node = range->end;
    range->ref = range->end ? &range->end->value : NULL;
    return out;
}

static inline void JOIN(A, merge)(A *self, A *other)
{
    CTL_ASSERT_COMPARE;
    if (JOIN(A, empty)(self))
        JOIN(A, swap)(self, other);
    else
    {
        for (B *node = self->head; node; node = node->next)
            while (!JOIN(A, empty)(other) && !self->compare(&node->value, &other->head->value))
                JOIN(A, transfer_before)(self, other, node, other->head);
        // Remainder.
        while (!JOIN(A, empty)(other))
            JOIN(A, transfer_after)(self, other, self->tail, other->head);
    }
}

static inline void JOIN(A, sort)(A *self)
{
    if (LIKELY(self->size > 1))
    {
        A carry = JOIN(A, init_from)(self);
        A temp[64];
        for (size_t i = 0; i < len(temp); i++)
            temp[i] = JOIN(A, init_from)(self);
        A *fill = temp;
        A *counter = NULL;
        do
        {
            JOIN(A, transfer_before)(&carry, self, carry.head, self->head);
            for (counter = temp; counter != fill && !JOIN(A, empty)(counter); counter++)
            {
                JOIN(A, merge)(counter, &carry);
                JOIN(A, swap)(&carry, counter);
            }
            JOIN(A, swap)(&carry, counter);
            if (counter == fill)
                fill++;
        } while (!JOIN(A, empty)(self));
        for (counter = temp + 1; counter != fill; counter++)
            JOIN(A, merge)(counter, counter - 1);
        JOIN(A, swap)(self, fill - 1);
    }
}

static inline I JOIN(A, unique_range)(I *range)
{
    JOIN(A, it) prev = *range;
    if (JOIN(I, done)(range))
        return prev;
    A *self = range->container;
    B *node = prev.node->next;
    while (node != range->end)
    {
        B *next = node->next;
        if (JOIN(A, _equal)(self, &prev.node->value, &node->value))
            JOIN(A, erase_node)(self, node);
        else
            prev.node = node;
        node = next;
    }
    prev.ref = &prev.node->value;
    range->node = range->end;
    JOIN(I, next)(&prev);
    return prev;
}

static inline void JOIN(A, unique)(A *self)
{
    B *node = self->head;
    while (node)
    {
        B *next = node->next;
        if (next != NULL && JOIN(A, _equal)(self, &node->value, &next->value))
            JOIN(A, erase_node)(self, next); // keep the first of equal runs
        else
            node = next;
    }
}

static inline I JOIN(A, find)(A *self, T key)
{
    list_foreach_ref(A, self, it)
    {
        if (JOIN(A, _equal)(self, it.ref, &key))
            return it;
    }
    return JOIN(A, end)(self);
}

// O(n) without i (n/2 * n/2)
// (with i: O(n + n/2))
static inline void JOIN(A, shuffle)(A *self)
{
#ifdef DEBUG
    size_t n = self->size - 1;
    size_t i = 0; // the slower but safer variant. for DEBUG only
    I iter = JOIN(A, begin)(self);
    while (iter.node != NULL && n > 1)
    {
        size_t pick = rand() % n;
        LOG("swap i=%lu, n=%lu with pick=%lu\n", i, n, pick);
        if (pick)
        {
            //I iter2 = JOIN(A, begin)(self);
            I iter2 = iter;
            assert(i + pick < self->size);
            JOIN(I, advance)(&iter2, pick);
            if (iter2.node)
                JOIN(A, iter_swap)(&iter, &iter2);
            else
                { LOG(" .. wrong pick\n"); }
#ifdef DEBUG
            //p_lst(self);
#endif
        }
        i++;
        n--;
        n--;
        iter.node = iter.node->next;
    }
#else
    size_t n = self->size - 1;
    I iter = JOIN(A, begin)(self);
    while (iter.node != NULL && n > 1)
    {
        size_t pick = rand() % n;
        if (pick)
        {
            I iter2 = iter;
            JOIN(I, advance)(&iter2, pick);
            if (iter2.node) // iter keeps its position, now at iter2's node
                JOIN(A, iter_swap)(&iter, &iter2);
        }
        n--; n--;
        iter.node = iter.node->next;
    }
#endif
#ifdef USE_INTERNAL_VERIFY
    JOIN(A, verify)(self);
#endif
}

#ifdef USE_INTERNAL_VERIFY
// TODO check prev and tail pointers, also size.
static inline void JOIN(B, verify_size)(A *self)
{
    size_t size = self->size;
    if (!size)
    {
        assert(!self->head);
        assert(!self->tail);
    }
    else
    {
        assert(self->head);
        assert(self->tail);
        assert(!self->head->prev);
        assert(!self->tail->next);
        if (size == 1)
        {
            assert(self->head == self->tail);
            assert(!self->head->next);
            assert(!self->tail->prev);
        }
    }
}

static inline void JOIN(A, verify)(A *self)
{
    B *slow, *fast, *prev;
    slow = fast = prev = self->head;
    JOIN(B, verify_size)(self); // and head
    // verify prev and cycles
    while (slow && fast && fast->next) {
        slow = slow->next;
        fast = fast->next->next;
        assert (slow != fast); // cycle
        assert (prev == slow->prev);
        prev = prev->next;
    }
    // verify tail
    while (slow)
    {
        prev = slow;
        slow = slow->next;
    }
    assert(prev == self->tail);
}
#endif

#undef POD
#undef NOT_INTEGRAL
#undef T
#undef A
#undef B
#undef I
#undef GI
#undef CTL_LIST
