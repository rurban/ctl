/* Packed boolean vector, like std::vector<bool>. SPDX-License-Identifier: MIT */
#ifndef CTL_BVECTOR_H
#define CTL_BVECTOR_H
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <assert.h>

typedef struct bvec
{
    uint64_t *words;
    size_t size, capacity;
} bvec;

/* Iterator over the bits. ref returns the bit value, set writes it. */
typedef struct bvec_it
{
    bvec *container;
    size_t index, end;
} bvec_it;

#define BVEC_BIT(index) (UINT64_C(1) << ((index)&63))

static inline bvec bvec_init(void)
{
    return (bvec){0};
}

/* Like the other CTL init_from: an empty container with the same config (bvec has none). */
static inline bvec bvec_init_from(const bvec *other)
{
    (void)other;
    return bvec_init();
}

static inline int bvec_empty(const bvec *self)
{
    return self->size == 0;
}

static inline size_t bvec_size(const bvec *self)
{
    return self->size;
}

static inline size_t bvec_capacity(const bvec *self)
{
    return self->capacity;
}

/* Largest bit count whose word-rounded capacity still fits a size_t. */
static inline size_t bvec_max_size(const bvec *self)
{
    (void)self;
    return SIZE_MAX & ~(size_t)63;
}

static inline bool bvec_at(const bvec *self, size_t index)
{
    assert(index < self->size);
    return (self->words[index >> 6] >> (index & 63)) & 1u;
}

static inline bool bvec_front(const bvec *self)
{
    return bvec_at(self, 0);
}

static inline bool bvec_back(const bvec *self)
{
    assert(self->size);
    return bvec_at(self, self->size - 1);
}

static inline void bvec_reserve(bvec *self, size_t capacity)
{
    if (capacity > self->capacity)
    {
        size_t words = (capacity + 63) >> 6;
        uint64_t *p = (uint64_t *)realloc(self->words, words * sizeof(*p));
        assert(p);
        for (size_t i = (self->capacity + 63) >> 6; i < words; i++)
            p[i] = 0;
        self->words = p;
        self->capacity = words << 6;
    }
}

static inline void bvec_shrink_to_fit(bvec *self)
{
    size_t words = (self->size + 63) >> 6;
    if (words == 0)
    {
        free(self->words);
        self->words = NULL;
    }
    else if ((words << 6) < self->capacity)
    {
        uint64_t *p = (uint64_t *)realloc(self->words, words * sizeof(*p));
        assert(p);
        self->words = p;
    }
    else
        return;
    self->capacity = words << 6;
}

static inline void bvec_set(bvec *self, size_t index, bool value)
{
    assert(index < self->size);
    if (value)
        self->words[index >> 6] |= BVEC_BIT(index);
    else
        self->words[index >> 6] &= ~BVEC_BIT(index);
}

static inline void bvec_flip_at(bvec *self, size_t index)
{
    assert(index < self->size);
    self->words[index >> 6] ^= BVEC_BIT(index);
}

static inline void bvec_flip(bvec *self)
{
    size_t words = (self->size + 63) >> 6;
    for (size_t i = 0; i < words; i++)
        self->words[i] = ~self->words[i];
}

static inline void bvec_push_back(bvec *self, bool value)
{
    if (self->size == self->capacity)
        bvec_reserve(self, self->capacity ? self->capacity * 2 : 64);
    self->size++;
    bvec_set(self, self->size - 1, value);
}

static inline void bvec_emplace_back(bvec *self, bool value)
{
    bvec_push_back(self, value);
}

static inline void bvec_pop_back(bvec *self)
{
    assert(self->size);
    self->size--;
    self->words[self->size >> 6] &= ~BVEC_BIT(self->size);
}

/* Fill bits [from, to) with value. */
static inline void bvec__fill(bvec *self, size_t from, size_t to, bool value)
{
    for (; from < to && (from & 63); from++)
        bvec_set(self, from, value);
    for (; from + 64 <= to; from += 64)
        self->words[from >> 6] = value ? ~UINT64_C(0) : 0;
    for (; from < to; from++)
        bvec_set(self, from, value);
}

static inline void bvec_assign(bvec *self, size_t count, bool value)
{
    bvec_reserve(self, count);
    self->size = count;
    bvec__fill(self, 0, count, value);
}

static inline void bvec_resize(bvec *self, size_t count, bool value)
{
    if (count > self->size)
    {
        size_t old = self->size;
        bvec_reserve(self, count);
        self->size = count;
        bvec__fill(self, old, count, value);
    }
    else
        self->size = count;
}

/* Insert value before index (index <= size), shifting the tail up by one. */
static inline void bvec_insert(bvec *self, size_t index, bool value)
{
    assert(index <= self->size);
    if (self->size == self->capacity)
        bvec_reserve(self, self->capacity ? self->capacity * 2 : 64);
    self->size++;
    size_t w = index >> 6, last = (self->size - 1) >> 6;
    uint64_t low = BVEC_BIT(index) - 1;
    uint64_t carry = self->words[w] >> 63;
    self->words[w] = (self->words[w] & low) | ((self->words[w] & ~low) << 1);
    for (size_t i = w + 1; i <= last; i++)
    {
        uint64_t next = self->words[i] >> 63;
        self->words[i] = (self->words[i] << 1) | carry;
        carry = next;
    }
    bvec_set(self, index, value);
}

static inline void bvec_emplace(bvec *self, size_t index, bool value)
{
    bvec_insert(self, index, value);
}

/* Erase the bit at index, shifting the tail down by one. */
static inline void bvec_erase(bvec *self, size_t index)
{
    assert(index < self->size);
    size_t w = index >> 6, last = (self->size - 1) >> 6;
    uint64_t low = BVEC_BIT(index) - 1;
    self->words[w] = (self->words[w] & low) | ((self->words[w] >> 1) & ~low);
    for (size_t i = w + 1; i <= last; i++)
    {
        self->words[i - 1] |= (self->words[i] & 1) << 63;
        self->words[i] >>= 1;
    }
    bvec_pop_back(self);
}

static inline void bvec_assign_range(bvec *self, const bool *from, const bool *last)
{
    size_t n = (size_t)(last - from);
    bvec_reserve(self, n);
    self->size = n;
    for (size_t i = 0; i < n; i++)
        bvec_set(self, i, from[i]);
}

/* Insert [from, last) before index (index <= size). */
static inline void bvec_insert_range(bvec *self, size_t index, const bool *from, const bool *last)
{
    assert(index <= self->size);
    size_t n = (size_t)(last - from), old = self->size;
    if (!n)
        return;
    if (old + n > self->capacity)
    {
        size_t cap = self->capacity ? self->capacity * 2 : 64;
        bvec_reserve(self, cap > old + n ? cap : old + n);
    }
    self->size = old + n;
    for (size_t i = old; i > index; i--)
        bvec_set(self, i - 1 + n, bvec_at(self, i - 1));
    for (size_t i = 0; i < n; i++)
        bvec_set(self, index + i, from[i]);
}

/* Remove all bits matching, returns the number erased. */
static inline size_t bvec_erase_if(bvec *self, int (*match)(bool))
{
    size_t keep = 0, n = self->size;
    for (size_t i = 0; i < n; i++)
    {
        bool b = bvec_at(self, i);
        if (!match(b))
            bvec_set(self, keep++, b);
    }
    self->size = keep;
    return n - keep;
}

static inline void bvec_clear(bvec *self)
{
    self->size = 0;
}

static inline void bvec_free(bvec *self)
{
    free(self->words);
    *self = bvec_init();
}

static inline void bvec_swap(bvec *self, bvec *other)
{
    bvec tmp = *self;
    *self = *other;
    *other = tmp;
}

static inline bvec bvec_copy(const bvec *self)
{
    bvec other = bvec_init();
    bvec_reserve(&other, self->size);
    if (self->size)
        memcpy(other.words, self->words, ((self->size + 63) >> 6) * sizeof(*other.words));
    other.size = self->size;
    return other;
}

static inline int bvec_equal(const bvec *self, const bvec *other)
{
    if (self->size != other->size)
        return 0;
    size_t full = self->size >> 6;
    for (size_t i = 0; i < full; i++)
        if (self->words[i] != other->words[i])
            return 0;
    if (self->size & 63)
    {
        uint64_t mask = BVEC_BIT(self->size) - 1;
        if ((self->words[full] ^ other->words[full]) & mask)
            return 0;
    }
    return 1;
}

/* Iterators */

static inline bvec_it bvec_it_iter(bvec *self, size_t index)
{
    assert(index <= self->size);
    return (bvec_it){self, index, self->size};
}

static inline bvec_it bvec_begin(bvec *self)
{
    return bvec_it_iter(self, 0);
}

static inline bvec_it bvec_end(bvec *self)
{
    return bvec_it_iter(self, self->size);
}

static inline int bvec_it_done(const bvec_it *iter)
{
    return iter->index >= iter->end;
}

static inline void bvec_it_next(bvec_it *iter)
{
    assert(iter->index < iter->end);
    iter->index++;
}

static inline bool bvec_it_ref(const bvec_it *iter)
{
    return bvec_at(iter->container, iter->index);
}

static inline void bvec_it_set(bvec_it *iter, bool value)
{
    bvec_set(iter->container, iter->index, value);
}

static inline void bvec_it_flip(bvec_it *iter)
{
    bvec_flip_at(iter->container, iter->index);
}

static inline size_t bvec_it_index(const bvec_it *iter)
{
    return iter->index;
}

/* Sets iter to [first, last) */
static inline void bvec_it_range(bvec_it *first, bvec_it *last)
{
    first->end = last->end = last->index;
    assert(first->index <= first->end);
}

static inline bvec_it *bvec_it_advance(bvec_it *iter, long i)
{
    if (i < 0 && (size_t)-i > iter->index)
        iter->index = iter->end;
    else if (i > 0 && iter->index + (size_t)i > iter->end)
        iter->index = iter->end;
    else
        iter->index += i;
    return iter;
}

static inline long bvec_it_distance(const bvec_it *iter, const bvec_it *other)
{
    return (long)other->index - (long)iter->index;
}

#undef BVEC_BIT
#endif
