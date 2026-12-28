/* Arrays that can change in size.
   SPDX-License-Identifier: MIT */

// TODO end of empty vec follows NULL value

#ifndef T
#error "Template type T undefined for <ctl/vector.h>"
#endif

#define CTL_VEC
#define A JOIN(vec, T)
#define I JOIN(A, it)
#define GI JOIN(A, it)

#include <assert.h>
#include <ctl/ctl.h>
#include <string.h>

// only for short strings, not vec_uint8_t
#ifndef MUST_ALIGN_16
#define MUST_ALIGN_16(T) 0
#define INIT_SIZE 1
#else
#define INIT_SIZE 15
#endif

typedef struct A
{
    T *vector;
    void (*free)(T *);
    T (*copy)(T *);
    int (*compare)(T *, T *); // 2-way operator<
    int (*equal)(T *, T *);   // optional
    size_t size;
    size_t capacity;
} A;

typedef int (*JOIN(A, compare_fn))(T *, T *);

#include <ctl/bits/iterator_vtable.h>

typedef struct I
{
    CTL_T_ITER_FIELDS;
} I;

#include <ctl/bits/iterators.h>

static inline size_t JOIN(A, capacity)(A *self)
{
    return self->capacity;
}

static inline T *JOIN(A, at)(A *self, size_t index)
{
    ASSERT(index < self->size || !"out of range");
    return index < self->size ? &self->vector[index] : NULL;
}

static inline T *JOIN(A, front)(A *self)
{
    return &self->vector[0]; // not bounds-checked
}

static inline T *JOIN(A, back)(A *self)
{
    return self->size ? JOIN(A, at)(self, self->size - 1) : NULL;
}

static inline I JOIN(I, iter)(A *self, size_t index);

static inline I JOIN(A, begin)(A *self)
{
    return JOIN(I, iter)(self, 0);
}

static inline I JOIN(A, end)(A *self)
{
    return JOIN(I, iter)(self, self->size);
}

static inline T *JOIN(I, ref)(I *iter)
{
    return iter->ref;
}

static inline size_t JOIN(I, index)(I *iter)
{
    return iter->ref - JOIN(A, front)(iter->container);
}

static inline int JOIN(I, done)(I *iter)
{
    return iter->ref == iter->end;
}

static inline void JOIN(I, set_done)(I *iter)
{
    iter->ref = iter->end;
}

static inline void JOIN(I, next)(I *iter)
{
    iter->ref++;
    ASSERT(iter->end >= iter->ref);
}

static inline void JOIN(I, prev)(I *iter)
{
    iter->ref--;
}

static inline void JOIN(I, range)(I *first, I *last)
{
    last->end = first->end = last->ref;
    ASSERT(first->end >= first->ref);
}

static inline void JOIN(I, set_pos)(I *iter, I *other)
{
    iter->ref = other->ref;
}

static inline void JOIN(I, set_end)(I *iter, I *last)
{
    iter->end = last->ref;
    ASSERT(iter->end >= iter->ref);
}

static inline I *JOIN(I, advance)(I *iter, long i)
{
    // out of range => end. compare offsets, not pointers: ref + i may be
    // outside the array (or NULL + i for an empty vector)
    long pos = iter->ref - iter->container->vector;
    if (pos + i > iter->end - iter->container->vector || pos + i < 0)
        iter->ref = iter->end;
    else
        iter->ref += i;
    ASSERT(iter->end >= iter->ref);
    return iter;
}

// advance end only (*_n algos)
static inline void JOIN(I, advance_end)(I *iter, long n)
{
    // the new end must stay within [ref, container end]
    // compare offsets, not pointers: end + n may be outside the array (or NULL + n)
    long pos = iter->end - iter->container->vector;
    if (pos + n >= iter->ref - iter->container->vector && pos + n <= (long)iter->container->size)
        iter->end += n;
}

static inline long JOIN(I, distance)(I *iter, I *other)
{
    return other->ref - iter->ref;
}

static inline size_t JOIN(I, distance_range)(I *range)
{
    ASSERT(range->end >= range->ref);
    return range->end - range->ref;
}

static inline A JOIN(A, init_from)(A *copy);
static inline A JOIN(A, copy)(A *self);
static inline void JOIN(A, push_back)(A *self, T value);
static inline void JOIN(A, shrink_to_fit)(A *self);
static inline void JOIN(A, reserve)(A *self, const size_t n);
static inline void JOIN(A, fit)(A *self, size_t capacity);
#ifndef CTL_STR
static inline I JOIN(A, find)(A *self, T key);
#else
static inline size_t JOIN(A, _str_cap)(size_t n);
#endif
static inline A *JOIN(A, move_range)(I *range, A *out);
static inline I JOIN(A, erase)(I *pos);

#include <ctl/bits/container.h>

static inline I JOIN(I, iter)(A *self, size_t index)
{
    static I zero;
    I iter = zero;
    iter.ref = &self->vector[index];
    iter.end = &self->vector[self->size];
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
    self.free = copy->free;
    self.copy = copy->copy;
    self.compare = copy->compare;
    self.equal = copy->equal;
#ifdef CTL_STR
    // a str always holds a C string, as with str_init("")
    JOIN(A, fit)(&self, JOIN(A, _str_cap)(0));
#endif
    return self;
}

// not bounds-checked. like operator[]
static inline void JOIN(A, set)(A *self, size_t index, T value)
{
    T *ref = &self->vector[index];
    if (self->free)
        self->free(ref);
    *ref = value;
}

static inline void JOIN(A, pop_back)(A *self)
{
    static T zero;
    self->size--;
    JOIN(A, set)(self, self->size, zero);
}

#ifdef CTL_STR
// The std::string capacity policy, so capacities match the STL's:
// the capacity it allocates for n chars, at least its short string buffer.
static inline size_t JOIN(A, _str_cap)(size_t n)
{
#ifdef _LIBCPP_STD_VER
    // libc++ __recommend / __align_allocation_size
    if (n < 23)
        return 22;
#if _LIBCPP_VERSION >= 230000 && defined __STDCPP_DEFAULT_NEW_ALIGNMENT__ && __STDCPP_DEFAULT_NEW_ALIGNMENT__ > 8
    const size_t align = __STDCPP_DEFAULT_NEW_ALIGNMENT__;
#else
    const size_t align = 8;
#endif
    size_t cap = ((n + align) & ~(align - 1)) - 1;
    if (cap == 23) // the short string size: += __endian_factor (++ before 19)
#if _LIBCPP_VERSION >= 190000 && (defined _LIBCPP_ABI_ALTERNATE_STRING_LAYOUT) == (defined _LIBCPP_BIG_ENDIAN)
        cap += 2;
#else
        cap++;
#endif
    return cap;
#else
    // gcc libstdc++. MSVC grows by 1.5, not modelled.
    return n < 15 ? 15 : n;
#endif
}
#endif

static inline void JOIN(A, fit)(A *self, size_t capacity)
{
    size_t overall = capacity;
    ASSERT(capacity < JOIN(A, max_size)() || !"max_size overflow");
    if (MUST_ALIGN_16(T)) // reserve terminating \0 for strings
        overall++;
    if (self->vector)
    {
        self->vector = (T *)realloc(self->vector, overall * sizeof(T));
        if (MUST_ALIGN_16(T))
        {
#if 0
            static T zero;
            for(size_t i = self->capacity; i < overall; i++)
                self->vector[i] = zero;
#else
            if (overall > self->capacity)
                memset(&self->vector[self->capacity], 0, (overall - self->capacity) * sizeof(T));
#endif
        }
    }
    else
        self->vector = (T *)calloc(overall, sizeof(T));
    self->capacity = capacity;
}

static inline void JOIN(A, wipe)(A *self, size_t n)
{
    while (n != 0)
    {
        JOIN(A, pop_back)(self);
        n--;
    }
}

static inline void JOIN(A, clear)(A *self)
{
    if (self->size > 0)
        JOIN(A, wipe)(self, self->size);
}

static inline void JOIN(A, free)(A *self)
{
    JOIN(A, clear)(self);
    JOIN(A, compare_fn) compare = self->compare;
    JOIN(A, compare_fn) equal = self->equal;
    free(self->vector);
    *self = JOIN(A, init)();
    self->compare = compare;
    self->equal = equal;
}

static inline void JOIN(A, reserve)(A *self, const size_t n)
{
    const size_t max_size = JOIN(A, max_size)();
    if (n > max_size)
    {
        ASSERT(n < max_size || !"max_size overflow"); /* LCOV_EXCL_LINE aborts */
        return;
    }
    // never shrink with reserve, use shrink_to_fit. For strings this is
    // C++20 P0966R1, as in libstdc++ since gcc 11, libc++ and MSVC.
    if (self->capacity < n)
    {
        size_t actual = n;
#ifdef CTL_STR
#ifndef _LIBCPP_STD_VER
        // libstdc++ reserve doubles, libc++ not
        if (actual < 2 * self->capacity)
            actual = 2 * self->capacity;
        if (actual > max_size)
            actual = max_size; /* LCOV_EXCL_LINE capacity > 2GB, and fit asserts < max_size */
#endif
        actual = JOIN(A, _str_cap)(actual);
#endif
        JOIN(A, fit)(self, actual);
    }
}

// grow for n elements on insertions. strings double the capacity, as the STL.
static inline void JOIN(A, _grow)(A *self, size_t n)
{
#ifdef CTL_STR
    if (n > self->capacity)
    {
        size_t actual = n < 2 * self->capacity ? 2 * self->capacity : n;
        if (actual > JOIN(A, max_size)())
            actual = JOIN(A, max_size)(); /* LCOV_EXCL_LINE capacity > 2GB */
        JOIN(A, fit)(self, JOIN(A, _str_cap)(actual));
    }
#else
    JOIN(A, reserve)(self, n);
#endif
}

static inline void JOIN(A, push_back)(A *self, T value)
{
    if (self->size == self->capacity)
#ifdef CTL_STR
        JOIN(A, _grow)(self, self->size + 1);
#else
        JOIN(A, reserve)(self, self->capacity == 0 ? INIT_SIZE : 2 * self->capacity);
#endif
    self->size++;
    *JOIN(A, at)(self, self->size - 1) = value;
#ifdef CTL_STR
    self->vector[self->size] = '\0';
#endif
}

static inline void JOIN(A, emplace_back)(A *self, T *value)
{
    if (self->size == self->capacity)
        JOIN(A, reserve)(self, self->capacity == 0 ? INIT_SIZE : 2 * self->capacity);
    self->size++;
    *JOIN(A, at)(self, self->size - 1) = *value;
}

static inline void JOIN(A, emplace)(I *pos, T *value)
{
    A *self = pos->container;
    if (!JOIN(I, done)(pos))
    {
        size_t index = pos->ref - self->vector;
        T last = *JOIN(A, back)(self); // back() may move on realloc
        JOIN(A, emplace_back)(self, &last);
        for (size_t i = self->size - 2; i > index; i--)
            self->vector[i] = self->vector[i - 1];
        self->vector[index] = *value;
    }
    else
        JOIN(A, emplace_back)(self, value);
}

static inline void JOIN(A, resize)(A *self, size_t size, T value)
{
    if (size < self->size)
    {
        int64_t less = self->size - size;
        if (less > 0)
            JOIN(A, wipe)(self, less);
    }
    else
    {
        if (size > self->capacity)
        {
#ifdef CTL_STR
            JOIN(A, _grow)(self, size);
#else // different vector growth policy. double or just grow as needed.
            size_t capacity;
#ifdef _LIBCPP_STD_VER
            // libc++ __recommend: double the capacity
            capacity = 2 * self->capacity > size ? 2 * self->capacity : size;
#else
            // libstdc++ _M_check_len: double the size
            size_t n = size - self->size;
            capacity = self->size + (self->size > n ? self->size : n);
#endif
            LOG("  grow vector to %zu with size %zu to %zu\n", size, self->size, capacity);
            JOIN(A, fit)(self, capacity);
#endif
        }
        while (self->size < size)
            JOIN(A, push_back)(self, self->copy(&value));
    }
    if (self->free)
        self->free(&value);
}

static inline void JOIN(A, assign)(A *self, size_t count, T value)
{
    JOIN(A, resize)(self, count, self->copy(&value));
    for (size_t i = 0; i < count; i++)
        JOIN(A, set)(self, i, self->copy(&value));
    if (self->free)
        self->free(&value);
}

static inline void JOIN(A, assign_range)(A *self, T *from, T *last)
{
    size_t i = 0;
    const size_t orig_size = self->size;
    assert(last >= from);
    // grow once, as the STL. A range inside self is not longer than size, so
    // this does not realloc it.
    JOIN(A, _grow)(self, (size_t)(last - from));
    while(from != last)
    {
        if (i >= orig_size) // grow
            JOIN(A, push_back)(self, self->copy(from));
        else if (from != &self->vector[i]) // from may point into self
        {
            T *ref = &self->vector[i];
            if (self->free)
                self->free(ref);
            *ref = self->copy(from);
        }
        from++;
        i++;
    }
    if (i < orig_size) // shrink
        while (i != self->size)
            JOIN(A, pop_back)(self);
}

static inline void JOIN(A, assign_generic)(A *self, GI *range)
{
    void (*next)(struct I*) = range->vtable.next;
    T* (*ref)(struct I*) = range->vtable.ref;
    int (*done)(struct I*) = range->vtable.done;
    size_t i = 0;
    const size_t orig_size = self->size;
    while(!done(range))
    {
        if (i >= orig_size) // grow
            JOIN(A, push_back)(self, self->copy(ref(range)));
        else
        {
            T *sref = &self->vector[i];
            if (self->free && i < orig_size)
                self->free(sref); // replace
            *sref = self->copy(ref(range));
        }
        next(range);
        i++;
    }
    if (i < orig_size) // shrink
        while (i != self->size)
            JOIN(A, pop_back)(self);
}

static inline void JOIN(A, shrink_to_fit)(A *self)
{
    LOG("shrink_to_fit size %zu\n", self->size);
#ifdef CTL_STR
    JOIN(A, fit)(self, JOIN(A, _str_cap)(self->size));
#else
    JOIN(A, fit)(self, self->size);
#endif
}

static inline T *JOIN(A, data)(A *self)
{
    return JOIN(A, front)(self);
}

static inline void JOIN(A, insert_index)(A *self, size_t index, T value)
{
    if (self->size > 0)
    {
        JOIN(A, push_back)(self, *JOIN(A, back)(self));
        // TODO memmove with POD
        for (size_t i = self->size - 2; i > index; i--)
            self->vector[i] = self->vector[i - 1];
        self->vector[index] = value;
    }
    else
        JOIN(A, push_back)(self, value);
}

static inline I JOIN(A, erase_index)(A *self, size_t index)
{
    static T zero;
#if 1
    if (self->free)
        self->free(&self->vector[index]);
    if (index < self->size - 1)
        memmove(&self->vector[index], &self->vector[index] + 1, (self->size - index - 1) * sizeof(T));
    self->vector[self->size - 1] = zero;
#else
    JOIN(A, set)(self, index, zero);
    for (size_t i = index; i < self->size - 1; i++)
    {
        self->vector[i] = self->vector[i + 1];
        self->vector[i + 1] = zero;
    }
#endif
    self->size--;
    return JOIN(I, iter)(self, index);
}

static inline I *JOIN(A, erase_range)(I *range)
{
    if (JOIN(I, done)(range))
        return range;
    A *self = range->container;
    T *end = &self->vector[self->size];
#if 1
    size_t size = (range->end - range->ref);
#ifndef POD
    if (self->free)
        for (T *ref = range->ref; ref < range->end; ref++)
            self->free(ref);
#endif
    if (range->end != end)
        memmove(range->ref, range->end, (end - range->end) * sizeof(T));
    memset(end - size, 0, size * sizeof(T)); // clear the slack?
    // range->end = range->ref;
    self->size -= size;
#else
    static T zero;
    *range->ref = zero;
    T *pos = range->ref;
    for (; pos < range->end - 1; pos++)
    {
        *pos = *(pos + 1);
        *(pos + 1) = zero;
        self->size--;
    }
    self->size--;
    if (range->end < end)
        *pos = *(pos + 1);
#endif
    return range;
}

static inline void JOIN(A, insert)(I *pos, T value)
{
    A *self = pos->container;
    if (!JOIN(I, done)(pos))
    {
        // before pos
        size_t index = pos->ref - self->vector;
        size_t end = pos->end - self->vector;
        // TODO memmove with POD
        JOIN(A, push_back)(self, *JOIN(A, back)(self));
        for (size_t i = self->size - 2; i > index; i--)
            self->vector[i] = self->vector[i - 1];
        self->vector[index] = value;
        pos->ref = &self->vector[index];
        // the range [pos, end) grew by the inserted value
        pos->end = &self->vector[end + 1];
    }
    else
    {
        // or at end
        JOIN(A, push_back)(self, value);
        pos->end = pos->ref = &self->vector[self->size];
    }
}

static inline void JOIN(A, insert_count)(I *pos, size_t count, T value)
{
    A *self = pos->container;
    size_t index = pos->ref - self->vector;
    JOIN(A, _grow)(self, self->size + count);
    if (!JOIN(I, done)(pos))
    {
        for (size_t i = 0; i < count; i++)
            JOIN(A, insert_index)(self, index++, self->copy(&value));
    }
    else
    {
        for (size_t i = 0; i < count; i++)
            JOIN(A, push_back)(self, self->copy(&value));
    }
    if (self->free)
        self->free(&value);
}

static inline void JOIN(A, insert_range)(I *pos, I *range2)
{
    A *self = pos->container;
    A *other = range2->container;
    size_t index = pos->ref - self->vector;
    const int at_end = JOIN(I, done)(pos);
    size_t f2 = range2->ref - other->vector;
    size_t l2 = range2->end - other->vector;
    // range2 may come from self: index the source, as reserve may realloc
    if (f2 < l2)
        JOIN(A, _grow)(self, self->size + (l2 - f2));
    for (size_t k = 0; f2 + k < l2; k++)
    {
        size_t s = f2 + k;
        // in-place: sources at or after index were shifted by the k inserted
        if (other == self && !at_end && s >= index)
            s += k;
        T value = self->copy(&other->vector[s]);
        if (at_end)
            JOIN(A, push_back)(self, value);
        else
            JOIN(A, insert_index)(self, index + k, value);
    }
}

static inline I JOIN(A, erase)(I *pos)
{
    A *self = pos->container;
    return JOIN(A, erase_index)(self, JOIN(I, index)(pos));
}

#ifndef CTL_STR
static inline void JOIN(A, insert_generic)(I *pos, GI *range)
{
    A* self = pos->container;
    void (*next)(struct I*) = range->vtable.next;
    T* (*ref)(struct I*) = range->vtable.ref;
    int (*done)(struct I*) = range->vtable.done;

    // JOIN(A, reserve)(self, self->size + JOIN(GI, distance_range)(range));
    size_t index = JOIN(I, index)(pos);
    while (!done(range))
    {
        JOIN(A, insert)(pos, self->copy(ref(range)));
        pos->ref = &self->vector[++index];
        next(range);
    }
}
#endif // STR

static inline void JOIN(A, swap)(A *self, A *other)
{
    A temp = *self;
    *self = *other;
    *other = temp;
    JOIN(A, shrink_to_fit)(self);
}

static inline void JOIN(A, _ranged_sort)(A *self, size_t a, size_t b, int _compare(T *, T *))
{
    if (UNLIKELY(a >= b))
        return;
    // TODO insertion_sort cutoff
    // long mid = (a + b) / 2; // overflow!
    // Dietz formula http://aggregate.org/MAGIC/#Average%20of%20Integers
    size_t mid = ((a ^ b) >> 1) + (a & b);
    // LOG("sort \"%s\" %ld, %ld\n", self->vector, a, b);
    SWAP(T, &self->vector[a], &self->vector[mid]);
    size_t z = a;
    // check overflow of a + 1
    if (LIKELY(a + 1 > a))
        for (size_t i = a + 1; i <= b; i++)
            if (_compare(&self->vector[i], &self->vector[a]))
            {
                z++;
                SWAP(T, &self->vector[z], &self->vector[i]);
            }
    SWAP(T, &self->vector[a], &self->vector[z]);
    if (LIKELY(z))
        JOIN(A, _ranged_sort)(self, a, z - 1, _compare);
    // check overflow of z + 1
    if (LIKELY(z + 1 > z))
        JOIN(A, _ranged_sort)(self, z + 1, b, _compare);
}

static inline void JOIN(A, sort)(A *self)
{
    CTL_ASSERT_COMPARE
    // TODO insertion_sort cutoff
    if (self->size > 1)
        JOIN(A, _ranged_sort)(self, 0, self->size - 1, self->compare);
    //#ifdef CTL_STR
    //    self->vector[self->size] = '\0';
    //#endif
}

static inline A JOIN(A, copy)(A *self)
{
    A other = JOIN(A, init_from)(self);
#ifdef CTL_STR
    JOIN(A, fit)(&other, JOIN(A, _str_cap)(self->size));
#else
    JOIN(A, reserve)(&other, self->size);
#endif
    while (other.size < self->size)
        JOIN(A, push_back)(&other, other.copy(&self->vector[other.size]));
    return other;
}

static inline size_t JOIN(A, remove_if)(A *self, int (*_match)(T *))
{
    size_t erases = 0;
    if (!self->size)
        return 0;
    for (size_t i = 0; i < self->size;)
    {
        if (_match(&self->vector[i]))
        {
            JOIN(A, erase_index)(self, i);
            erases++;
        }
        else
            i++;
    }
    return erases;
}

static inline size_t JOIN(A, erase_if)(A *self, int (*_match)(T *))
{
    return JOIN(A, remove_if)(self, _match);
}

#ifndef CTL_STR
static inline I JOIN(A, find)(A *self, T key)
{
    vec_foreach(T, self, ref) if (JOIN(A, _equal)(self, ref, &key)) return JOIN(I, iter)(self, ref - &self->vector[0]);
    return JOIN(A, end(self));
}
#endif

// move elements from range to the end of out, erasing them from range's
// container. range is left empty.
// different to C++ where the deletion is skipped.
// the STL does no move, just does assignment. (like our at)
static inline A *JOIN(A, move_range)(I *range, A *out)
{
    static T zero;
    A *self = range->container;
    T *ref = range->ref;
    if (self == out) // moving to the end of itself is a no-op
        return out;
    while (ref != range->end)
    {
        JOIN(A, push_back)(out, *ref);
        // erase without free
        size_t index = (size_t)(ref - &self->vector[0]);
        memmove(ref, ref + 1, (self->size - index - 1) * sizeof(T));
        self->vector[self->size - 1] = zero;
        self->size--;
        range->end--; // the next element moved down to ref
    }
    return out;
}

// For now we always include string algorithms, as it is hard to include
// it a 2nd time. string.h is the only one which is only loaded once.
//#ifdef INCLUDE_ALGORITHM
//#pragma message "vector: INCLUDE_ALGORITHM"
#if (defined(CTL_STR) || defined(CTL_U8STR)) && !defined CTL_ALGORITHM
#include <ctl/algorithm.h>
#endif
//#else
//#pragma message "vector: no INCLUDE_ALGORITHM"
//#endif

// Drop the vec_T_ prefix for common self-pointer methods via clang's
// __attribute__((overloadable)), automatically when the compiler supports
// it. `free` is intentionally not wrapped: it would collide with the
// standard library free(void*). See docs/overload.md.
#if defined(__has_attribute) && __has_attribute(overloadable)
static inline __attribute__((overloadable)) size_t size(A *self) { return JOIN(A, size)(self); }
static inline __attribute__((overloadable)) int empty(A *self) { return JOIN(A, empty)(self); }
static inline __attribute__((overloadable)) size_t capacity(A *self) { return JOIN(A, capacity)(self); }
static inline __attribute__((overloadable)) T *at(A *self, size_t index) { return JOIN(A, at)(self, index); }
static inline __attribute__((overloadable)) T *front(A *self) { return JOIN(A, front)(self); }
static inline __attribute__((overloadable)) T *back(A *self) { return JOIN(A, back)(self); }
static inline __attribute__((overloadable)) T *data(A *self) { return JOIN(A, data)(self); }
static inline __attribute__((overloadable)) I begin(A *self) { return JOIN(A, begin)(self); }
static inline __attribute__((overloadable)) I end(A *self) { return JOIN(A, end)(self); }
static inline __attribute__((overloadable)) void push_back(A *self, T value) { JOIN(A, push_back)(self, value); }
static inline __attribute__((overloadable)) void pop_back(A *self) { JOIN(A, pop_back)(self); }
static inline __attribute__((overloadable)) void clear(A *self) { JOIN(A, clear)(self); }
static inline __attribute__((overloadable)) A copy(A *self) { return JOIN(A, copy)(self); }
static inline __attribute__((overloadable)) void swap(A *self, A *other) { JOIN(A, swap)(self, other); }
static inline __attribute__((overloadable)) void reserve(A *self, size_t n) { JOIN(A, reserve)(self, n); }
static inline __attribute__((overloadable)) void shrink_to_fit(A *self) { JOIN(A, shrink_to_fit)(self); }
static inline __attribute__((overloadable)) void insert_index(A *self, size_t index, T value) { JOIN(A, insert_index)(self, index, value); }
static inline __attribute__((overloadable)) I erase_index(A *self, size_t index) { return JOIN(A, erase_index)(self, index); }
#endif

#undef A
#undef I
#undef MUST_ALIGN_16
#undef INIT_SIZE

// Hold preserves `T` if other containers
// (eg. `priority_queue.h`) wish to extend `vector.h`.
#ifdef HOLD
//#pragma message "vector HOLD"
#undef HOLD
#else
#undef C
#undef T
#undef POD
#undef NOT_INTEGRAL
#endif
#undef CTL_VEC
