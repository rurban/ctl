// Optional numeric algorithms
// requested via INCLUDE_NUMERIC
// SPDX-License-Identifier: MIT

// For non-POD T types need a T_inc method for iota.
//
// The C++ default operators (+, - and *) are only available for integral POD
// types: pass NULL for an operator to use them. Non-integral or non-POD types
// must pass the operator functions. Operators get pointers to their arguments
// and return a new value; for non-POD types the result is owned by the caller
// and the arguments are not consumed.
//
// init values are borrowed (copied for non-POD types), as with iota.
// The scan and difference algorithms work in place, as the C++ algorithms with
// d_first == first.

#undef CTL_NUMERIC
#define CTL_NUMERIC
#include <assert.h>

#if !defined(CTL_USET) && !defined(CTL_SET) && !defined(CTL_PQU)

static inline void JOIN(A, iota)(A *self, T value)
{
    foreach(A, self, i)
    {
#ifdef POD
        *i.ref = value;
        value += 1;
#else
        if (self->free)
            self->free(i.ref);
        // inc already copies the value
        *i.ref = JOIN(T, inc)(&value);
        //value = self->copy(&value);
#endif
    }
}

static inline void JOIN(A, iota_range)(I *range, T value)
{
#ifndef POD
    A* self = range->container;
#endif
    foreach_range_(A, i, range)
    {
#ifdef POD
        *i.ref = value;
        value += 1;
#else
        if (self->free)
            self->free(i.ref);
        *i.ref = JOIN(T, inc)(&value);
#endif
    }
}

// Default operators, only for integral POD types.
#if defined(POD) && !defined(NOT_INTEGRAL)
#define CTL_NUM_PLUS(op, a, b) ((op) ? (op)((a), (b)) : (T)(*(a) + *(b)))
#define CTL_NUM_MINUS(op, a, b) ((op) ? (op)((a), (b)) : (T)(*(a) - *(b)))
#define CTL_NUM_MULT(op, a, b) ((op) ? (op)((a), (b)) : (T)(*(a) * *(b)))
#else
#define CTL_NUM_PLUS(op, a, b) (assert((op) && "numeric: operator required for non-integral T"), (op)((a), (b)))
#define CTL_NUM_MINUS(op, a, b) CTL_NUM_PLUS(op, a, b)
#define CTL_NUM_MULT(op, a, b) CTL_NUM_PLUS(op, a, b)
#endif

// Replaces *acc by value, freeing the old one.
static inline void JOIN(A, _num_set)(A *self, T *acc, T value)
{
#ifndef POD
    if (self->free)
        self->free(acc);
#else
    (void)self;
#endif
    *acc = value;
}

static inline T JOIN(A, _num_init)(A *self, T *init)
{
#ifdef POD
    (void)self;
    return *init;
#else
    return self->copy(init);
#endif
}

// init op x1 op x2 ..., left to right. _binop NULL: +
static inline T JOIN(A, accumulate_range)(I *range, T init, T _binop(T *, T *))
{
    A *self = range->container;
    T acc = JOIN(A, _num_init)(self, &init);
    foreach_range_(A, i, range)
        JOIN(A, _num_set)(self, &acc, CTL_NUM_PLUS(_binop, &acc, i.ref));
    return acc;
}

static inline T JOIN(A, accumulate)(A *self, T init, T _binop(T *, T *))
{
    I range = JOIN(A, begin)(self);
    return JOIN(A, accumulate_range)(&range, init, _binop);
}

// As accumulate. C++ allows any order for an associative and commutative
// _binop; CTL reduces left to right. _binop NULL: +
static inline T JOIN(A, reduce_range)(I *range, T init, T _binop(T *, T *))
{
    return JOIN(A, accumulate_range)(range, init, _binop);
}

static inline T JOIN(A, reduce)(A *self, T init, T _binop(T *, T *))
{
    return JOIN(A, accumulate)(self, init, _binop);
}

// init reduce transform(x1) reduce transform(x2) ... _reduce NULL: +
static inline T JOIN(A, transform_reduce_range)(I *range, T init, T _reduce(T *, T *), T _transform(T *))
{
    A *self = range->container;
    T acc = JOIN(A, _num_init)(self, &init);
    foreach_range_(A, i, range)
    {
        T t = _transform(i.ref);
        JOIN(A, _num_set)(self, &acc, CTL_NUM_PLUS(_reduce, &acc, &t));
#ifndef POD
        if (self->free)
            self->free(&t);
#endif
    }
    return acc;
}

static inline T JOIN(A, transform_reduce)(A *self, T init, T _reduce(T *, T *), T _transform(T *))
{
    I range = JOIN(A, begin)(self);
    return JOIN(A, transform_reduce_range)(&range, init, _reduce, _transform);
}

// init plus (a1 mult b1) plus (a2 mult b2) ..., up to the shorter range.
// _plus NULL: +, _mult NULL: *
static inline T JOIN(A, inner_product_range)(I *range1, GI *range2, T init, T _plus(T *, T *), T _mult(T *, T *))
{
    A *self = range1->container;
    void (*next2)(struct I *) = range2->vtable.next;
    T *(*ref2)(struct I *) = range2->vtable.ref;
    int (*done2)(struct I *) = range2->vtable.done;
    I r1 = *range1;
    I r2 = *range2;
    T acc = JOIN(A, _num_init)(self, &init);
    for (; !JOIN(I, done)(&r1) && !done2(&r2); JOIN(I, next)(&r1), next2(&r2))
    {
        T m = CTL_NUM_MULT(_mult, r1.ref, ref2(&r2));
        JOIN(A, _num_set)(self, &acc, CTL_NUM_PLUS(_plus, &acc, &m));
#ifndef POD
        if (self->free)
            self->free(&m);
#endif
    }
    return acc;
}

static inline T JOIN(A, inner_product)(A *a, A *b, T init, T _plus(T *, T *), T _mult(T *, T *))
{
    I r1 = JOIN(A, begin)(a);
    I r2 = JOIN(A, begin)(b);
    return JOIN(A, inner_product_range)(&r1, &r2, init, _plus, _mult);
}

// In place: x1, x2 op x1, x3 op x2, ... _binop NULL: x2 - x1
static inline void JOIN(A, adjacent_difference_range)(I *range, T _binop(T *, T *))
{
    A *self = range->container;
    I i = *range;
    if (JOIN(I, done)(&i))
        return;
    T prev = JOIN(A, _num_init)(self, i.ref);
    for (JOIN(I, next)(&i); !JOIN(I, done)(&i); JOIN(I, next)(&i))
    {
        T cur = JOIN(A, _num_init)(self, i.ref);
        JOIN(A, _num_set)(self, i.ref, CTL_NUM_MINUS(_binop, &cur, &prev));
        JOIN(A, _num_set)(self, &prev, cur);
    }
#ifndef POD
    if (self->free)
        self->free(&prev);
#endif
}

static inline void JOIN(A, adjacent_difference)(A *self, T _binop(T *, T *))
{
    I range = JOIN(A, begin)(self);
    JOIN(A, adjacent_difference_range)(&range, _binop);
}

// In place: x1, x1 op x2, (x1 op x2) op x3, ... _binop NULL: +
static inline void JOIN(A, partial_sum_range)(I *range, T _binop(T *, T *))
{
    A *self = range->container;
    I i = *range;
    if (JOIN(I, done)(&i))
        return;
    T *prev = i.ref;
    for (JOIN(I, next)(&i); !JOIN(I, done)(&i); JOIN(I, next)(&i))
    {
        JOIN(A, _num_set)(self, i.ref, CTL_NUM_PLUS(_binop, prev, i.ref));
        prev = i.ref;
    }
}

static inline void JOIN(A, partial_sum)(A *self, T _binop(T *, T *))
{
    I range = JOIN(A, begin)(self);
    JOIN(A, partial_sum_range)(&range, _binop);
}

// As partial_sum, without an init value. _binop NULL: +
static inline void JOIN(A, inclusive_scan_range)(I *range, T _binop(T *, T *))
{
    JOIN(A, partial_sum_range)(range, _binop);
}

static inline void JOIN(A, inclusive_scan)(A *self, T _binop(T *, T *))
{
    JOIN(A, partial_sum)(self, _binop);
}

// In place: transform(x1), transform(x1) op transform(x2), ... _binop NULL: +
static inline void JOIN(A, transform_inclusive_scan_range)(I *range, T _binop(T *, T *), T _transform(T *))
{
    A *self = range->container;
    T *prev = NULL;
    foreach_range_(A, i, range)
    {
        T t = _transform(i.ref);
        if (prev)
        {
            JOIN(A, _num_set)(self, i.ref, CTL_NUM_PLUS(_binop, prev, &t));
#ifndef POD
            if (self->free)
                self->free(&t);
#endif
        }
        else
            JOIN(A, _num_set)(self, i.ref, t);
        prev = i.ref;
    }
}

static inline void JOIN(A, transform_inclusive_scan)(A *self, T _binop(T *, T *), T _transform(T *))
{
    I range = JOIN(A, begin)(self);
    JOIN(A, transform_inclusive_scan_range)(&range, _binop, _transform);
}

// In place: init, init op transform(x1), ... (the last value is not included).
// _binop NULL: +
static inline void JOIN(A, transform_exclusive_scan_range)(I *range, T init, T _binop(T *, T *),
                                                          T _transform(T *))
{
    A *self = range->container;
    T acc = JOIN(A, _num_init)(self, &init);
    foreach_range_(A, i, range)
    {
        T t = _transform(i.ref);
        JOIN(A, _num_set)(self, i.ref, JOIN(A, _num_init)(self, &acc));
        JOIN(A, _num_set)(self, &acc, CTL_NUM_PLUS(_binop, &acc, &t));
#ifndef POD
        if (self->free)
            self->free(&t);
#endif
    }
#ifndef POD
    if (self->free)
        self->free(&acc);
#endif
}

static inline void JOIN(A, transform_exclusive_scan)(A *self, T init, T _binop(T *, T *), T _transform(T *))
{
    I range = JOIN(A, begin)(self);
    JOIN(A, transform_exclusive_scan_range)(&range, init, _binop, _transform);
}

// In place: init, init op x1, (init op x1) op x2, ... _binop NULL: +
static inline void JOIN(A, exclusive_scan_range)(I *range, T init, T _binop(T *, T *))
{
    A *self = range->container;
    T acc = JOIN(A, _num_init)(self, &init);
    foreach_range_(A, i, range)
    {
        T next = CTL_NUM_PLUS(_binop, &acc, i.ref);
        JOIN(A, _num_set)(self, i.ref, acc);
        acc = next;
    }
#ifndef POD
    if (self->free)
        self->free(&acc);
#endif
}

static inline void JOIN(A, exclusive_scan)(A *self, T init, T _binop(T *, T *))
{
    I range = JOIN(A, begin)(self);
    JOIN(A, exclusive_scan_range)(&range, init, _binop);
}

#undef CTL_NUM_PLUS
#undef CTL_NUM_MINUS
#undef CTL_NUM_MULT

#endif // PQU,USET,SET
