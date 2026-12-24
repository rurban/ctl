# numeric - CTL - C Container Template library

Defined in header **<ctl/numeric.h>**, requested via `#define INCLUDE_NUMERIC`.

## SYNOPSIS

    #define T int
    #define N 20
    #define INCLUDE_NUMERIC
    #include <ctl/array.h>

    arr20_double_iota (&a, 0);

## DESCRIPTION

The numerics library includes common mathematical functions and types, as
well as optimized numeric arrays and support for random number generation.
It is only included when you define `INCLUDE_NUMERIC` before loading the container.

## Numeric operations

    iota (A* self, T value)
    iota_range (I* range, T value)
 
fills a range with successive increments of the starting value. When T is a
struct, you need to define a `T_inc` postfix increment method, as in `tests/func/digi.hh`,
returning an old copy:

    static digi
    digi_inc(digi* a)
    {
        digi old = digi_init(*a->value);
        (*a->value)++;
        return old;
    }

equivalent to the matching C++ postfix increment operator:

    DIGI operator++(int)
    {
        DIGI old = *this;
        (*value)++;
        return old;
    }


### Operators

The C++ algorithms default to `+`, `-` and `*`. In CTL pass `NULL` for an
operator to get that default; this only works for integral POD types. Other
types (structs, non-POD `T`) must pass the operator functions:

    T op (T* a, T* b)      // binary operator, returns a new value
    T transform (T* a)     // unary transform, returns a new value

Operator arguments are not consumed; for non-POD types the returned value is
owned by the algorithm. `init` is borrowed (copied for non-POD types, so free
your own copy afterwards, as with `iota`).

The algorithms producing a sequence work in place, as the C++ algorithms with
`d_first == first`. Use `copy` first to keep the input.

### Reductions

    T accumulate (A* self, T init, T op(T*, T*))
    T accumulate_range (I* range, T init, T op(T*, T*))

folds the elements left to right: `op(...op(op(init, x1), x2)..., xn)`.
`op` NULL: `+`.

    T reduce (A* self, T init, T op(T*, T*))
    T reduce_range (I* range, T init, T op(T*, T*))

as accumulate (C++17). C++ may apply `op` in any order, so `op` must be
associative and commutative for a defined result; CTL folds left to right.

    T transform_reduce (A* self, T init, T reduce(T*, T*), T transform(T*))
    T transform_reduce_range (I* range, T init, T reduce(T*, T*), T transform(T*))

applies `transform` to each element, then reduces (C++17). `reduce` NULL: `+`.

    T inner_product (A* a, A* b, T init, T plus(T*, T*), T mult(T*, T*))
    T inner_product_range (I* range1, GI* range2, T init, T plus(T*, T*), T mult(T*, T*))

`plus(...plus(init, mult(a1, b1))..., mult(an, bn))`, up to the end of the
shorter range. `plus` NULL: `+`, `mult` NULL: `*`.

### Scans, in place

    void adjacent_difference (A* self, T op(T*, T*))
    void adjacent_difference_range (I* range, T op(T*, T*))

replaces the elements by `x1, op(x2, x1), op(x3, x2), ...`. `op` NULL: `-`.

    void partial_sum (A* self, T op(T*, T*))
    void partial_sum_range (I* range, T op(T*, T*))
    void inclusive_scan (A* self, T op(T*, T*))
    void inclusive_scan_range (I* range, T op(T*, T*))

replace the elements by their running sums `x1, op(x1, x2), op(op(x1, x2), x3), ...`.
`inclusive_scan` (C++17) is partial_sum without an init value. `op` NULL: `+`.

    void exclusive_scan (A* self, T init, T op(T*, T*))
    void exclusive_scan_range (I* range, T init, T op(T*, T*))

replaces the elements by `init, op(init, x1), op(op(init, x1), x2), ...`,
the i-th sum excluding the i-th element (C++17). `op` NULL: `+`.

    void transform_inclusive_scan (A* self, T op(T*, T*), T transform(T*))
    void transform_inclusive_scan_range (I* range, T op(T*, T*), T transform(T*))
    void transform_exclusive_scan (A* self, T init, T op(T*, T*), T transform(T*))
    void transform_exclusive_scan_range (I* range, T init, T op(T*, T*), T transform(T*))

apply `transform` to each element, then scan as inclusive_scan or
exclusive_scan (C++17). `op` NULL: `+`.

The numeric algorithms are not available for set, unordered_set and
priority_queue (and their maps), whose elements cannot be replaced in place.

### Not implemented

`gcd`, `lcm` and `midpoint` (C++17/20) are scalar functions of two numbers,
not container algorithms: CTL instantiates algorithms per container, and the
same scalar function would clash when several containers of one `T` are
loaded. Use plain C for them.
