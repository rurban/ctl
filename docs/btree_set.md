# btree_set - CTL C Container Template library

Defined in header **<ctl/btree_set.h>**, CTL prefix **btset**.

## SYNOPSIS

    #define POD
    #define T int
    #include <ctl/btree_set.h>

    static int int_compare(int *left, int *right) {
      return (*left > *right) - (*left < *right);
    }

    btset_int values = btset_int_init(int_compare);
    btset_int_insert(&values, 42);
    btset_int_erase(&values, 42);
    btset_int_free(&values);

## DESCRIPTION

`btree_set` is an ordered, unique-value container implemented as a B-tree.
Lookup, insertion and erasure descend only one tree path, O(log n). Insertion
and erasure rebalance nodes on that path; they can move
stored values, so references and iterators are invalidated by either operation.

`BTSET_MAX_KEYS` controls the maximum number of keys in a node. It must be an
odd value of at least 3 and defaults to 7. Define it before including the
header to tune node size for a workload. The header undefines the macro after
instantiation.

The compare callback may use either a two-way less-than result or a three-way
negative/zero/positive result. `equal`, when set, determines equivalence;
otherwise two values are equivalent when neither compares less than the other.

## MEMBER FUNCTIONS

    A init(int compare(T*, T*))
    A init_from(A* source)
    void free(A* self)
    void clear(A* self)
    A copy(A* self)
    void swap(A* left, A* right)

`init` constructs an empty B-tree. `init_from` copies callback configuration
only. `copy` duplicates values through `T_copy` for non-POD types.

## LOOKUP

    T* find_value(A* self, T key)
    I find(A* self, T key)
    int contains(A* self, T key)
    size_t count(A* self, T key)
    T* at(A* self, size_t index)
    T* front(A* self)
    T* back(A* self)
    I lower_bound(A* self, T key)
    I upper_bound(A* self, T key)
    void equal_range(A* self, T key, I* lower, I* upper)
    int equal(A* self, A* other)

`at` exposes sorted positional access in O(n); it returns `NULL` for an invalid
index. `front` and `back` are O(log n), as are `find`, `lower_bound`,
`upper_bound` and `equal_range`.
`lower_bound` returns an iterator to the first value not less than key,
`upper_bound` to the first value greater than key. `equal_range` sets
`[lower, upper)` to the values equivalent to key. Lookup keys are borrowed.

## MODIFIERS

    T* insert(A* self, T key)
    bool erase(A* self, T key)
    size_t erase_if(A* self, int match(T*))
    I emplace(A* self, T* value)
    I emplace_hint(I* pos, T* value)
    void insert_range(A* self, I* range)
    T extract(A* self, T key, bool* found)
    A merge(A* a, A* b)

`insert` returns the stored value, including an existing equivalent value.
`erase` removes and frees the equivalent value in O(log n) and returns whether
it removed one. Its key is borrowed, not freed.
`erase_if` removes and frees all matching values in one O(n log n) pass and
returns their count.
`emplace` takes ownership of `*value` and returns an iterator to the stored
value; `emplace_hint` ignores its hint. `insert_range` inserts copies.
`extract` removes key and returns the stored value without freeing it; `found`
(may be `NULL`) reports whether it existed, a zeroed `T` is returned otherwise.
`merge` returns a new set with copies of the values of a and b, as `merge` in
`<ctl/algorithm.h>`; a and b are unchanged.

`lower_bound`, `upper_bound`, `equal_range` and `merge` have the signatures of
their `<ctl/algorithm.h>` namesakes, so btset can be included with
`INCLUDE_ALGORITHM`. Unlike algorithm.h, the btset lookups borrow the key.

## ITERATORS

    I begin(A* self)
    I end(A* self)
    void I_next(I* iter)
    void I_prev(I* iter)
    int I_done(I* iter)
    I* I_advance(I* iter, long n)
    long I_distance(I* first, I* last)
    size_t I_index(I* iter)

Iteration is in ascending key order. An iterator is a node and a slot in it,
as in `std::set`; nodes link to their parent. `I_next` and `I_prev` are O(1)
amortized, a full traversal O(n). `I_prev` from `end` moves to the last value.
`I_advance`, `I_distance` and `I_index` step one value at a time, O(n).
