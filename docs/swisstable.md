# swisstable - CTL C Container Template library

Defined in **<ctl/swisstable.h>**. It is an open-addressing hashmap with separate key `TK` and value `T` types. The generated prefix is `swiss_TK_T`.

    static size_t int_hash(int *key) { return (size_t)*key; }
    static int int_equal(int *left, int *right) { return *left == *right; }
    #define POD
    #define TK int
    #define T int
    #include <ctl/swisstable.h>

    swiss_int_int map = swiss_int_int_init(int_hash, int_equal);
    swiss_int_int_insert(&map, 7, 42);

The initial implementation supports POD keys and values. It grows at
75% load, so probes always terminate at an unused entry. `erase` and
`extract` move the following entries of the probe run back (backward-shift
deletion, no tombstones), O(probe run); `erase_if` and `merge` rehash once.
Pointers returned by `find` are invalidated by insertion that grows the
table and by erase.

## Growth, cached-hash and security policy

Same tunables as [unordered_set](unordered_set.md#hash-policy), reusing
the identical `CTL_USET_*` macro names — one `#define` before any
hash-container include (`unordered_set.h`, `unordered_map.h`,
`hashmap.h`, `swisstable.h`) configures all of them for the translation
unit:

    #define CTL_USET_GROWTH_PRIMED
    /* slower but more secure: capacity grows to the next prime and
       `find`/`insert`/`erase` index with `hash % capacity`, using all
       hash bits. (default) */
    #define CTL_USET_GROWTH_POWER2
    /* faster, but less secure: capacity stays a power of two and
       indexing masks with `hash & (capacity - 1)`, using only the
       low bits. not recommended with public inet access (json, ...) */

`CTL_USET_GROWTH_FACTOR` defaults to `2` for `CTL_USET_GROWTH_POWER2`
and `1.618` for `CTL_USET_GROWTH_PRIMED`.

`CTL_USET_CACHED_HASH` stores each key's hash next to its entry, to
short-circuit `equal()` on probe misses — faster unsuccessful `find`
at high load factors, at the cost of one `size_t` per entry.

`CTL_USET_SECURITY_COLLCOUNTING` guards against DDOS-crafted keys that
force long probe runs:

    0: ignore                             CTL_USET_SECURITY_COLLCOUNTING 0
    2: collision counting with sleep      CTL_USET_SECURITY_COLLCOUNTING 2 (default)
    3: collision counting with abort      CTL_USET_SECURITY_COLLCOUNTING 3

Modes `1`/`4`/`5` (sorted-vector/tree chain fallback) are a chained
hashtable concept ([unordered_set](unordered_set.md#hash-policy) /
unordered_map); selecting them for `swisstable.h` is a compile error.
With `2`/`3`, override `CTL_USET_SECURITY_ACTION`, which defaults to
`sleep(1)` (`Sleep(500)` on Windows) for `2`, and `abort()` for `3`.
It runs once per lookup, insert or erase whose probe run passes
`CTL_USET_SECURITY_COLLISIONS` (default 128) other keys.

## API

    A init(size_t hash(TK*), int equal(TK*, TK*))
    bool empty(A* self)
    size_t size(A* self)
    size_t max_size(void)
    T* find(A* self, TK key)
    T* at(A* self, TK key)
    int contains(A* self, TK key)
    size_t count(A* self, TK key)
    void equal_range(A* self, TK key, I* lower, I* upper)
    bool insert(A* self, TK key, T value)
    bool insert_or_assign(A* self, TK key, T value)
    I emplace(A* self, TK key, T* value)
    I emplace_hint(I* pos, TK key, T* value)
    void insert_range(A* self, I* range)
    bool erase(A* self, TK key)
    bool extract(A* self, TK key, T* value)
    size_t erase_if(A* self, int match(TK*, T*))
    void merge(A* self, A* other)
    int equal(A* self, A* other)
    void clear(A* self)
    float load_factor(A* self)
    void max_load_factor(A* self, float factor)
    bool rehash(A* self, size_t bucket_count)
    bool reserve(A* self, size_t count)
    A init_from(A* other)
    A copy(A* self)
    void assign(A* self, A* other)
    void swap(A* self, A* other)
    void free(A* self)

    I begin(A* self)
    I end(A* self)
    int it_done(I* it)
    void it_next(I* it)
    TK* it_key(I* it)
    T* it_ref(I* it)

`insert` returns true for a new key and false when the key exists, which
keeps its value (as `std::unordered_map`). Lookup and erase keys are
borrowed. `insert_or_assign` also replaces an existing value. `emplace` (and `emplace_hint`, whose hint is ignored) follow
`std::unordered_map`: an existing key keeps its value; both return an
iterator to the key's entry. `insert_range` inserts the entries
from an iterator of another map up to its end; existing keys keep their value. `at` asserts the key exists.
`extract` removes a key and hands its value back in `*value`. `merge` moves
the entries whose keys are absent from `self` out of `other`; duplicates
stay in `other`. `erase_if` returns the number of erased entries. `equal`
compares key sets and values bytewise. `init_from` returns an empty map
with the same hash, equal and max load factor.

Iteration order is unspecified (bucket order), matching
`std::unordered_map`. `equal_range` returns a one-element `[lower, upper)`
range when the key is found (`upper` is `lower` advanced by one), or an
empty range at `end()` when it is not — keys are unique, so it never spans
more than one entry. `count` is always 0 or 1 for the same reason.
`rehash`/`reserve` only grow (never shrink) to the next valid capacity
(prime or power-of-two, per the growth policy above) that keeps the
existing/requested element count under the current max load factor
(0.75 by default, adjustable with `max_load_factor`). `load_factor`
reports `size / capacity` as a float.
`max_size` is a compile-time cap of ~4GB of entries, like the other
containers. `copy` deep-copies the table into fresh storage (no shared
entries); `assign` replaces a table's contents with a copy of another,
freeing the old storage. `swap` exchanges two containers' entire state
(entries, size, capacity, hash, equal) in O(1).
