# C CONTAINER TEMPLATE LIBRARY (CTL)

CTL is a fast compiling, type safe, header only, template-like
container library for ISO C99/C11.
Fully formally verified, fuzzed, 100% coverage.

It contains also to my knowledge one of the rare fast-and-safe hash tables,
Unicode-safe string and names library. I.e. you can search for strings, and add
identifiable identifiers (unlike most others, besides Java, rust and cperl).

[![GH Actions](https://github.com/rurban/ctl/workflows/Full%20C/C++%20CI/badge.svg)](https://github.com/rurban/ctl/actions/)
[![Codecov](https://codecov.io/gh/rurban/ctl/branch/master/graph/badge.svg?token=l04y4zWBIb)](https://codecov.io/gh/rurban/ctl)

## Install

The package is called c-ctl-devel (rpm) or c-ctl-dev (deb).

On Fedora:

```shell
sudo dnf copr enable rurban/ctl
sudo dnf install c-ctl-devel
```

Else copy the `ctl/` directory to your include path, or run `make install`.

## Use

Configure a CTL container with a built-in or typedef type `T`.

```C
    #include <stdio.h>
    
    #define POD
    #define T int
    #include <ctl/vector.h>
    
    int compare(int* a, int* b) { return *b < *a; }
    
    int main(void)
    {
        vec_int a = vec_int_init();
        vec_int_push_back(&a, 9);
        vec_int_push_back(&a, 1);
        vec_int_push_back(&a, 8);
        vec_int_push_back(&a, 3);
        vec_int_push_back(&a, 4);
        vec_int_sort(&a, compare);
        foreach(vec_int, &a, it)
            printf("%d\n", *it.ref);
        vec_int_free(&a);
    }
```

Definition `POD` states type `T` is Plain Old Data (POD).

For a much more thorough getting started guide,
see the wiki: https://github.com/rurban/ctl/wiki and
https://github.com/glouw/ctl/wiki for the original sample with three-letter names.

## Motivation

CTL aims to improve ISO C99/C11 developer productivity by implementing
all containers in ISO C99/C11:

| CTL                                            | = C++ STL            | C prefix |
|:-----------------------------------------------|:---------------------|----------|
| [ctl/deque.h](docs/deque.md)                   | std::deque           | deq      |
| [ctl/list.h](docs/list.md)                     | std::list            | list     |
| [ctl/forward_list.h](docs/slist.md)            | std::forward_list    | slist    |
| [ctl/priority_queue.h](docs/priority_queue.md) | std::priority_queue  | pqu      |
| [ctl/queue.h](docs/queue.md)                   | std::queue           | queue    |
| [ctl/set.h](docs/set.md)                       | std::set             | set      |
| [ctl/stack.h](docs/stack.md)                   | std::stack           | stack    |
| [ctl/string.h](docs/string.md)                 | std::string          | str      |
| [ctl/u8string.h](docs/u8string.md)             | std::u8string        | u8str    |
| [ctl/u8ident.h](docs/u8ident.md)               | secure identifier (UTS #39) | u8id |
| [ctl/vector.h](docs/vector.md)                 | std::vector          | vec      |
| [ctl/bvector.h](docs/bvector.md)               | packed boolean vector | bvec     |
| [ctl/btree_set.h](docs/btree_set.md)           | B-tree set           | btset    |
| [ctl/array.h](docs/array.md)                   | std::array           | arrNNNN  |
| [ctl/map.h](docs/map.md)                       | std::map             | map      |
| [ctl/unordered_map.h](docs/unordered_map.md)   | std::unordered_map   | umap     |
| [ctl/unordered_set.h](docs/unordered_set.md)   | std::unordered_set   | uset     |
| [ctl/swisstable.h](docs/swisstable.md)         | open-addressing map  | swiss_TK_T        |
| [ctl/hashmap.h](docs/hashmap.md)               | auto-hashed open-addressing map | hmap_TK_T |
| [ctl/flat_set.h](docs/flat_set.md)             | std::flat_set        | fset (C++23)     |
| [ctl/flat_multiset.h](docs/flat_multiset.md)   | std::flat_multiset   | fmset (C++23)    |
| [ctl/flat_map.h](docs/flat_map.md)             | std::flat_map        | fmap (C++23)     |
| [ctl/flat_multimap.h](docs/flat_multimap.md)   | std::flat_multimap   | fmmap (C++23)    |
| [ctl/inplace_vector.h](docs/inplace_vector.md) | std::inplace_vector  | inplace_vecN (C++26) |
| [ctl/hive.h](docs/hive.md)                     | std::hive            | hive (C++26)     |
| [ctl/span.h](docs/span.md)                     | std::span            | span     |
| [ctl/strv.h](docs/strv.md)                     | std::string_view     | strv     |
|------------------------------------------------|----------------------|
| [ctl/algorithm.h](docs/algorithm.md)           | `<algorithm>`        |
| [ctl/numeric.h](docs/numeric.md)               | `<numeric>`          |

[docs/overload.md](docs/overload.md) documents optionally dropping the
type prefix from `vector.h` and `unordered_set.h` calls, via clang's
`__attribute__((overloadable))` or the portable `<ctl/generic.h>`
`_Generic` dispatch helper.

In work:

[ctl/pair.h](docs/pair.md).

It is based on glouw's ctl, but with proper names, and using the incpath `ctl/` prefix.

multiset and multimap can be composed by set and list.

## Memory Ownership

Types with memory ownership require definition `POD` be omitted, and require
function declarations for the C++ equivalent of the destructor and copy constructor,
prior to the inclusion of the container:

```C
    typedef struct { ... } type;
    void type_free(type*);
    type type_copy(type*);
    #define T type
    #include <ctl/vector.h>
```

Forgetting a declaration will print a human-readable error message:

```shell
tests/test_c11.c:11:11: error: ‘type_free’ undeclared (first use in this function)
   11 | #define T type
```

## Compare

In contrast to the original CTL, this applies default `compare` and `equal` methods
to all integral types T as `int`, `long`, `bool`, `char`, `short`, `float`, `double`, `char8_t`,
`uint8_t` - `uin64_t`, `int8_t` - `in64_t`.
Since T may not contain a space, we also accept `long double` as `ldbl`,
`long long` as `llong`, `unsigned int` as `uint` and `uint8_t` - `uin64_t`,
`unsigned long` as `ulong`, `unsigned char` as `uchar`.

Only with structs a `compare` and optionally an `equal` method must be set.
Removed the compare and equal args from `equal`, `sort`, `sort_range`, `find`,
`merge`, `unique`.

Without an `equal` method two `compare` calls are used, so having a special equal
method is preferred if one of those methods from above are used.

**2way vs 3way compare**: Officially only the lower-than `operator<` 2-way comparator
is supported, as in the STL. However, with the `set` core methods the 3way
comparator `<=>` (such as e.g. `memcmp`, `strcmp`) may also be used. Not with algorithms!
It is not faster with 3way, rather slower.

If you have a POD type, i.e. a struct with only integral types, i.e. no pointers, you
have to define `NOT_INTEGRAL`.

```C

    #define POD
    #define NOT_INTEGRAL
    #define T point
    #include <ctl/priority_queue.h>
    
    // or
    
    #define T digi
    #include <ctl/deque.h>

    deq_digi a = deq_digi_init();
    a.compare = digi_compare;
    a.equal = digi_equal;
```

Forgetting a compare method will assert with "compare undefined", if enabled.

## Iterators and Ranges

The special iterator objects created by `begin`, `end` and returned by `next`,
`advance` contain the current and the end position for ranges, 3 vtable methods,
and have more iterator specific fields contained within. Thus they are fat and
safe iterators.

Previous versions of the ctl (_with version numbers < 202000_) had different heavier
and incompatible iterators, initialized by `each`. Our iterators are as in the
STL initialized with `begin` or `end`, and for ranges with `range`.  Now they are
compatible with the STL and are safer.

We also support for certain algorithm methods **generic iterators** as 2nd range,
abstracting different containers. So we can insert a vector into a deque, or use
a mixed set algorithm with different container types. They are denoted as `GI*`,
generic iters, and can be simply casted from container-specific iterators.

See [iterators](docs/iterators.md).

Range methods are suffixed with `_range`, taking a single iterator as range,
similar to C++20 ranges, but the STL uses a pair of two iterators. We are using one.

## Performance

CTL performance is presented in solid colors, and STL in dotted colors,
for template type `T` as type `int` for all measurements.

![](docs/images/vec.log.png)
![](docs/images/list.log.png)
![](docs/images/slist.log.png)
![](docs/images/deq.log.png)
![](docs/images/set.log.png)
![](docs/images/btset.log.png)
![](docs/images/uset.log.png)
![](docs/images/swiss.log.png)
![](docs/images/pqu.log.png)
![](docs/images/arr.log.png)
![](docs/images/str.log.png)
![](docs/images/compile.log.png)

Omitted from these performance measurements are `queue.h` and `stack.h`,
as their performance characteristics can be inferred from `deque.h`.
Likewise `map.h` from `set.h` and `unordered_map.h` from `unordered_set.h`.

`unordered_set.h` is defined with the default `CTL_USET_GROWTH_PRIMED`.
libstdc++ uses POWER2 by default, libc++ supports both, depending on the initial size.
`CTL_USET_GROWTH_POWER2` is here:

![](docs/images/uset_pow2.log.png)

`CTL_USET_CACHED_HASH` is here:

![](docs/images/uset_cached.log.png)

This trades memory for faster unsuccessful searches, such as with insert with
high load factor.

C is rougly comparable to C++ included, but note that most of the
C++ functions are dynaloaded from `libstdc++.so.6`, whilst the C versions are
directly in the binary.

## Security

The CTL is more opinionated on security than the STL.

The default **`max_size`** of containers is restricted to max 2^32 byte, i.e. 2GB,
to avoid DDOS attacks. Allocating an overlarge container may need several
minutes until it crashes. If you really need more than 2GB containers adjust
your `max_size` for your container.

The `unordered_set` hashtable has by default **security policies** enabled to avoid
**DDOS attacks** by exploiting weak hash functions or exposure of ordering on the
unfortunate linked-list chaining, demanded by the unfortunate C++ specs. The
usual random seed strategy is considered security theatre, but can be enabled by
`#define CTL_USET_SECURITY_COLLCOUNTING 0` and define a custom hash function
with a random seed.
See [unordered_set hash-policy](docs/unordered_set.md#hash-policy) and
[github.com/rurban/smhasher/#security](https://github.com/rurban/smhasher/#security).

Using a mix of 3way and 2way comparators may lead to **endless loops** with certain
sequences only. The STL does nothing against it, we try to detect this at least in the
set core methods.

The CTL is **formally verified** via bounded model checking with esbmc (or cbmc)
for all public methods of all containers, algorithms and numerics: 100%
verify coverage (`make verify`, `make verify-coverage`, see `tests/verify/`), the
STL not. It is also **fuzzed** against the STL with libFuzzer and ASan/UBSan
(`make fuzz`, see [Fuzzing](#fuzzing)). Several STL bugs and limitations have been found by our extensive test suite. See
also [cprover.org/stl/](http://www.cprover.org/stl/) for <vector> and <list> verifications.

Proper Unicode security is fully implemented: all strings are considered Unicode
([u8string](docs/u8string.md)), and all identifiers are kept identifiable
([u8ident](docs/u8ident.md), UTS #39). The STL and most other libraries ignore
it. The STL cannot even compare, i.e. find strings, only byte buffers.

## Running Tests

To run all functional tests, run:

```shell
make
```

To compile examples, run:

```shell
make examples
```

To generate performance graphs, run:

```shell
make images

# Graphing requires python3 and the Plotly family of libraries via pip3.
pip install plotly
pip install psutil
pip install kaleido
```

To do all of the above in one step, run:

```shell
./all.sh
```

The full CI suite is run via: (1-2 hrs)
```shell
./ci-all.sh
```

### Test coverage

`make coverage` builds the functional tests with gcov, runs them and prints
the line and function coverage of the `ctl/*.h` headers
(`tests/coverage.pl`, `-v` lists the functions which were never called, `-md`
prints this table). A line or function counts as covered if any instantiation
in any test executed it. `make coverage COVERAGE_MIN=100` fails below that
percentage of the lines.

Not counted are the vendored `bits/wyhash.h`, of which the CTL uses only a
part, and the few lines which no test can reach, such as a failed allocation
or an assertion which always fails there. These are marked with `LCOV_EXCL`
comments in the headers.

**All lines and functions are covered: 100%.**

| header                | lines         |       % | functions   |       % |
|:----------------------|--------------:|--------:|------------:|--------:|
| `algorithm.h`         |   658 /   658 |  100.0% |   75 /   75 |  100.0% |
| `array.h`             |   341 /   341 |  100.0% |   49 /   49 |  100.0% |
| `bits/container.h`    |    25 /    25 |  100.0% |    6 /    6 |  100.0% |
| `bits/integral.h`     |    23 /    23 |  100.0% |    7 /    7 |  100.0% |
| `bits/prime.h`        |    11 /    11 |  100.0% |    2 /    2 |  100.0% |
| `bits/stanford_hash.h` |    16 /    16 |  100.0% |    3 /    3 |  100.0% |
| `btree_set.h`         |   384 /   384 |  100.0% |   62 /   62 |  100.0% |
| `bvector.h`           |   211 /   211 |  100.0% |   43 /   43 |  100.0% |
| `deque.h`             |   395 /   395 |  100.0% |   58 /   58 |  100.0% |
| `flat_map.h`          |    28 /    28 |  100.0% |    3 /    3 |  100.0% |
| `flat_set.h`          |   151 /   151 |  100.0% |   18 /   18 |  100.0% |
| `forward_list.h`      |   687 /   687 |  100.0% |   82 /   82 |  100.0% |
| `hashmap.h`           |   237 /   237 |  100.0% |   51 /   51 |  100.0% |
| `hive.h`              |   335 /   335 |  100.0% |   42 /   42 |  100.0% |
| `inplace_vector.h`    |   296 /   296 |  100.0% |   56 /   56 |  100.0% |
| `list.h`              |   531 /   531 |  100.0% |   67 /   67 |  100.0% |
| `map.h`               |    16 /    16 |  100.0% |    3 /    3 |  100.0% |
| `numeric.h`           |   151 /   151 |  100.0% |   24 /   24 |  100.0% |
| `priority_queue.h`    |    40 /    40 |  100.0% |    6 /    6 |  100.0% |
| `set.h`               |   693 /   693 |  100.0% |   94 /   94 |  100.0% |
| `span.h`              |    35 /    35 |  100.0% |   13 /   13 |  100.0% |
| `string.h`            |   123 /   123 |  100.0% |   21 /   21 |  100.0% |
| `strv.h`              |    85 /    85 |  100.0% |   24 /   24 |  100.0% |
| `swisstable.h`        |   170 /   170 |  100.0% |   45 /   45 |  100.0% |
| `u8ident.h`           |   185 /   185 |  100.0% |   38 /   38 |  100.0% |
| `u8string.h`          |   499 /   499 |  100.0% |   80 /   80 |  100.0% |
| `unordered_map.h`     |    22 /    22 |  100.0% |    3 /    3 |  100.0% |
| `unordered_set.h`     |   568 /   568 |  100.0% |   80 /   80 |  100.0% |
| `vector.h`            |   385 /   385 |  100.0% |   54 /   54 |  100.0% |
| **total**             |  7301 /  7301 |  100.0% | 1109 / 1109 |  100.0% |

### Formal verification

```shell
make verify
make verify VERIFY_TIMEOUT=600   # seconds per checker run, default 120
make verify VERIFIER=cbmc        # or esbmc, none
```

`make verify` builds and runs each `tests/verify/*.c` natively,
then model checks it with [esbmc](https://github.com/esbmc/esbmc) (with a built-in solver),
falling back to cbmc. The checker runs with nondeterministic inputs via
`tests/verify/verify.h` (`NONDET_INT()`, `ASSUME()`), so each assertion holds
for all values, not just the fixed native ones. Each container method is
verified with a small size, extrapolating the result to all sizes.
The verify cases call every public method (100%) of all containers: vector,
string, array, deque, list, forward_list, stack/queue, priority_queue, set,
map, unordered_set, unordered_map, flat_set, flat_map, flat_multiset,
flat_multimap, btree_set, bvector, inplace_vector, hive, span, strv,
u8string, u8ident, swisstable and hashmap, plus all `algorithm.h` and
`numeric.h` algorithms. The u8string and u8ident cases use small models as
normalization and identifier backends, as the checkers cannot see into
libunistring or libu8ident.

#### Status / TODO

`make verify-coverage` (`tests/verify/coverage.pl`, `-v` lists the unverified
methods, `-md` prints this table) counts the public methods per header (from
`api.lst`, without `_` helpers; the common `bits/container.h` methods are not
counted) that a `tests/verify/*.c` case calls, and fails below
`VERIFY_COVERAGE_MIN` (98%). Cases listed in `VERIFY_TIMEDOUT` (those that
time out) would not be counted; currently every case finishes. The slower
cases (`VERIFY_SLOW`: uset-1, umap-1, ivec-cov4, btst-1, btst-cov6 and the btst-iter* cases) get
`VERIFY_TIMEOUT_SLOW` (600s), and vec-sort runs with `--unwind 4`, which is
complete for sorting 3 values. CI runs it in the verify job.
**All 786 public methods are verified: 100%.**

| header             | verified |  public |       % |
|--------------------|---------:|--------:|--------:|
| `algorithm.h`      |       68 |      68 |    100% |
| `array.h`          |       34 |      34 |    100% |
| `btree_set.h`      |       35 |      35 |    100% |
| `bvector.h`        |       42 |      42 |    100% |
| `deque.h`          |       41 |      41 |    100% |
| `flat_map.h`       |        3 |       3 |    100% |
| `flat_set.h`       |       16 |      16 |    100% |
| `forward_list.h`   |       62 |      62 |    100% |
| `hashmap.h`        |       22 |      22 |    100% |
| `hive.h`           |       32 |      32 |    100% |
| `inplace_vector.h` |       40 |      40 |    100% |
| `list.h`           |       50 |      50 |    100% |
| `map.h`            |        3 |       3 |    100% |
| `numeric.h`        |       22 |      22 |    100% |
| `priority_queue.h` |        6 |       6 |    100% |
| `set.h`            |       50 |      50 |    100% |
| `span.h`           |       13 |      13 |    100% |
| `string.h`         |       21 |      21 |    100% |
| `strv.h`           |       23 |      23 |    100% |
| `swisstable.h`     |       20 |      20 |    100% |
| `u8ident.h`        |       32 |      32 |    100% |
| `u8string.h`       |       60 |      60 |    100% |
| `unordered_map.h`  |        3 |       3 |    100% |
| `unordered_set.h`  |       49 |      49 |    100% |
| `vector.h`         |       39 |      39 |    100% |
| **total**          |  **786** | **786** | **100.0%** |

TODO:

* The btree_set iterator cases use a fixed tree of 4 values (3 1 4 2, which
  splits the root); all insert orders of 4 values are only checked for the
  tree shape and front/back (btst-ins4). Traversing a tree built from
  unconstrained values exceeds 20 minutes.
* deque `sort` and `sort_range` are only verified with fixed values: with
  unconstrained values the recursive quicksort exceeds 600s.

Bugs found and fixed by verification:

* map `insert_or_assign` and `insert_or_assign_found` on an existing key
  freed the tree node and kept using it (use-after-free).
* unordered_map `insert_or_assign` and `insert_or_assign_found` kept the old
  value instead of assigning the new one.
* unordered_set `equal` only compared the sizes; `begin` crashed on a set
  from `init_from` (no buckets).
* forward_list: `unique` left runs of three or more equal elements;
  `unique_range` erased the wrong node; `equal` accepted a prefix;
  `disconnect` left the removed node linked; `connect_before` lost the node
  unless at the head; `reverse_range`, `sort_range` and `move_range`
  corrupted or ignored the list around the range; `merge` left a dangling
  `other`; `broken_merge` compared backwards and crashed on the remainder.
* list: `connect_before` at `end()` dereferenced NULL (crashing `splice`,
  `insert` and `emplace` at the end); `unique` left duplicates;
  `unique_range` read freed nodes.
* vector and deque `move_range` moved every other element.
* algorithm `find_end` returned the first match instead of the last.
* `unordered_set.h` and `vector.h` lacked `#include <string.h>`.

esbmc 8.9 reports a false memory leak for memory from `realloc(p, n)` with a
NULL-valued pointer variable `p` that is later freed
([esbmc/esbmc#13181](https://github.com/esbmc/esbmc/issues/13181), fixed
upstream by [esbmc/esbmc#13194](https://github.com/esbmc/esbmc/pull/13194)).
`verify.h` works around it under esbmc by calling `malloc` when the pointer
is NULL, until an esbmc release includes that fix.

To generate the manpages or run `make install` install the `ronn` gem.

For maintaining CTL, a container templated to type `int` can be
output to `stdout` by running make on the container name with .i, eg:

```shell
make ctl/deque.i
make ctl/list.i
make ctl/priority_queue.i
make ctl/queue.i
make ctl/set.i
make ctl/stack.i
make ctl/string.i
make ctl/vector.i
make ctl/array.i
make ctl/map.i
make ctl/unordered_set.i
make ctl/unordered_map.i
make ctl/hashmap.i
make ctl/swisstable.i
make tests/func/test_c11.i
make tests/func/test_list.i
```

### Fuzzing

`make fuzz` builds libFuzzer harnesses (`tests/fuzz/fuzz_*.cc`, clang with
`-fsanitize=fuzzer,address,undefined`) for every container, plus
`algorithm.h` and `numeric.h` on vector, deque and list. Each harness decodes
the fuzz input into a sequence of method calls on the CTL container and the
matching STL container (or a model, e.g. for hive), and aborts on the first
mismatch, crash, leak or undefined behaviour. Most harnesses run with a POD
and an owning heap element type.

```sh
make fuzz FUZZ_TIME=60    # seconds per harness, corpora in tests/fuzz/corpus/
make fuzz-regress         # replay tests/fuzz/regress/, the inputs that found bugs
make tests/fuzz/fuzz_list && ./tests/fuzz/fuzz_list -max_total_time=120
FUZZ_TRACE=1 ./tests/fuzz/fuzz_list crash-input   # print each operation
```

## Other

STL variants of multi-sets and multi-maps will not be implemented because
similar behaviour can be implemented as an amalgamation of a `set` and `list`.
See `tests/func/test_container_composing.cc`

UTF-8 strings are in `u8string.h`, UTF-8 identifiers in `u8ident.h`. Wide, UTF-16 or UTF-32
not. Parallel variants of all containers and algos in `pctl` with openmp are in
planning.

Many methods from algorithm, with iterators and range are now implemented, with
iterators changed from upstream.
Also implemented are type utilities to omit default compare, equal and hash methods
for POD integral types.

In planning are also `small_vector` (stack-allocated for performance)
and parallel, thread-safe variants in `pctl`. A `sorted_vector` is
[flat_set](docs/flat_set.md) or [flat_multiset](docs/flat_multiset.md).

See also [Differences](#differences) below.

Many other header-only STL variants in C exist:
* [pottery](https://github.com/ludocode/pottery) which also sucks less and also
  fairly complete and decent,
* [matrixjoeq/c_container](https://github.com/matrixjoeq/c_container) which is even better,
* [mlib](https://github.com/P-p-H-d/mlib) good stuff, but maybe a bit over-engineered,
* [Gena](https://github.com/cher-nov/Gena)
* [OpenCSTL](https://github.com/springkim/OpenCSTL)
* https://github.com/LeoVen/C-Macro-Collections
* [STC](https://github.com/stclib/STC) _(Windows preferred)_

In its infancies:
* [CSTL](https://github.com/brliron/CSTL)
* https://github.com/yaowen369/STL_Container_with_C/
* [libmowgli](https://github.com/atheme/libmowgli-2)
* [libulz](https://github.com/rofl0r/libulz)
* https://github.com/hstefan/htlib
* https://github.com/SLukasDE/scf

And in its grandiosity (esp. not header-only):
* [glib](http://suckless.org/sucks/),
* https://github.com/attractivechaos/klib,
* http://libcello.org/
* https://github.com/bkthomps/Containers
* https://github.com/MichaelJWelsh/cdsa
* https://github.com/concurrencykit/ck
* https://github.com/mgrosvenor/libchaste
* https://bitbucket.org/manvscode/libcollections/
* https://github.com/fmela/libdict
* https://github.com/fredrikwidlund/libdynamic
* https://www.liblfds.org/
* https://github.com/faragon/libsrt
* https://github.com/ned14/nedtries
* http://wolkykim.github.io/qlibc/
* http://sglib.sourceforge.net/
* [Smart pointer for GNUC](https://github.com/Snaipe/libcsptr)
* [STB stretchy buffer](https://github.com/nothings/stb)
* https://github.com/tylov/C99Containers
* https://github.com/amadvance/tommyds
* https://github.com/2cats/cstl-lite
* https://github.com/ljianhui/libcontainer
* http://troydhanson.github.io/uthash/
* https://github.com/rurban/safeclib by yours truly

## Base Implementation Details

    array.h:            stack/heap allocated
    vector.h:           realloc
    string.h:           vector.h
    u8string.h:         realloc
    deque.h:            realloc (paged)
    queue.h:            deque.h
    stack.h:            deque.h
    priority_queue.h:   vector.h
    list.h:             doubly linked list
    forward_list.h:     single linked list
    set.h:              red black tree
    map.h:              set.h
    unordered_set.h:    hashed forward linked lists
    unordered_map.h:    unordered_set.h (pair in work)
    hashmap.h:          open addressing, auto hash: stanford avalanche hash for
                         integer/POD keys, wyhash for string keys.
    swisstable.h:       open addressing, explicit hash/equal function pointers.

    ✓  stable and tested
    x  implemented, but broken or untested
       not yet implemented
    -  unspecified, unsupported


|                                 |vec  |str  |arr  |deq  |list |slst |pqu  |que  |stk  |bvec |btst |span |strv |ivec |hive |
|---------------------------------|---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |
|`accumulate`                     | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`accumulate_range`               | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`adjacent_difference`            | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`adjacent_difference_range`      | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`adjacent_find`                  | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`adjacent_find_range`            | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`advance`                        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | -   |
|`advance_end`                    | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   |
|`all_of`                         | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`all_of_range`                   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`any_of`                         | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`any_of_range`                   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`append`                         | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`assign`                         | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | ✓   |
|`assign_generic`                 | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`assign_range`                   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | ✓   |
|`at`                             | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | ✓   | ✓   | ✓   | ✓   | ✓   | -   |
|`back`                           | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | ✓   | -   | ✓   | ✓   | ✓   | ✓   | ✓   | -   |
|`begin`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   |
|`binary_search`                  | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`binary_search_range`            | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`c_str`                          | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`capacity`                       | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | ✓   |
|`clear`                          | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | ✓   | -   | -   | ✓   | ✓   |
|`compare`                        | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   |
|`contains`                       | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | ✓   |
|`copy`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | ✓   | ✓   | ✓   |
|`copy_if`                        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`copy_if_range`                  | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`copy_range`                     | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`count`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | ✓   | -   | -   | -   | ✓   |
|`count_if`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`count_if_range`                 | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`count_range`                    | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`data`                           | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | ✓   | ✓   | -   |
|`difference`                     | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`difference_range`               | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`distance`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | -   |
|`distance_range`                 | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`emplace`                        | ✓   | -   | -   | ✓   | ✓   | -   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | ✓   | ✓   |
|`emplace_back`                   | ✓   | -   | -   | ✓   | ✓   | -   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | -   |
|`emplace_found`                  | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`emplace_front`                  | -   | -   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`emplace_hint`                   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | ✓   |
|`empty`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   |
|`end`                            | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   |
|`equal`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | ✓   | ✓   | ✓   |
|`equal_range`                    | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   |
|`equal_value`                    | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`erase`                          | ✓   | ✓   | -   | ✓   | ✓   | -   | -   | -   | -   | ✓   | ✓   | -   | -   | ✓   | ✓   |
|`erase_after`                    | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`erase_generic`                  | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`erase_if`                       | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | ✓   | -   | -   | ✓   | ✓   |
|`erase_index`                    | ✓   | ✓   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   |
|`erase_it`                       | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   |
|`erase_node`                     | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`erase_range`                    | ✓   | -   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   |
|`exclusive_scan`                 | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`exclusive_scan_range`           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`extract`                        | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   |
|`fill`                           | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`fill_n`                         | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`find`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | ✓   | -   | ✓   | ✓   | ✓   |
|`find_end`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`find_end_range`                 | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`find_first_not_of`              | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   |
|`find_first_of`                  | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   |
|`find_first_of_range`            | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`find_if`                        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`find_if_not`                    | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`find_if_not_range`              | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`find_if_range`                  | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`find_last_not_of`               | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   |
|`find_last_of`                   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   |
|`find_node`                      | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`find_range`                     | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`foreach`                        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | ✓   | ✓   | -   | ✓   | ✓   |
|`foreach_n`                      | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`foreach_n_range`                | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`foreach_range`                  | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`free`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   |
|`front`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | ✓   | -   | ✓   | ✓   | ✓   | ✓   | ✓   | -   |
|`generate`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`generate_n`                     | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`generate_n_range`               | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`generate_range`                 | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`includes`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`includes_range`                 | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`inclusive_scan`                 | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`inclusive_scan_range`           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`init`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   |
|`init_default`                   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   |
|`init_from`                      | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | ✓   | ✓   |
|`init_with`                      | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`inner_product`                  | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`inner_product_range`            | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`insert`                         | ✓   | ✓   | -   | ✓   | ✓   | -   | -   | -   | -   | ✓   | ✓   | -   | -   | ✓   | ✓   |
|`insert_after`                   | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`insert_count`                   | ✓   | ✓   | -   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`insert_found`                   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`insert_generic`                 | ✓   | -   | -   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`insert_index`                   | ✓   | ✓   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   |
|`insert_no_equal`                | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`insert_or_assign`               | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`insert_or_assign_found`         | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`insert_range`                   | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | ✓   | -   | -   | ✓   | ✓   |
|`inserter`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`intersection`                   | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`intersection_range`             | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`iota`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`iota_range`                     | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`is_sorted`                      | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`is_sorted_until`                | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`it_position`                    | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`iter_swap`                      | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`key_compare`                    | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|---------------------------------|---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |
|                                 |vec  |str  |arr  |deq  |list |slst |pqu  |que  |stk  |bvec |btst |span |strv |ivec |hive |
|---------------------------------|---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |
|`lexicographical_compare`        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|---------------------------------|---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |
|                                 |vec  |str  |arr  |deq  |list |slst |pqu  |que  |stk  |bvec |btst |span |strv |ivec |hive |
|---------------------------------|---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |
|`load_factor`                    | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`lower_bound`                    | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   |
|`lower_bound_range`              | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`max_load_factor`                | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`max_size`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   |
|`merge`                          | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   |
|`merge_range`                    | ✓   | ✓   | -   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`merge_unsorted`                 | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`mismatch`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`next`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | ✓   | -   | -   | ✓   | ✓   |
|`none_of`                        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`none_of_range`                  | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`partial_sum`                    | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`partial_sum_range`              | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`pop`                            | -   | -   | -   | -   | -   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   |
|`pop_back`                       | ✓   | ✓   | -   | ✓   | ✓   | -   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | -   |
|`pop_front`                      | -   | -   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`push`                           | -   | -   | -   | -   | -   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   |
|`push_back`                      | ✓   | ✓   | -   | ✓   | ✓   | -   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | -   |
|`push_front`                     | -   | -   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`range`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | -   |
|---------------------------------|---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |
|                                 |vec  |str  |arr  |deq  |list |slst |pqu  |que  |stk  |bvec |btst |span |strv |ivec |hive |
|---------------------------------|---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |
|`ranged_sort`                    | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`reduce`                         | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`reduce_range`                   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`ref`                            | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | ✓   | -   | -   | ✓   | ✓   |
|`rehash`                         | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`remove`                         | -   | -   | -   | -   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`remove_if`                      | ✓   | -   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | ✓   | ✓   |
|`replace`                        | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`reserve`                        | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | ✓   |
|`resize`                         | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | -   |
|`reverse`                        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`reverse_range`                  | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`rfind`                          | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   |
|`search`                         | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`search_n`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`search_n_range`                 | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`search_range`                   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`set`                            | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   |
|`shrink_to_fit`                  | ✓   | ✓   | -   | ✓   | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | ✓   | ✓   |
|`shuffle`                        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`shuffle_range`                  | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`size`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   |
|`sort`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | ✓   | ✓   |
|`sort_range`                     | -   | -   | -   | ✓   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`splice`                         | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   |
|`splice_after`                   | -   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`splice_it`                      | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`splice_range`                   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`substr`                         | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   | -   |
|`swap`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | ✓   | ✓   | ✓   |
|`symmetric_difference`           | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`symmetric_difference_range`     | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`top`                            | -   | -   | -   | -   | -   | -   | ✓   | -   | ✓   | -   | -   | -   | -   | -   | -   |
|`transform`                      | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`transform_exclusive_scan`       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`transform_exclusive_scan_range` | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`transform_inclusive_scan`       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`transform_inclusive_scan_range` | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`transform_it`                   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`transform_it_range`             | ✓   | -   | -   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`transform_range`                | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`transform_reduce`               | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`transform_reduce_range`         | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`try_push_back`                  | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   | -   |
|`union`                          | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`union_range`                    | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`unique`                         | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | ✓   |
|`unique_range`                   | ✓   | ✓   | -   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|`upper_bound`                    | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | ✓   | -   | -   | -   | -   |
|`upper_bound_range`              | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | -   | -   | -   | -   | -   | -   | -   | -   | -   |
|---------------------------------|---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |---- |

|                                 |set  |map  |uset |umap |fset |fmap |swiss |hmap |
|---------------------------------|---- |---- |---- |---- |---- |---- |----- |---- |
|`accumulate`                     | -   | -   | -   | -   | -   | -   | -    | -   |
|`accumulate_range`               | -   | -   | -   | -   | -   | -   | -    | -   |
|`adjacent_difference`            | -   | -   | -   | -   | -   | -   | -    | -   |
|`adjacent_difference_range`      | -   | -   | -   | -   | -   | -   | -    | -   |
|`adjacent_find`                  | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`adjacent_find_range`            | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`advance`                        | ✓   | ✓   | -   | -   | -   | -   | -    | -   |
|`advance_end`                    | -   | -   | -   | -   | -   | -   | -    | -   |
|`all_of`                         | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`all_of_range`                   | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`any_of`                         | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`any_of_range`                   | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`append`                         | -   | -   | -   | -   | -   | -   | -    | -   |
|`assign`                         | -   | -   | -   | -   | -   | -   | ✓    | ✓   |
|`assign_generic`                 | -   | -   | -   | -   | -   | -   | -    | -   |
|`assign_range`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`at`                             | -   | ✓   | -   | ✓   | -   | ✓   | ✓    | ✓   |
|`back`                           | -   | -   | -   | -   | -   | -   | -    | -   |
|`begin`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`binary_search`                  | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`binary_search_range`            | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`c_str`                          | -   | -   | -   | -   | -   | -   | -    | -   |
|`capacity`                       | -   | -   | -   | -   | -   | -   | -    | -   |
|`clear`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`compare`                        | -   | -   | -   | -   | -   | -   | -    | -   |
|`contains`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`copy`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`copy_if`                        | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`copy_if_range`                  | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`copy_range`                     | -   | -   | -   | -   | -   | -   | -    | -   |
|`count`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`count_if`                       | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`count_if_range`                 | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`count_range`                    | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`data`                           | -   | -   | -   | -   | -   | -   | -    | -   |
|`difference`                     | ✓   | ✓   | ✓   | ✓   | -   | -   | -    | -   |
|`difference_range`               | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`distance`                       | ✓   | ✓   | -   | -   | -   | -   | -    | -   |
|`distance_range`                 | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`emplace`                        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`emplace_back`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`emplace_found`                  | -   | -   | ✓   | ✓   | -   | -   | -    | -   |
|`emplace_front`                  | -   | -   | -   | -   | -   | -   | -    | -   |
|`emplace_hint`                   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`empty`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`end`                            | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`equal`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`equal_range`                    | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`equal_value`                    | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`erase`                          | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`erase_after`                    | -   | -   | -   | -   | -   | -   | -    | -   |
|`erase_generic`                  | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`erase_if`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`erase_index`                    | -   | -   | -   | -   | -   | -   | -    | -   |
|`erase_it`                       | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`erase_node`                     | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`erase_range`                    | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`exclusive_scan`                 | -   | -   | -   | -   | -   | -   | -    | -   |
|`exclusive_scan_range`           | -   | -   | -   | -   | -   | -   | -    | -   |
|`extract`                        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`fill`                           | -   | -   | -   | -   | -   | -   | -    | -   |
|`fill_n`                         | -   | -   | -   | -   | -   | -   | -    | -   |
|`find`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`find_end`                       | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`find_end_range`                 | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`find_first_not_of`              | -   | -   | -   | -   | -   | -   | -    | -   |
|`find_first_of`                  | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`find_first_of_range`            | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`find_if`                        | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`find_if_not`                    | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`find_if_not_range`              | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`find_if_range`                  | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`find_last_not_of`               | -   | -   | -   | -   | -   | -   | -    | -   |
|`find_last_of`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`find_node`                      | -   | ✓   | -   | -   | -   | -   | -    | -   |
|`find_range`                     | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`foreach`                        | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`foreach_n`                      | ✓   | ✓   | -   | -   | -   | -   | -    | -   |
|`foreach_n_range`                | ✓   | ✓   | -   | -   | -   | -   | -    | -   |
|`foreach_range`                  | ✓   | ✓   | -   | -   | -   | -   | -    | -   |
|`free`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`front`                          | -   | -   | -   | -   | -   | -   | -    | -   |
|`generate`                       | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`generate_n`                     | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`generate_n_range`               | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`generate_range`                 | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`includes`                       | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`includes_range`                 | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`inclusive_scan`                 | -   | -   | -   | -   | -   | -   | -    | -   |
|`inclusive_scan_range`           | -   | -   | -   | -   | -   | -   | -    | -   |
|`init`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`init_default`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`init_from`                      | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`init_with`                      | -   | -   | -   | -   | -   | -   | -    | ✓   |
|`inner_product`                  | -   | -   | -   | -   | -   | -   | -    | -   |
|`inner_product_range`            | -   | -   | -   | -   | -   | -   | -    | -   |
|`insert`                         | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`insert_after`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`insert_count`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`insert_found`                   | ✓   | -   | ✓   | ✓   | -   | -   | -    | -   |
|`insert_generic`                 | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`insert_index`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`insert_no_equal`                | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`insert_or_assign`               | -   | ✓   | -   | ✓   | -   | ✓   | ✓    | ✓   |
|`insert_or_assign_found`         | -   | -   | -   | ✓   | -   | ✓   | -    | -   |
|`insert_range`                   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`inserter`                       | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`intersection`                   | ✓   | ✓   | ✓   | ✓   | -   | -   | -    | -   |
|`intersection_range`             | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`iota`                           | -   | -   | -   | -   | -   | -   | -    | -   |
|`iota_range`                     | -   | -   | -   | -   | -   | -   | -    | -   |
|`is_sorted`                      | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`is_sorted_until`                | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`it_position`                    | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`iter_swap`                      | -   | -   | -   | -   | -   | -   | -    | -   |
|`key_compare`                    | -   | -   | -   | -   | -   | -   | -    | -   |
|---------------------------------|---- |---- |---- |---- |---- |---- |----- |---- |
|                                 |set  |map  |uset |umap |fset |fmap |swiss |hmap |
|---------------------------------|---- |---- |---- |---- |---- |---- |----- |---- |
|`lexicographical_compare`        | ✓   | -   | -   | -   | -   | -   | -    | -   |
|---------------------------------|---- |---- |---- |---- |---- |---- |----- |---- |
|                                 |set  |map  |uset |umap |fset |fmap |swiss |hmap |
|---------------------------------|---- |---- |---- |---- |---- |---- |----- |---- |
|`load_factor`                    | -   | -   | ✓   | ✓   | -   | -   | ✓    | ✓   |
|`lower_bound`                    | ✓   | ✓   | -   | -   | ✓   | ✓   | -    | -   |
|`lower_bound_range`              | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`max_load_factor`                | -   | -   | ✓   | ✓   | -   | -   | ✓    | ✓   |
|`max_size`                       | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`merge`                          | ✓   | ✓   | ✓   | ✓   | -   | -   | ✓    | ✓   |
|`merge_range`                    | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`merge_unsorted`                 | -   | -   | -   | -   | -   | -   | -    | -   |
|`mismatch`                       | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`next`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`none_of`                        | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`none_of_range`                  | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`partial_sum`                    | -   | -   | -   | -   | -   | -   | -    | -   |
|`partial_sum_range`              | -   | -   | -   | -   | -   | -   | -    | -   |
|`pop`                            | -   | -   | -   | -   | -   | -   | -    | -   |
|`pop_back`                       | -   | -   | -   | -   | -   | -   | -    | -   |
|`pop_front`                      | -   | -   | -   | -   | -   | -   | -    | -   |
|`push`                           | -   | -   | -   | -   | -   | -   | -    | -   |
|`push_back`                      | -   | -   | -   | -   | -   | -   | -    | -   |
|`push_front`                     | -   | -   | -   | -   | -   | -   | -    | -   |
|`range`                          | ✓   | ✓   | -   | -   | -   | -   | -    | -   |
|---------------------------------|---- |---- |---- |---- |---- |---- |----- |---- |
|                                 |set  |map  |uset |umap |fset |fmap |swiss |hmap |
|---------------------------------|---- |---- |---- |---- |---- |---- |----- |---- |
|`ranged_sort`                    | -   | -   | -   | -   | -   | -   | -    | -   |
|`reduce`                         | -   | -   | -   | -   | -   | -   | -    | -   |
|`reduce_range`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`ref`                            | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`rehash`                         | -   | -   | ✓   | ✓   | -   | -   | ✓    | ✓   |
|`remove`                         | -   | -   | -   | -   | -   | -   | -    | -   |
|`remove_if`                      | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`replace`                        | -   | -   | -   | -   | ✓   | ✓   | -    | -   |
|`reserve`                        | -   | -   | ✓   | ✓   | -   | -   | ✓    | ✓   |
|`resize`                         | -   | -   | -   | -   | -   | -   | -    | -   |
|`reverse`                        | -   | -   | -   | -   | -   | -   | -    | -   |
|`reverse_range`                  | -   | -   | -   | -   | -   | -   | -    | -   |
|`rfind`                          | -   | -   | -   | -   | -   | -   | -    | -   |
|`search`                         | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`search_n`                       | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`search_n_range`                 | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`search_range`                   | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`set`                            | -   | -   | -   | -   | -   | -   | -    | -   |
|`shrink_to_fit`                  | -   | -   | -   | -   | -   | -   | -    | -   |
|`shuffle`                        | -   | -   | -   | -   | -   | -   | -    | -   |
|`shuffle_range`                  | -   | -   | -   | -   | -   | -   | -    | -   |
|`size`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`sort`                           | -   | -   | -   | -   | -   | -   | -    | -   |
|`sort_range`                     | -   | -   | -   | -   | -   | -   | -    | -   |
|`splice`                         | -   | -   | -   | -   | -   | -   | -    | -   |
|`splice_after`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`splice_it`                      | -   | -   | -   | -   | -   | -   | -    | -   |
|`splice_range`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`substr`                         | -   | -   | -   | -   | -   | -   | -    | -   |
|`swap`                           | ✓   | ✓   | ✓   | ✓   | ✓   | ✓   | ✓    | ✓   |
|`symmetric_difference`           | ✓   | ✓   | ✓   | ✓   | -   | -   | -    | -   |
|`symmetric_difference_range`     | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`top`                            | -   | -   | -   | -   | -   | -   | -    | -   |
|`transform`                      | ✓   | -   | ✓   | -   | -   | -   | -    | -   |
|`transform_exclusive_scan`       | -   | -   | -   | -   | -   | -   | -    | -   |
|`transform_exclusive_scan_range` | -   | -   | -   | -   | -   | -   | -    | -   |
|`transform_inclusive_scan`       | -   | -   | -   | -   | -   | -   | -    | -   |
|`transform_inclusive_scan_range` | -   | -   | -   | -   | -   | -   | -    | -   |
|`transform_it`                   | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`transform_it_range`             | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`transform_range`                | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`transform_reduce`               | -   | -   | -   | -   | -   | -   | -    | -   |
|`transform_reduce_range`         | -   | -   | -   | -   | -   | -   | -    | -   |
|`try_push_back`                  | -   | -   | -   | -   | -   | -   | -    | -   |
|`union`                          | ✓   | ✓   | ✓   | ✓   | -   | -   | -    | -   |
|`union_range`                    | ✓   | -   | -   | -   | -   | -   | -    | -   |
|`unique`                         | -   | -   | -   | -   | -   | -   | -    | -   |
|`unique_range`                   | -   | -   | -   | -   | -   | -   | -    | -   |
|`upper_bound`                    | ✓   | ✓   | -   | -   | ✓   | ✓   | -    | -   |
|`upper_bound_range`              | ✓   | -   | -   | -   | -   | -   | -    | -   |
|---------------------------------|---- |---- |---- |---- |---- |---- |----- |---- |

## Status

All methods in the grid are implemented and tested against the STL (no `x`
cells left), and every public method is formally verified (see Formal
verification).

## Differences

### Differences to the original https://github.com/glouw/ctl

`#include` with the `ctl/` prefix.

Use the original long names, not three-letter abbrevations.

`#define POD` not `P`

`#define NOT_INTEGRAL` not `COMPARE`

Our version number `CTL_VERSION` is the release date as YYYYMM, greater than
202000 (starting with `202102`; 4.0 is `202612`), the old ctl is lower than
202000, starting with `1.0`. `CTL_VERSION_STRING` is the release name, e.g. "4.0".

Added lots of missing methods. We have 289 methods in 1384 stable variants.
glouw has 63 methods in 196 stable variants.

inclusion of numeric via `#define INCLUDE_NUMERIC`. For now algorithm is always loaded.

Probe for -std=c++20 c++ support and use this for testing against the STL.
Fallback to c++2a, c++17 or c++11.

Added **array**, **map** and **unordered_map** containers; generic iterators
with a vtable.

Added docs and manpages.

Added builtin default `compare` and `equal` methods for the simple integral types T:
`int`, `long`, `bool`, `char`, `short`, `float`, `double`, `char8_t`,
`long double`, `long long`, `unsigned int`, `unsigned long`, `unsigned char`.
Only with structs a compare and optionally and equal method must be set.
Removed the compare and equal args from `equal`, `sort`, `sort_range`, `find`,
`merge`, `unique`
Added compare and equal fields to all.

Added many `_it` and `_range` method variants to accept iterator pairs or single
ranges, `_found` to return found or not.
Methods working on iterators don't need the container arg `(A* self)`.

    deque:  insert_range, insert_count, erase_range,
            emplace, emplace_back, emplace_front, sort_range
    vector: assign_range, erase_index, erase_range, insert_range, insert_count,
            emplace, emplace_back
    list:   remove, emplace, emplace_front, insert_range, insert_count
    set:    erase_node, erase_range
    map:    insert_or_assign
    umap:   insert_or_assign, insert_or_assign_found
    uset:   clear, equal, insert_found, union, difference, intersection,
            symmetric_difference, emplace, emplace_found, emplace_hint

vector `swap` does `shrink_to_fit` as in the STL.

The compare method is two-way `operator<` as in the STL, not `operator>` as in
glouw/ctl. We support two-way and three-way compare for set, which needs more
comparisons, but is safer.

Redesigned iterators and better range support. Much closer to the STL, and
much faster. Full generic iterator support is in `bits/iterator.h`,
`bits/iterator_vtable.h`, `algorithm.h`, the extended `range` methods,
and `foreach_range`, `foreach_n`, `foreach_n_range` macros.

Reproducible tests with `SEED=n`, many more test improvements.
Optimized test dependencies, time went from 25s to 3s even with ccache.

Optimized hashmaps with two growth policies and many security policies.  Faster
and more insecure with the policy `CTL_USET_GROWTH_POWER2` instead of the
default `CTL_USET_GROWTH_PRIMED`.  Added the `CTL_USET_CACHED_HASH` policy for
faster unsuccessful finds with high load factors, but more memory.  The default
`CTL_USET_SECURITY_COLLCOUNTING` policy is `2`, using a customizable `sleep()`
call on DDOS attack.

A flat `hashmap` and `swisstable` will be added with open addressing, thus no
internal bucket methods, and faster, but pointers into it are disallowed. Flat
sets and maps as open hashmaps and btree will support no pointer stability, and
no iterator stability.

Optimized `list`, seperate connect before and after methods.

Implemented correct string and vector capacity policies, as in gcc libstdc++ and
llvm libc++.  Tested also against the libc++ from llvm and the Windows MSVC STL,
not just the GNU libstdc++ v3.

Only `pair` (for map) is still in work.

On errors, like `size > max_size` return silently. This avoids DDOS attacks.
When assert is used, throw them. (when assert.h included, no NDEBUG. This is
simlar to the no-exception abseil)
glouw/ctl does not treat errors at all. There cannot be any.

Added formal verification tests for many functions, via `cbmc` for bounded loops
and `satabs` for unbounded lists, which even caught a set.find error not caught
by review, nor random testing nor sanitizers.

Support not only GNU make, but also BSD make and MSVC nmake.
`gen_images.sh` is not bash-only anymore, and supports updating single graphs.

Tested also on macOS (default apple clang++ with libc++), FreeBSD (default
clang with libc++), and Windows MSVC (default CL 19).

Added u8string with proper utf-8/unicode and identifier-security support. (u8ident)

### Differences to the STL

Our iterators are safe and fat with an `end` range. We supprt the equivalent of
C++20 ranges (single arg iterator), not begin/end pairs.  Not as safe as
glouw/ctl iterators, but also not as slow. We need 2 assignments
(currently. will be fixed), the STL needs one assignment, glouw/ctl needs three
assignments. glouw/ctl is safe for destructive operations (i.e. insert, erase)
in a foreach loop, we and the STL are not.

Our iterators are generic only for certain algorithm methods, where we use
a 2nd range of any container type on a typed container. C++ classes use two
indirections on all vtable calls. We inline all our iterator vtables, which are very
short, 3 pointers, so we a tiny initialization overhead of 3 copies vs 1, but
have no call overhead, unlike with C++. Specific iterator calls are completely
inlined, only generic iterator calls in rare cases go through the vtable.

Our vector and string growth policies for multiple insertions are much better.
E.g. in the set algos or `insert_count`.
We reserve space at front, the STL piecewise in `push_back`/`insert` and this often
leads to massive overallocation, hitting `* 2`. We try to mimic the upstream
growth policies, but not its mistakes.

STL multiset and multimap variants will not be implemented because
similar behaviour can be implemented as an amalgamation of a `set` and `list`.

STL short string optimizations are still missing.

STL methods returning a pair of iterator and bool have a `_found` suffix,
return the iterator and set a `int *foundp` value. Eg.

    int found;
    map_T_insert_assign_found (self, key, &found);

STL **set** algorithms such as `set_union`, `set_difference`, `set_intersection`,
`set_symmetric_difference` do not work with `unordered_set`, because the specs
require them to be ordered.  The CTL set algorithms do work properly on
`unordered_set`. Likewise we don't define any range iterators on unordered_set,
as this is unordered by default.

hashmaps will not rely on chained lists with buckets, and can be either changed
to open addressing or a better modern layout, such as Swiss tables (flat or
node variants), the stanford hash for integers or even the currently fastest
[greg7mdp/parallel-hashmap](https://github.com/greg7mdp/parallel-hashmap).
Thus the bucket interface methods will not be defined for all hashmap variants,
except maybe `max_bucket_count`. hashmap policies are compile-time defined via
`#define CTL_USET_...` and `#define CTL_HMAP_...`

**u8string** has proper utf-8/unicode support, exceeding C++ STL, see
[docs/u8string.md](docs/u8string.md). It is always well-formed UTF-8 (ill-formed
input is repaired with U+FFFD), positions are byte offsets which must be
character boundaries, and it needs libu8ident (0.7 or later) or libunistring for
normalization.
`compare`/`equal`/`hash` check u8strings by NFC-normalizing a *temporary or
cached copy*; the stored bytes are never rewritten in place (raised in
[#23](https://github.com/rurban/ctl/issues/23)). Two distinct code points
that both normalize to the same NFC sequence (e.g. `Å` U+00C5 vs `Å`
U+212B) therefore compare equal under the default `compare`/`equal` —
this is canonical-equivalence, not codepoint identity, and is a
deliberate policy, not a bug. Callers who need strict codepoint identity
(e.g. security-sensitive identifier comparisons) must use `compare_bytes`
or `equal_bytes` instead of the default NFC-normalizing ones, or use
**u8ident**'s confusable detection below.
No wstring, u16string and u32string (most likely).

**u8ident**, see [docs/u8ident.md](docs/u8ident.md), is such a secure
identifier: a `u8id` is either a valid identifier, checked by
[libu8ident](https://github.com/rurban/libu8ident) (0.7 or later) and stored
NFC-normalized, or it is empty with the reason why not. Ill-formed UTF-8 is
rejected, not repaired, `compare`/`equal`/`hash` are by bytes, and every change
is checked again.
It is a POSIX std extension for people using utf-8 identifiers, but
need security. See http://unicode.org/reports/tr39/
Like a kernel filesystem or user database or programming language
in a UTF-8 terminal, UI widget or editor wishes to present identifiers, like
names, paths or files identifiable.
I.e. normalized and with identifiable characters only. Most don't display
names as puny-code as webbrowers or email clients.
Implement the **Moderately Restrictive** restriction level for identifiers as default.

* All characters in the string are in the ASCII range, or
* The string is single-script, according to the definition in TR39 Section 5.1, or
* The string is covered by any of the following sets of scripts, according to
  the definition in TR39 Section 5.1:
     Latin + Han + Hiragana + Katakana; or equivalently: Latn + Jpan
     Latin + Han + Bopomofo; or equivalently: Latn + Hanb
     Latin + Han + Hangul; or equivalently: Latn + Kore, or
* The string is covered by Latin and any one other Recommended script, except Cyrillic, Greek.
* The string must be validated UTF-8 and normalized, and only consist of valid identifier
  characters.
Reject violations. Confusables are not detected.

No exceptions or errors. Just ignore or return NULL. If assert is included, use
it, with a proper error message.
No bloat and not many indirect calls (only compare and equal).

## History

List of added, changed. removed features:

See [Changes](Changes) for the full list.

* 4.3 Jan 1 2027

  * Hash table security: the unordered_set and unordered_map collision
    counting policies 1, 4 and 5 are implemented. A flooded bucket gets an
    ordered index, a flat_set or set, with O(log n) lookups. swisstable
    runs its security action once per flooded probe run.
  * Debian packaging.

* 4.2 Dec 29 2026

  * Bugfix release: btree_set erase and extract are O(log n), swisstable
    erase and extract O(probe run), they rebuilt or rehashed everything
    before. btree_set nodes are 8 bytes smaller.
  * string and vector capacities match libstdc++ and libc++, string
    reserve never shrinks. Test mismatches now fail the tests.

* 4.1 Dec 26 2026

  * Completely tested, verified and fuzzed: 100% test coverage (`make
    coverage`, every line and function), 100% formal verification coverage
    (`make verify`, all public methods), and every container is fuzzed
    (`make fuzz`).
  * Added u8string, a Unicode string stored as well-formed UTF-8 and
    compared by canonical equivalence, and u8ident, a secure Unicode
    identifier (UTS #39). u8ident needs libu8ident 0.7, u8string that or
    libunistring.
  * Fixed the many bugs found by fuzzing.
  * swisstable, hashmap insert keep the value of an existing key;
    unordered_map equal also compares the values.

* 4.0 Dec 24 2026

  * Complete and formally verified: `make verify` model checks every public
    method of all containers, algorithm.h and numeric.h with esbmc (100%).
  * Added forward_list/slist, flat_set, flat_multiset, flat_map,
    flat_multimap, inplace_vector, hive, span, strv, bvector, btree_set,
    swisstable, hashmap and ctl/generic.h.
  * All C++ std member functions; the C++ `<numeric>` algorithms.
  * Fixes found by verification in map, unordered_map, unordered_set,
    forward_list, list, vector, deque and algorithm.
  * `CTL_VERSION` 202612, new `CTL_VERSION_STRING` "4.0".
  * Added generic iterators (GI) for insert_generic, assign_generic, merge_range,
    includes_range, equal_range, mismatch, lexicographical_compare, union_range,
    intersection_range, difference_range, symmetric_difference_range,
    search_range, find_first_of_range, find_end_range.
  * Added numeric: iota, iota_range.
  * algorithm: Added shuffle, iter_swap, reverse, reverse_range,
    lexicographical_compare, is_sorted, is_sorted_until.
    Requires now INCLUDE_ALGORITHM
  * array: Added difference, intersection, symmetric_difference, assign_range.
  * set: Added includes, includes_range.
  * string: Added find_if, find_if_not, find_if_range, find_if_not_range, includes,
    includes_range.

* 202102 Feb 22 2021

  * Moved to ctl/ subdir. Use long names.
  * Added unordered_set, map, unordered_map, array.

## Acknowledgements

Thank you https://github.com/glouw/ctl for the initial three-letter variant.

Thank you https://github.com/kully for the Plotly code, and thank you for the general review.

Thank you `smlckz` for the `foreach` cleanup.
