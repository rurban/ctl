/* The edge cases of <ctl/algorithm.h> the container tests do not reach:
   empty and too short containers, values owned by search_n, unique with
   a deque, and the unordered_set stubs. Checked against naive references. */
#include "../test.h"

#define POD
#define T long
#define INCLUDE_ALGORITHM
#include <ctl/deque.h>

#define POD
#define T long
#define INCLUDE_ALGORITHM
#include <ctl/vector.h>

#define POD
#define T long
#define INCLUDE_ALGORITHM
#include <ctl/unordered_set.h>

/* non-POD, heap-owning element. Counts its destructor calls */
typedef struct
{
    long *p;
} box;
static int box_frees;

static box box_init(long value)
{
    box b;
    b.p = (long *)malloc(sizeof(long));
    assert(b.p);
    *b.p = value;
    return b;
}
static void box_free(box *b)
{
    free(b->p);
    b->p = NULL;
    box_frees++;
}
static box box_copy(box *b)
{
    return box_init(*b->p);
}
static int box_equal(box *a, box *b)
{
    return *a->p == *b->p;
}
static int box_less(box *a, box *b)
{
    return *a->p < *b->p;
}

#define T box
#define INCLUDE_ALGORITHM
#include <ctl/deque.h>

#define MAX_N 24

static int long_less(long *a, long *b)
{
    return *a < *b;
}
static int long_equal(long *a, long *b)
{
    return *a == *b;
}
static size_t long_hash(long *a)
{
    return (size_t)*a * 2654435761u;
}
static int long_qsort(const void *a, const void *b)
{
    const long x = *(const long *)a, y = *(const long *)b;
    return (x > y) - (x < y);
}
static int is_odd(long *a)
{
    return *a % 2 != 0;
}

/* The references. An index of n is the end. */

// first index of count consecutive values
static size_t ref_search_n(const long *v, size_t n, size_t count, long value)
{
    if (!count)
        return 0;
    for (size_t i = 0; i + count <= n; i++)
    {
        size_t k = 0;
        while (k < count && v[i + k] == value)
            k++;
        if (k == count)
            return i;
    }
    return n;
}

static size_t ref_adjacent_find(const long *v, size_t n)
{
    for (size_t i = 0; i + 1 < n; i++)
        if (v[i] == v[i + 1])
            return i;
    return n;
}

// first index of the subsequence s. An empty one is found at the begin,
// but not in an empty sequence.
static size_t ref_search(const long *v, size_t n, const long *s, size_t m)
{
    if (!n)
        return n;
    for (size_t i = 0; i + m <= n; i++)
        if (!m || memcmp(&v[i], s, m * sizeof(long)) == 0)
            return i;
    return n;
}

// removes consecutive duplicates in place, returns the new size
static size_t ref_unique(long *v, size_t n)
{
    size_t size = 0;
    for (size_t i = 0; i < n; i++)
        if (!size || v[size - 1] != v[i])
            v[size++] = v[i];
    return size;
}

// The same tests for the deque and the vector of long
#define SEQUENCE_TESTS(A, AT)                                                                                          \
    static A A##_from(const long *v, size_t n)                                                                         \
    {                                                                                                                  \
        A a = A##_init();                                                                                              \
        a.compare = long_less;                                                                                         \
        a.equal = long_equal;                                                                                          \
        for (size_t i = 0; i < n; i++)                                                                                 \
            A##_push_back(&a, v[i]);                                                                                   \
        assert(a.size == n);                                                                                           \
        return a;                                                                                                      \
    }                                                                                                                  \
    static void A##_is(A *a, const long *v, size_t n)                                                                  \
    {                                                                                                                  \
        assert(a->size == n);                                                                                          \
        for (size_t i = 0; i < n; i++)                                                                                 \
            assert(*AT(a, i) == v[i]);                                                                                 \
    }                                                                                                                  \
    /* the index of an iterator, the size for the end */                                                               \
    static size_t A##_pos(A *a, A##_it *it)                                                                            \
    {                                                                                                                  \
        if (A##_it_done(it))                                                                                           \
            return a->size;                                                                                            \
        assert(it->ref == AT(a, A##_it_index(it)));                                                                    \
        return A##_it_index(it);                                                                                       \
    }                                                                                                                  \
    static void A##_test_find_if(const long *v, size_t n)                                                              \
    {                                                                                                                  \
        long even[MAX_N + 1];                                                                                          \
        size_t first_odd = n;                                                                                          \
        A a;                                                                                                           \
        A##_it it;                                                                                                     \
        for (size_t i = 0; i < n; i++)                                                                                 \
        {                                                                                                              \
            even[i] = 2 * v[i];                                                                                        \
            if (first_odd == n && v[i] % 2)                                                                            \
                first_odd = i;                                                                                         \
        }                                                                                                              \
        a = A##_from(even, n);                                                                                         \
        it = A##_find_if(&a, is_odd); /* none */                                                                       \
        assert(A##_it_done(&it) && A##_pos(&a, &it) == n);                                                             \
        it = A##_find_if_not(&a, is_odd);                                                                              \
        assert(A##_pos(&a, &it) == 0 || !n);                                                                           \
        A##_free(&a);                                                                                                  \
        a = A##_from(v, n);                                                                                            \
        it = A##_find_if(&a, is_odd);                                                                                  \
        assert(A##_pos(&a, &it) == first_odd);                                                                         \
        A##_free(&a);                                                                                                  \
    }                                                                                                                  \
    /* two sorted halves of n1 and n2 values */                                                                        \
    static void A##_test_inplace_merge(size_t n1, size_t n2)                                                           \
    {                                                                                                                  \
        long v[2 * MAX_N], sorted[2 * MAX_N];                                                                          \
        const size_t n = n1 + n2;                                                                                      \
        A a;                                                                                                           \
        A##_it first, middle, last;                                                                                    \
        for (size_t i = 0; i < n; i++)                                                                                 \
            v[i] = TEST_RAND(10);                                                                                      \
        qsort(v, n1, sizeof(long), long_qsort);                                                                        \
        qsort(v + n1, n2, sizeof(long), long_qsort);                                                                   \
        memcpy(sorted, v, sizeof(v));                                                                                  \
        qsort(sorted, n, sizeof(long), long_qsort);                                                                    \
        a = A##_from(v, n);                                                                                            \
        first = A##_begin(&a);                                                                                         \
        middle = A##_begin(&a);                                                                                        \
        A##_it_advance(&middle, (long)n1);                                                                             \
        last = A##_end(&a);                                                                                            \
        A##_inplace_merge(&first, &middle, &last);                                                                     \
        A##_is(&a, sorted, n);                                                                                         \
        A##_free(&a);                                                                                                  \
    }                                                                                                                  \
    static void A##_test_search_n(const long *v, size_t n)                                                             \
    {                                                                                                                  \
        A a = A##_from(v, n);                                                                                          \
        for (size_t count = 0; count <= n + 2; count++)                                                                \
            for (long value = 0; value < 3; value++)                                                                   \
            {                                                                                                          \
                A##_it it = A##_search_n(&a, count, value);                                                            \
                assert(A##_pos(&a, &it) == ref_search_n(v, n, count, value));                                          \
            }                                                                                                          \
        A##_is(&a, v, n);                                                                                              \
        A##_free(&a);                                                                                                  \
    }                                                                                                                  \
    static void A##_test_adjacent_find(const long *v, size_t n)                                                        \
    {                                                                                                                  \
        A a = A##_from(v, n);                                                                                          \
        A##_it it = A##_adjacent_find(&a);                                                                             \
        assert(A##_pos(&a, &it) == ref_adjacent_find(v, n));                                                           \
        A##_is(&a, v, n);                                                                                              \
        A##_free(&a);                                                                                                  \
    }                                                                                                                  \
    static void A##_test_search(const long *v, size_t n, const long *s, size_t m)                                      \
    {                                                                                                                  \
        A a = A##_from(v, n);                                                                                          \
        A sub = A##_from(s, m);                                                                                        \
        A##_it range = A##_begin(&sub);                                                                                \
        A##_it it = A##_search(&a, &range);                                                                            \
        assert(A##_pos(&a, &it) == ref_search(v, n, s, m));                                                            \
        A##_is(&a, v, n);                                                                                              \
        A##_is(&sub, s, m);                                                                                            \
        A##_free(&a);                                                                                                  \
        A##_free(&sub);                                                                                                \
    }                                                                                                                  \
    static void A##_test_unique(const long *v, size_t n)                                                               \
    {                                                                                                                  \
        long u[MAX_N + 1];                                                                                             \
        size_t size;                                                                                                   \
        A a = A##_from(v, n);                                                                                          \
        A##_it it = A##_unique(&a);                                                                                    \
        memcpy(u, v, n * sizeof(long));                                                                                \
        size = ref_unique(u, n);                                                                                       \
        A##_is(&a, u, size);                                                                                           \
        assert(A##_it_done(&it) && A##_pos(&a, &it) == size);                                                          \
        A##_free(&a);                                                                                                  \
        /* nothing to do in a done range, also of an empty container */                                                \
        a = A##_from(v, n);                                                                                            \
        it = A##_end(&a);                                                                                              \
        it = A##_unique_range(&it);                                                                                    \
        assert(A##_it_done(&it) && A##_pos(&a, &it) == n);                                                             \
        A##_is(&a, v, n);                                                                                              \
        A##_free(&a);                                                                                                  \
    }                                                                                                                  \
    static void A##_tests(void)                                                                                        \
    {                                                                                                                  \
        static const long hay[] = {1, 2, 1, 2, 3, 3, 3, 0};                                                            \
        static const long needle[] = {1, 2, 3};                                                                        \
        static const long missing[] = {3, 1};                                                                          \
        static const size_t halves[][2] = {{0, 0}, {0, 5}, {5, 0}, {1, 1}, {4, 7}};                                    \
        /* the fixed cases: empty, one value, a longer one */                                                          \
        for (size_t n = 0; n <= LEN(hay); n += n < 2 ? 1 : LEN(hay) - 2)                                               \
        {                                                                                                              \
            A##_test_find_if(hay, n);                                                                                  \
            A##_test_search_n(hay, n);                                                                                 \
            A##_test_adjacent_find(hay, n);                                                                            \
            A##_test_unique(hay, n);                                                                                   \
            A##_test_search(hay, n, needle, LEN(needle));                                                              \
            A##_test_search(hay, n, missing, LEN(missing));                                                            \
            A##_test_search(hay, n, needle, 0);                                                                        \
        }                                                                                                              \
        for (size_t i = 0; i < LEN(halves); i++)                                                                       \
            A##_test_inplace_merge(halves[i][0], halves[i][1]);                                                        \
        for (int loop = 0; loop < 200; loop++)                                                                         \
        {                                                                                                              \
            long v[MAX_N + 1], s[3];                                                                                   \
            const size_t n = (size_t)TEST_RAND(MAX_N + 1);                                                             \
            const size_t m = (size_t)TEST_RAND(4);                                                                     \
            for (size_t i = 0; i < n; i++)                                                                             \
                v[i] = TEST_RAND(3);                                                                                   \
            for (size_t i = 0; i < m; i++)                                                                             \
                s[i] = TEST_RAND(3);                                                                                   \
            A##_test_find_if(v, n);                                                                                    \
            A##_test_search_n(v, n);                                                                                   \
            A##_test_adjacent_find(v, n);                                                                              \
            A##_test_unique(v, n);                                                                                     \
            A##_test_search(v, n, s, m);                                                                               \
            A##_test_inplace_merge((size_t)TEST_RAND(MAX_N), (size_t)TEST_RAND(MAX_N));                                \
        }                                                                                                              \
    }

#define LEN(a) (sizeof(a) / sizeof *(a))
#define VEC_AT(a, i) (&(a)->vector[i])

SEQUENCE_TESTS(deq_long, deq_long_at)
SEQUENCE_TESTS(vec_long, VEC_AT)

// search_n owns its value: it is freed once on every path
static void test_search_n_owned(void)
{
    static const long values[] = {1, 2, 2, 2, 3};
    deq_box a = deq_box_init();
    deq_box_it it;
    int frees;
    a.compare = box_less;
    a.equal = box_equal;

    frees = box_frees;
    it = deq_box_search_n(&a, 1, box_init(2)); // empty
    assert(deq_box_it_done(&it) && box_frees == frees + 1);
    it = deq_box_search_n(&a, 0, box_init(2));
    assert(deq_box_it_done(&it) && box_frees == frees + 2);

    for (size_t i = 0; i < LEN(values); i++)
        deq_box_push_back(&a, box_init(values[i]));
    frees = box_frees;
    it = deq_box_search_n(&a, LEN(values) + 1, box_init(2)); // more than it has
    assert(deq_box_it_done(&it) && box_frees == frees + 1);
    it = deq_box_search_n(&a, 3, box_init(2));
    assert(!deq_box_it_done(&it) && deq_box_it_index(&it) == 1 && *it.ref->p == 2);
    assert(box_frees == frees + 2);
    it = deq_box_search_n(&a, 4, box_init(2));
    assert(deq_box_it_done(&it) && box_frees == frees + 3);
    it = deq_box_search_n(&a, 1, box_init(3));
    assert(!deq_box_it_done(&it) && deq_box_it_index(&it) == 4 && box_frees == frees + 4);
    it = deq_box_search_n(&a, 0, box_init(7));
    assert(!deq_box_it_done(&it) && deq_box_it_index(&it) == 0 && box_frees == frees + 5);
    it = deq_box_search_n(&a, 1, box_init(7));
    assert(deq_box_it_done(&it) && box_frees == frees + 6);

    // unique frees the duplicates
    assert(a.size == LEN(values));
    it = deq_box_unique(&a);
    assert(deq_box_it_done(&it) && a.size == 3 && box_frees == frees + 8);
    for (size_t i = 0; i < a.size; i++)
        assert(*deq_box_at(&a, i)->p == (long)i + 1);
    deq_box_free(&a);
    assert(box_frees == frees + 11);
}

// count, search_n and binary_search own their value too
static void test_owned_values(void)
{
    static const long values[] = {1, 2, 2, 2, 3};
    deq_box a = deq_box_init();
    deq_box_it it;
    int frees = box_frees;
    a.compare = box_less;
    a.equal = box_equal;

    assert(!deq_box_binary_search(&a, box_init(2))); // empty
    assert(box_frees == frees + 1);
    assert(deq_box_count(&a, box_init(2)) == 0);
    assert(box_frees == frees + 2);

    for (size_t i = 0; i < LEN(values); i++)
        deq_box_push_back(&a, box_init(values[i]));
    frees = box_frees;
    assert(deq_box_count(&a, box_init(2)) == 3);
    assert(box_frees == frees + 1);
    assert(deq_box_count(&a, box_init(3)) == 1);
    assert(deq_box_count(&a, box_init(4)) == 0);
    assert(box_frees == frees + 3);
    // the run of 3 at the end is too short
    it = deq_box_search_n(&a, 2, box_init(3));
    assert(deq_box_it_done(&it) && box_frees == frees + 4);
    assert(deq_box_binary_search(&a, box_init(3)));
    assert(!deq_box_binary_search(&a, box_init(0)));
    assert(box_frees == frees + 6);
    assert(a.size == LEN(values));
    deq_box_free(&a);
    assert(box_frees == frees + 6 + (int)LEN(values));
}

// An unordered_set has no order: it is never sorted
static void test_uset(void)
{
    uset_long a = uset_long_init(long_hash, long_equal);
    uset_long_it first, last, *until;
    for (int n = 0; n < 3; n++)
    {
        size_t count = 0;
        first = uset_long_begin(&a);
        last = uset_long_end(&a);
        assert(!uset_long_is_sorted(&first));
        until = uset_long_is_sorted_until(&first, &last);
        assert(until == &first);
        assert(n ? !uset_long_it_done(until) && *until->ref % 2 == 0 : uset_long_it_done(until));
        first = uset_long_find_if(&a, is_odd); // none
        assert(uset_long_it_done(&first));
        first = uset_long_find_if_not(&a, is_odd);
        assert(n ? !uset_long_it_done(&first) && *first.ref % 2 == 0 : uset_long_it_done(&first));
        foreach (uset_long, &a, it)
            count++;
        assert(count == a.size && a.size == (size_t)n * 5);
        for (long i = 0; i < 5; i++)
            uset_long_insert(&a, 2 * (10 * n + i));
    }
    uset_long_insert(&a, 77);
    first = uset_long_find_if(&a, is_odd);
    assert(!uset_long_it_done(&first) && *first.ref == 77);
    uset_long_free(&a);
}

int main(void)
{
    INIT_SRAND;
    (void)seed;
    deq_long_tests();
    vec_long_tests();
    test_search_n_owned();
    test_owned_values();
    test_uset();
    TEST_PASS(__FILE__);
    return 0;
}
