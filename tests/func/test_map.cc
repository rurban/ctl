#include "../test.h"
#if __cplusplus < 201103L
#pragma warning "Can only test against C++11 compilers"
OLD_MAIN
#else

#include "strint.hh"

// verifies the whole tree after each insert/erase: O(n^2) with LONG sizes
#ifndef LONG
#define USE_INTERNAL_VERIFY
#endif
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#define T strint
#include <ctl/map.h>

#include <algorithm>
#include <iterator>
#include <map>

#define FOREACH_METH(TEST)                          \
    TEST(INSERT)                                    \
    TEST(INSERT_OR_ASSIGN)                          \
    TEST(ERASE)                                     \
    TEST(CLEAR)                                     \
    TEST(SWAP)                                      \
    TEST(COUNT)                                     \
    TEST(FIND_NODE)                                 \
    TEST(FIND)                                      \
    TEST(COPY)                                      \
    TEST(EQUAL)                                     \
    TEST(UNION)                                     \
    TEST(INTERSECTION)                              \
    TEST(SYMMETRIC_DIFFERENCE)                      \
    TEST(DIFFERENCE)                                \
    TEST(EMPLACE)                                   \
    TEST(EMPLACE_HINT)                              \
    TEST(EXTRACT)                                   \
    TEST(AT)                                        \
    TEST(CONTAINS)                                  \
    TEST(ERASE_IF)                                  \
    TEST(INSERT_RANGE)                              \
    TEST(LOWER_BOUND)                               \
    TEST(UPPER_BOUND)                               \
    TEST(EQUAL_RANGE)                               \
    TEST(MERGE)

#define FOREACH_DEBUG(TEST)                         \
    TEST(FIND_RANGE)                                \
    TEST(FIND_IF)                                   \
    TEST(FIND_IF_NOT)                               \
    TEST(FIND_IF_RANGE)                             \
    TEST(FIND_IF_NOT_RANGE)                         \
    TEST(ALL_OF)                                    \
    TEST(ANY_OF)                                    \
    TEST(NONE_OF)                                   \
    TEST(ALL_OF_RANGE)                              \
    TEST(ANY_OF_RANGE)                              \
    TEST(NONE_OF_RANGE)                             \
    TEST(COUNT_IF)                                  \
    TEST(COUNT_IF_RANGE)                            \
    TEST(COUNT_RANGE)

#define GENERATE_ENUM(x) TEST_##x,
#define GENERATE_NAME(x) #x,

// clang-format off
enum
{
    FOREACH_METH(GENERATE_ENUM)
#ifdef DEBUG
    FOREACH_DEBUG(GENERATE_ENUM)
#endif
    TEST_TOTAL
};
CLANG_DIAG_IGNORE(-Wunneeded-internal-declaration)
// only needed for the size
static const char *test_ok_names[] = { FOREACH_METH(GENERATE_NAME) };
static const int number_ok = sizeof(test_ok_names)/sizeof(char*);
CLANG_DIAG_RESTORE
#ifdef DEBUG
static const char *test_names[] = {
    FOREACH_METH(GENERATE_NAME)
    FOREACH_DEBUG(GENERATE_NAME)
    ""};
#endif
// clang-format on

#define CHECK(_x, _y)                               \
    {                                               \
        assert(_x.size == _y.size());               \
        std::map<std::string, int>::iterator _iter = _y.begin(); \
        foreach (map_strint, &_x, _it)              \
        {                                           \
            assert(_it.ref->value == _iter->second);\
            _iter++;                                \
        }                                           \
        map_strint_it _it = map_strint_begin(&_x);  \
        for (auto &_d : _y)                         \
        {                                           \
            assert(_it.ref->value == _d.second);    \
            map_strint_it_next(&_it);               \
        }                                           \
    }

static char *new_rand_str()
{
    char *c_char = (char *)calloc(36, 1);
    snprintf(c_char, 36, "%c%d", 48 + (rand() % 74), rand());
    return c_char;
}

// the CTL map set algorithms compare keys, not (key, value) pairs
static bool key_less(const std::pair<const std::string, int> &x, const std::pair<const std::string, int> &y)
{
    return x.first < y.first;
}

static void setup_sets(map_strint *a, std::map<std::string, int> &b)
{
    size_t iters = TEST_RAND(TEST_MAX_SIZE);
    *a = map_strint_init(strint_compare);
    a->equal = strint_equal;
    for (size_t inserts = 0; inserts < iters; inserts++)
    {
        char *key = new_rand_str();
        const int vb = TEST_RAND(TEST_MAX_SIZE);
        map_strint_insert(a, strint_init(str_init(key), vb));
        b.insert(STRINT{key, vb}); // or std::pair<std::string,int>(key,vb));
        free(key);
    }
}

// an existing key, or a new random one. caller owns the returned key.
static strint pick_key(map_strint *a)
{
    if (a->size && TEST_RAND(2))
    {
        map_strint_it it = map_strint_begin(a);
        map_strint_it_advance(&it, TEST_RAND(a->size));
        return strint_copy(it.ref);
    }
    char *key = new_rand_str();
    strint kd = strint_init(str_init(key), (int)TEST_RAND(TEST_MAX_SIZE));
    free(key);
    return kd;
}

int main(void)
{
    int fail = 0;
    INIT_SRAND;
    INIT_TEST_LOOPS(10,false);
    for (unsigned loop = 0; loop < loops; loop++)
    {
        map_strint a;
        std::map<std::string, int> b;
        setup_sets(&a, b);
        int which;
        if (tests.size)
        {
            which = *queue_int_front(&tests);
            queue_int_pop(&tests);
        }
        else
            which = (test >= 0 ? test : TEST_RAND(TEST_TOTAL));
        LOG("TEST %s %d (size %zu)\n", test_names[which], which, a.size);
        RECORD_WHICH;
        switch (which)
        {
        case TEST_INSERT: {
            char *key = new_rand_str();
            const int vb = TEST_RAND(TEST_MAX_SIZE);
            map_strint_insert(&a, strint_init(str_init(key), vb));
            b.insert(STRINT{key, vb});
            free(key);
            CHECK(a, b);
            break;
        }
        case TEST_INSERT_OR_ASSIGN: {
            char *key = new_rand_str();
            int vb = TEST_RAND(TEST_MAX_SIZE);
            map_strint_insert_or_assign(&a, strint_init(str_init(key), vb));
            b.insert_or_assign(key, vb);
            CHECK(a, b);
            // an existing key gets the new value, the size stays
            const size_t size = a.size;
            map_strint_it it = map_strint_insert_or_assign(&a, strint_init(str_init(key), vb + 1));
            b.insert_or_assign(key, vb + 1);
            assert(a.size == size && it.ref->value == vb + 1 && !strcmp(it.ref->key.vector, key));
            int found = 0;
            it = map_strint_insert_or_assign_found(&a, strint_init(str_init(key), vb + 2), &found);
            b.insert_or_assign(key, vb + 2);
            assert(found == 1 && a.size == size && it.ref->value == vb + 2);
            free(key);
            CHECK(a, b);
            break;
        }
        case TEST_ERASE: {
            const size_t erases = TEST_RAND(TEST_MAX_SIZE) / 4;
            for (size_t i = 0; i < erases; i++)
                if (a.size > 0)
                {
                    char *key = new_rand_str();
                    const int value = TEST_RAND(TEST_MAX_SIZE);
                    strint kd = strint_init(str_init(key), value);
                    map_strint_erase(&a, kd);
                    b.erase(key);
                    free(key);
                    CHECK(a, b);
                    strint_free(&kd);
                }
            CHECK(a, b);
            break;
        }
        case TEST_SWAP: {
            map_strint aa = map_strint_copy(&a);
            map_strint aaa = map_strint_init(strint_compare);
            std::map<std::string, int> bb = b;
            std::map<std::string, int> bbb;
            map_strint_swap(&aaa, &aa);
            std::swap(bb, bbb);
            CHECK(aaa, bbb);
            map_strint_free(&aaa);
            CHECK(a, b);
            break;
        }
        case TEST_COUNT: {
            char *key = new_rand_str();
            int value = TEST_RAND(TEST_MAX_SIZE);
            strint kd = strint_init(str_init(key), value);
            int aa = map_strint_count(&a, kd); // consumes kd
            int bb = b.count(key);
            free(key);
            assert(aa == bb);
            CHECK(a, b);
            break;
        }
        case TEST_FIND_NODE: {
            char *key = new_rand_str();
            const int value = TEST_RAND(TEST_MAX_SIZE);
            strint kd = strint_init(str_init(key), value);
            map_strint_node *aa = map_strint_find_node(&a, kd);
            auto bb = b.find(key);
            free(key);
            if (bb == b.end())
            {
                map_strint_it e = map_strint_end(&a);
                assert(e.node == aa);
            }
            else
                assert(bb->second == aa->value.value);
            CHECK(a, b);
            strint_free(&kd);
            break;
        }
        case TEST_FIND: {
            char *key = new_rand_str();
            const int value = TEST_RAND(TEST_MAX_SIZE);
            strint kd = strint_init(str_init(key), value);
            map_strint_it it = map_strint_find(&a, kd);
            auto bb = b.find(key);
            free(key);
            if (bb == b.end())
                assert(map_strint_it_done(&it));
            else
                assert(bb->second == it.ref->value);
            CHECK(a, b);
            strint_free(&kd);
            break;
        }
        case TEST_CLEAR: {
            b.clear();
            map_strint_clear(&a);
            CHECK(a, b);
            break;
        }
        case TEST_CONTAINS: // C++20
        {
            strint kd = pick_key(&a);
            std::string key(kd.key.vector);
            int aa = map_strint_contains(&a, kd); // consumes kd
            int bb = b.count(key) == 1;
            assert(aa == bb);
            CHECK(a, b);
            break;
        }
        case TEST_INSERT_RANGE: {
            map_strint aa;
            std::map<std::string, int> bb;
            setup_sets(&aa, bb);
            map_strint_it r = map_strint_begin(&aa);
            map_strint_insert_range(&a, &r);
            b.insert(bb.begin(), bb.end());
            CHECK(a, b);
            CHECK(aa, bb);
            map_strint_free(&aa);
            break;
        }
        case TEST_LOWER_BOUND:
        case TEST_UPPER_BOUND: {
            strint kd = pick_key(&a);
            std::string key(kd.key.vector);
            bool lower = which == TEST_LOWER_BOUND;
            map_strint_it it = lower ? map_strint_lower_bound(&a, kd)
                                     : map_strint_upper_bound(&a, kd); // consumes kd
            auto iter = lower ? b.lower_bound(key) : b.upper_bound(key);
            if (iter == b.end())
                assert(map_strint_it_done(&it));
            else
            {
                assert(!map_strint_it_done(&it));
                assert(iter->first == it.ref->key.vector);
                assert(iter->second == it.ref->value);
            }
            CHECK(a, b);
            break;
        }
        case TEST_EQUAL_RANGE: {
            strint kd = pick_key(&a);
            std::string key(kd.key.vector);
            map_strint_it lo, hi;
            map_strint_equal_range(&a, kd, &lo, &hi); // consumes kd
            auto pair = b.equal_range(key);
            long dist = 0;
            for (map_strint_it i = lo; i.node != hi.node; map_strint_it_next(&i))
                dist++;
            assert(dist == std::distance(pair.first, pair.second));
            if (pair.first == b.end())
                assert(map_strint_it_done(&lo));
            else
                assert(pair.first->first == lo.ref->key.vector);
            if (pair.second == b.end())
                assert(map_strint_it_done(&hi));
            else
                assert(pair.second->first == hi.ref->key.vector);
            CHECK(a, b);
            break;
        }
        case TEST_MERGE: {
            map_strint aa;
            std::map<std::string, int> bb;
            setup_sets(&aa, bb);
            map_strint aaa = map_strint_merge(&a, &aa);
            std::map<std::string, int> bbb;
            std::merge(b.begin(), b.end(), bb.begin(), bb.end(), std::inserter(bbb, bbb.begin()), b.value_comp());
            CHECK(a, b);
            CHECK(aa, bb);
            CHECK(aaa, bbb);
            map_strint_free(&aa);
            map_strint_free(&aaa);
            break;
        }
        case TEST_ERASE_IF: {
#if __cpp_lib_erase_if >= 202002L
            size_t a_erases = map_strint_erase_if(&a, strint_isupper);
            size_t b_erases = std::erase_if(b, STRINT_isupper);
            assert(a_erases == b_erases);
            CHECK(a, b);
#endif
            break;
        }
        case TEST_EMPLACE: {
            strint kd = pick_key(&a);
            std::string key(kd.key.vector);
            const int vb = kd.value;
            map_strint_it it = map_strint_emplace(&a, &kd);
            auto pair = b.emplace(key, vb);
            assert(it.ref->value == pair.first->second);
            CHECK(a, b);
            break;
        }
        case TEST_EMPLACE_HINT: {
            strint kd = pick_key(&a);
            std::string key(kd.key.vector);
            const int vb = kd.value;
            size_t r = TEST_RAND(a.size + 1);
            map_strint_it hint = map_strint_begin(&a);
            map_strint_it_advance(&hint, r);
            auto bhint = b.begin();
            std::advance(bhint, r);
            map_strint_it it = map_strint_emplace_hint(&hint, &kd);
            auto iter = b.emplace_hint(bhint, key, vb);
            assert(!strcmp(it.ref->key.vector, iter->first.c_str()));
            assert(it.ref->value == iter->second);
            CHECK(a, b);
            break;
        }
        case TEST_EXTRACT: {
            strint kd = pick_key(&a);
            std::string key(kd.key.vector);
            bool found;
            strint d = map_strint_extract(&a, kd, &found);
#if __cpp_lib_node_extract >= 201606L
            auto nh = b.extract(key);
            assert(found == !nh.empty());
            if (found)
                assert(d.value == nh.mapped());
#else
            assert(found == (b.erase(key) == 1));
#endif
            if (found)
            {
                assert(key == d.key.vector);
                strint_free(&d);
            }
            strint_free(&kd);
            CHECK(a, b);
            break;
        }
        case TEST_AT: {
            if (!a.size)
                break;
            map_strint_it it = map_strint_begin(&a);
            map_strint_it_advance(&it, TEST_RAND(a.size));
            strint kd = strint_copy(it.ref);
            std::string key(kd.key.vector);
            strint *p = map_strint_at(&a, kd);
            assert(p && p->value == b.at(key));
            p->value++;
            b.at(key)++;
            strint_free(&kd);
            CHECK(a, b);
            break;
        }
        case TEST_COPY: { // C++20
            map_strint aa = map_strint_copy(&a);
            std::map<std::string, int> bb = b;
            CHECK(aa, bb);
            map_strint_free(&aa);
            CHECK(a, b);
            break;
        }
        case TEST_EQUAL: {
            map_strint aa = map_strint_copy(&a);
            std::map<std::string, int> bb = b;
            assert(map_strint_equal(&a, &aa));
            assert(b == bb);
            map_strint_free(&aa);
            CHECK(a, b);
            break;
        }
        case TEST_UNION: {
            map_strint aa;
            std::map<std::string, int> bb;
            setup_sets(&aa, bb);
            map_strint aaa = map_strint_union(&a, &aa);
            std::map<std::string, int> bbb;
            std::set_union(b.begin(), b.end(), bb.begin(), bb.end(), std::inserter(bbb, bbb.begin()), key_less);
            CHECK(a, b);
            CHECK(aa, bb);
            CHECK(aaa, bbb);
            map_strint_free(&aa);
            map_strint_free(&aaa);
            break;
        }
        case TEST_INTERSECTION: {
            map_strint aa;
            std::map<std::string, int> bb;
            setup_sets(&aa, bb);
            map_strint aaa = map_strint_intersection(&a, &aa);
            std::map<std::string, int> bbb;
            std::set_intersection(b.begin(), b.end(), bb.begin(), bb.end(), std::inserter(bbb, bbb.begin()), key_less);
            CHECK(a, b);
            CHECK(aa, bb);
            CHECK(aaa, bbb);
            map_strint_free(&aa);
            map_strint_free(&aaa);
            break;
        }
        case TEST_SYMMETRIC_DIFFERENCE: {
            map_strint aa;
            std::map<std::string, int> bb;
            setup_sets(&aa, bb);
            map_strint aaa = map_strint_symmetric_difference(&a, &aa);
            std::map<std::string, int> bbb;
            std::set_symmetric_difference(b.begin(), b.end(), bb.begin(), bb.end(), std::inserter(bbb, bbb.begin()), key_less);
            CHECK(a, b);
            CHECK(aa, bb);
            CHECK(aaa, bbb);
            map_strint_free(&aa);
            map_strint_free(&aaa);
            break;
        }
        case TEST_DIFFERENCE: {
            map_strint aa;
            std::map<std::string, int> bb;
            setup_sets(&aa, bb);
            map_strint aaa = map_strint_difference(&a, &aa);
            std::map<std::string, int> bbb;
            std::set_difference(b.begin(), b.end(), bb.begin(), bb.end(), std::inserter(bbb, bbb.begin()), key_less);
            CHECK(a, b);
            CHECK(aa, bb);
            CHECK(aaa, bbb);
            map_strint_free(&aa);
            map_strint_free(&aaa);
            break;
        }
        }
        CHECK(a, b);
        map_strint_free(&a);
    }
    FINISH_TEST(__FILE__);
}

#endif // C++11
