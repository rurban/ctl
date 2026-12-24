/* numeric.h with the default operators (NULL: +, -, *) on integral POD types,
   compared against the STL <numeric>. Values are small, so nothing overflows.
   SPDX-License-Identifier: MIT */
#include "../test.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include <ctl/vector.h>

#define POD
#define T int
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include <ctl/list.h>

#include <algorithm>
#include <list>
#include <numeric>
#include <vector>

static int identity(int *a)
{
    return *a;
}

template <class C, class It> static void ex_scan(It first, It last, int init)
{
    for (; first != last; ++first)
    {
        int t = *first;
        *first = init;
        init += t;
    }
}

#define CHECK_SEQ(A, a, b)                                                                                             \
    {                                                                                                                  \
        assert(a.size == b.size());                                                                                    \
        auto _it = b.begin();                                                                                          \
        foreach (A, &a, _i)                                                                                            \
            assert(*_i.ref == *_it++);                                                                                 \
    }

int main(void)
{
    INIT_SRAND;
    (void)seed;
    const unsigned loops = 200;
    for (unsigned loop = 0; loop < loops; loop++)
    {
        const size_t size = TEST_RAND(64);
        const int init = TEST_RAND(100) - 50;
        vec_int a = vec_int_init();
        list_int l = list_int_init();
        std::vector<int> b;
        for (size_t i = 0; i < size; i++)
        {
            int v = TEST_RAND(41) - 20;
            vec_int_push_back(&a, v);
            list_int_push_back(&l, v);
            b.push_back(v);
        }

        assert(vec_int_accumulate(&a, init, NULL) == std::accumulate(b.begin(), b.end(), init));
        assert(list_int_accumulate(&l, init, NULL) == std::accumulate(b.begin(), b.end(), init));
        assert(vec_int_reduce(&a, init, NULL) == std::accumulate(b.begin(), b.end(), init));
        assert(vec_int_transform_reduce(&a, init, NULL, identity) == std::accumulate(b.begin(), b.end(), init));
        assert(vec_int_inner_product(&a, &a, init, NULL, NULL) ==
               std::inner_product(b.begin(), b.end(), b.begin(), init));
        assert(list_int_inner_product(&l, &l, init, NULL, NULL) ==
               std::inner_product(b.begin(), b.end(), b.begin(), init));
#if __cplusplus >= 201703L
        assert(vec_int_reduce(&a, init, NULL) == std::reduce(b.begin(), b.end(), init));
        assert(vec_int_transform_reduce(&a, init, NULL, identity) ==
               std::transform_reduce(b.begin(), b.end(), init, std::plus<int>(), [](int x) { return x; }));
#endif

        {
            vec_int c = vec_int_copy(&a);
            std::vector<int> d = b;
            vec_int_adjacent_difference(&c, NULL);
            std::adjacent_difference(d.begin(), d.end(), d.begin());
            CHECK_SEQ(vec_int, c, d);
            list_int m = list_int_copy(&l);
            list_int_adjacent_difference(&m, NULL);
            CHECK_SEQ(list_int, m, d);
            list_int_free(&m);
            vec_int_free(&c);
        }
        {
            vec_int c = vec_int_copy(&a);
            std::vector<int> d = b;
            vec_int_partial_sum(&c, NULL);
            std::partial_sum(d.begin(), d.end(), d.begin());
            CHECK_SEQ(vec_int, c, d);
            vec_int_free(&c);
            c = vec_int_copy(&a);
            vec_int_inclusive_scan(&c, NULL);
            CHECK_SEQ(vec_int, c, d);
            list_int m = list_int_copy(&l);
            list_int_partial_sum(&m, NULL);
            CHECK_SEQ(list_int, m, d);
            list_int_free(&m);
            vec_int_free(&c);
        }
        {
            vec_int c = vec_int_copy(&a);
            std::vector<int> d = b;
            vec_int_exclusive_scan(&c, init, NULL);
#if __cplusplus >= 201703L
            std::exclusive_scan(d.begin(), d.end(), d.begin(), init);
#else
            ex_scan<int>(d.begin(), d.end(), init);
#endif
            CHECK_SEQ(vec_int, c, d);
            vec_int_free(&c);
            c = vec_int_copy(&a);
            vec_int_transform_exclusive_scan(&c, init, NULL, identity);
            CHECK_SEQ(vec_int, c, d);
            vec_int_free(&c);
        }
        {
            vec_int c = vec_int_copy(&a);
            std::vector<int> d = b;
            vec_int_transform_inclusive_scan(&c, NULL, identity);
            std::partial_sum(d.begin(), d.end(), d.begin());
            CHECK_SEQ(vec_int, c, d);
            vec_int_free(&c);
        }
        list_int_free(&l);
        vec_int_free(&a);
    }
    TEST_PASS(__FILE__);
    return 0;
}
