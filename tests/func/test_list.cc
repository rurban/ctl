#include "../test.h"
#if __cplusplus < 201103L
#pragma warning "Can only test against C++11 compilers"
OLD_MAIN
#else

#include "digi.hh"

#define USE_INTERNAL_VERIFY
#define T digi
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include <ctl/list.h>

#include <list>
#include <algorithm>
#include <iterator>
#include <numeric>
#ifdef NEED_RANDOM_ENGINE
#include <random>
#endif
#include <vector>

#define FOREACH_METH(TEST)                                                                                             \
    TEST(PUSH_BACK)                                                                                                    \
    TEST(PUSH_FRONT)                                                                                                   \
    TEST(POP_BACK)                                                                                                     \
    TEST(POP_FRONT)                                                                                                    \
    TEST(ERASE)                                                                                                        \
    TEST(INSERT) /* 5 */                                                                                               \
    TEST(CLEAR)                                                                                                        \
    TEST(RESIZE)                                                                                                       \
    TEST(ASSIGN)                                                                                                       \
    TEST(ASSIGN_RANGE)                                                                                                 \
    TEST(ASSIGN_GENERIC)                                                                                               \
    TEST(SWAP)                                                                                                         \
    TEST(COPY)                                                                                                         \
    TEST(REVERSE)                                                                                                      \
    TEST(REMOVE)                                                                                                       \
    TEST(EMPLACE)                                                                                                      \
    TEST(EMPLACE_FRONT)                                                                                                \
    TEST(EMPLACE_BACK) /* 16 */                                                                                        \
    TEST(REMOVE_IF)                                                                                                    \
    TEST(ERASE_IF)                                                                                                     \
    TEST(INSERT_GENERIC)                                                                                               \
    TEST(SPLICE)                                                                                                       \
    TEST(SPLICE_IT)                                                                                                    \
    TEST(SPLICE_RANGE)                                                                                                 \
    TEST(MERGE)                                                                                                        \
    TEST(MERGE_RANGE)                                                                                                  \
    TEST(EQUAL)                                                                                                        \
    TEST(EQUAL_VALUE)                                                                                                  \
    TEST(EQUAL_RANGE)                                                                                                  \
    TEST(SORT)                                                                                                         \
    TEST(UNIQUE)                                                                                                       \
    TEST(FIND)                                                                                                         \
    TEST(FIND_IF)                                                                                                      \
    TEST(FIND_IF_NOT)                                                                                                  \
    TEST(ALL_OF)                                                                                                       \
    TEST(ANY_OF)                                                                                                       \
    TEST(NONE_OF)                                                                                                      \
    TEST(COUNT)                                                                                                        \
    TEST(COUNT_IF)                                                                                                     \
    TEST(COUNT_RANGE)                                                                                                  \
    TEST(COUNT_IF_RANGE)                                                                                               \
    TEST(ALL_OF_RANGE)                                                                                                 \
    TEST(ANY_OF_RANGE)                                                                                                 \
    TEST(NONE_OF_RANGE)                                                                                                \
    TEST(FIND_RANGE)                                                                                                   \
    TEST(FIND_IF_RANGE)                                                                                                \
    TEST(FIND_IF_NOT_RANGE)                                                                                            \
    TEST(INSERT_COUNT) /* 42 */                                                                                        \
    TEST(INSERT_RANGE)                                                                                                 \
    TEST(ERASE_RANGE)                                                                                                  \
    TEST(INCLUDES)                                                                                                     \
    TEST(INCLUDES_RANGE)                                                                                               \
    TEST(UNION)                                                                                                        \
    TEST(INTERSECTION)                                                                                                 \
    TEST(DIFFERENCE)                                                                                                   \
    TEST(SYMMETRIC_DIFFERENCE)                                                                                         \
    TEST(UNION_RANGE)                                                                                                  \
    TEST(INTERSECTION_RANGE)                                                                                           \
    TEST(DIFFERENCE_RANGE)                                                                                             \
    TEST(SYMMETRIC_DIFFERENCE_RANGE)                                                                                   \
    TEST(GENERATE)                                                                                                     \
    TEST(GENERATE_RANGE)                                                                                               \
    TEST(GENERATE_N)                                                                                                   \
    TEST(TRANSFORM)                                                                                                    \
    TEST(TRANSFORM_IT)                                                                                                 \
    TEST(TRANSFORM_RANGE)                                                                                              \
    TEST(GENERATE_N_RANGE)                                                                                             \
    TEST(ERASE_GENERIC)                                                                                                \
    TEST(ADVANCE_END)                                                                                                  \
    TEST(IOTA)                                                                                                         \
    TEST(IOTA_RANGE)                                                                                                   \
    TEST(ACCUMULATE)                                                                                                   \
    TEST(ACCUMULATE_RANGE)                                                                                             \
    TEST(REDUCE)                                                                                                       \
    TEST(REDUCE_RANGE)                                                                                                 \
    TEST(TRANSFORM_REDUCE)                                                                                             \
    TEST(TRANSFORM_REDUCE_RANGE)                                                                                       \
    TEST(INNER_PRODUCT)                                                                                                \
    TEST(INNER_PRODUCT_RANGE)                                                                                          \
    TEST(ADJACENT_DIFFERENCE)                                                                                          \
    TEST(ADJACENT_DIFFERENCE_RANGE)                                                                                    \
    TEST(PARTIAL_SUM)                                                                                                  \
    TEST(PARTIAL_SUM_RANGE)                                                                                            \
    TEST(INCLUSIVE_SCAN)                                                                                               \
    TEST(INCLUSIVE_SCAN_RANGE)                                                                                         \
    TEST(EXCLUSIVE_SCAN)                                                                                               \
    TEST(EXCLUSIVE_SCAN_RANGE)                                                                                         \
    TEST(TRANSFORM_INCLUSIVE_SCAN)                                                                                     \
    TEST(TRANSFORM_INCLUSIVE_SCAN_RANGE)                                                                               \
    TEST(TRANSFORM_EXCLUSIVE_SCAN)                                                                                     \
    TEST(TRANSFORM_EXCLUSIVE_SCAN_RANGE)                                                                               \
    TEST(COPY_IF)                                                                                                      \
    TEST(COPY_IF_RANGE)                                                                                                \
    TEST(MISMATCH)                                                                                                     \
    TEST(SEARCH)                                                                                                       \
    TEST(SEARCH_RANGE)                                                                                                 \
    TEST(SEARCH_N)                                                                                                     \
    TEST(SEARCH_N_RANGE)                                                                                               \
    TEST(ADJACENT_FIND)                                                                                                \
    TEST(ADJACENT_FIND_RANGE)                                                                                          \
    TEST(FIND_FIRST_OF)                                                                                                \
    TEST(FIND_FIRST_OF_RANGE)                                                                                          \
    TEST(FIND_END)                                                                                                     \
    TEST(FIND_END_RANGE)                                                                                               \
    TEST(UNIQUE_RANGE)                                                                                                 \
    TEST(LOWER_BOUND)                                                                                                  \
    TEST(UPPER_BOUND)                                                                                                  \
    TEST(LOWER_BOUND_RANGE)                                                                                            \
    TEST(UPPER_BOUND_RANGE)                                                                                            \
    TEST(BINARY_SEARCH)                                                                                                \
    TEST(BINARY_SEARCH_RANGE)                                                                                          \
    TEST(LEXICOGRAPHICAL_COMPARE)                                                                                      \
    TEST(IS_SORTED)                                                                                                    \
    TEST(IS_SORTED_UNTIL)                                                                                              \
    TEST(REVERSE_RANGE)                                                                                                \
    TEST(SHUFFLE) /* not in the STL*/

#define FOREACH_DEBUG(TEST)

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


void print_lst(list_digi *a)
{
    list_foreach_ref(list_digi, a, it) printf("%d ", *it.ref->value);
    printf("\n");
}
void print_lst_range(list_digi_it it)
{
    list_digi *a = it.container;
    list_digi_node *n = a->head;
    for(; n != it.node; n = n->next)
        printf("%d ", *n->value.value);
    printf("[");
    for(; n != it.end; n = n->next)
        printf("%d ", *n->value.value);
    printf(") ");
    for(; n != a->tail; n = n->next)
        printf("%d ", *n->value.value);
    printf("\n");
}

void print_list(std::list<DIGI> &b)
{
    for (auto &d : b)
        printf("%d ", *d.value);
    printf("\n");
}

#ifdef DEBUG
#define TEST_MAX_VALUE 15
#ifndef LONG
#undef TEST_MAX_SIZE
#define TEST_MAX_SIZE 20
#endif
#else
#define print_lst(x)
#define print_lst_range(x)
#define print_list(x)
#define TEST_MAX_VALUE INT_MAX
#endif
#ifdef CBMC
# undef TEST_MAX_SIZE
# undef TEST_MAX_LOOPS
# define TEST_MAX_SIZE 4
# define TEST_MAX_LOOPS 1
#endif

int middle(list_digi *a)
{
    if (!a->size)
        return 0;
    return (*list_digi_front(a)->value - *list_digi_back(a)->value) / 2;
}

int median(list_digi *a)
{
    list_digi_it it = list_digi_begin(a);
    list_digi_it_advance(&it, a->size / 2);
    return a->size ? *it.ref->value : 0;
}

int random_element(list_digi *a)
{
    const size_t index = TEST_RAND(a->size);
    list_digi_it it = list_digi_begin(a);
    list_digi_it_advance(&it, index);
    return a->size ? *it.ref->value : 0;
}

int pick_random(list_digi *a)
{
    switch (TEST_RAND(4))
    {
    case 0:
        return middle(a);
    case 1:
        return median(a);
    case 2:
        return random_element(a);
    case 3:
        return TEST_RAND(TEST_MAX_VALUE);
    }
    assert(0);
}

#define CHECK(_x, _y)                                                                                                  \
    {                                                                                                                  \
        assert(_x.size == _y.size());                                                                                  \
        assert(list_digi_empty(&_x) == _y.empty());                                                                    \
        if (_x.size > 0)                                                                                               \
        {                                                                                                              \
            assert(*_y.front().value == *list_digi_front(&_x)->value);                                                 \
            assert(*_y.back().value == *list_digi_back(&_x)->value);                                                   \
        }                                                                                                              \
        std::list<DIGI>::iterator _iter = _y.begin();                                                                  \
        list_foreach_ref(list_digi, &_x, _it)                                                                          \
        {                                                                                                              \
            LOG("%d ", *_it.ref->value);                                                                       \
            assert(*_it.ref->value == *_iter->value);                                                                  \
            _iter++;                                                                                                   \
        }                                                                                                              \
        LOG("\n");                                                                                                     \
        list_digi_it _it = list_digi_begin(&_x);                                                                       \
        for (auto &_d : _y)                                                                                            \
        {                                                                                                              \
            assert(*_it.ref->value == *_d.value);                                                                      \
            list_digi_it_next(&_it);                                                                                   \
        }                                                                                                              \
    }

#define LOG_ITER(_it, b, _iter, line)                                                                                  \
    if ((_it)->node != NULL)                                                                                           \
    {                                                                                                                  \
        if (_iter == b.end())                                                                                          \
            printf("STL iter at end, line %u FAIL\n", line);                                                           \
        if (*((_it)->ref->value) != *(*_iter).value)                                                                   \
            printf("iter %d vs %d, line %u FAIL\n", *((_it)->ref->value), *(*_iter).value, line);                      \
    }                                                                                                                  \
    else                                                                                                               \
        assert(_iter == b.end())
#define CHECK_ITER(_it, b, _iter)                                                                                      \
    if (!list_digi_it_done(&(_it)))                                                                                    \
    {                                                                                                                  \
        assert(_iter != b.end());                                                                                      \
        assert(*(_it).ref->value == *(*_iter).value);                                                                  \
    }                                                                                                                  \
    else                                                                                                               \
        assert(_iter == b.end())
#define CHECK_RANGE(_it, _iter, b_end)                                                                                 \
    if (!list_digi_it_done(&(_it)))                                                                                    \
    {                                                                                                                  \
        assert(_iter != b_end);                                                                                        \
        assert(*(_it).ref->value == *(*_iter).value);                                                                  \
    }                                                                                                                  \
    else                                                                                                               \
        assert(_iter == b_end)

// C++17 exclusive scans for older standards
template <class It, class F, class G> static void ex_scan(It first, It last, DIGI init, F op, G tr)
{
    for (; first != last; ++first)
    {
        DIGI t = tr(*first);
        *first = init;
        init = op(init, t);
    }
}
#if __cplusplus < 201703L
static DIGI DIGI_id(const DIGI &d)
{
    return d;
}
#endif

static void setup_lists(list_digi *a, std::list<DIGI> &b, size_t size, int *max_value)
{
    *a = list_digi_init();
    a->compare = digi_compare;
    a->equal = digi_equal;
    for (size_t pushes = 0; pushes < size; pushes++)
    {
        int value = TEST_RAND(TEST_MAX_VALUE - 1); // SEE COMMENT IN CASE MERGE.
        if (max_value && value > *max_value)
            *max_value = value;
        list_digi_push_back(a, digi_init(value));
        b.push_back(DIGI{value});
    }
}

// list_digi_it* first_a;
// _List_iterator<DIGI>* first_b, *last_b;
static void get_random_iters(list_digi *a, list_digi_it *first_a, std::list<DIGI> &b,
                             std::list<DIGI>::iterator &first_b, std::list<DIGI>::iterator &last_b)
{
    list_digi_it last_a;
    size_t r1 = TEST_RAND(a->size / 2);
    const size_t rnd = TEST_RAND(a->size / 2);
    size_t r2 = MIN(r1 + rnd, a->size);
    LOG("iters %zu, %zu of %zu\n", r1, r2, a->size);
    if (a->size)
    {
        list_digi_it it1 = list_digi_begin(a);
        list_digi_it_advance(&it1, r1);
        first_b = b.begin();
        for (size_t i = 0; i < r1; i++)
        {
            first_b++;
        }
        *first_a = it1;
        if (r1 == r2)
        {
            last_a = it1;
            last_b = first_b;
            first_a->end = last_a.node;
        }
        else if (r2 == a->size)
        {
            last_a = list_digi_end(a);
            last_b = b.end();
        }
        else
        {
            list_digi_it it2 = list_digi_begin(a);
            list_digi_it_advance(&it2, r2);
            last_b = b.begin();
            for (size_t i = 0; i < r2; i++)
                last_b++;
            last_a = it2;
        }
    }
    else
    {
        list_digi_it end = list_digi_end(a);
        *first_a = end;
        last_a = end;
        last_a.end = first_a->node;
        first_b = b.begin();
        last_b = b.end();
    }
    first_a->end = last_a.node;
}

static list_digi list_of(const std::vector<int> &v)
{
    list_digi a = list_digi_init();
    a.equal = digi_equal;
    a.compare = digi_compare;
    for (size_t i = 0; i < v.size(); i++)
        list_digi_push_back(&a, digi_init(v[i]));
    return a;
}

static void expect_list(list_digi *a, const std::vector<int> &v)
{
    size_t i = 0;
    list_digi_verify(a);
    assert(a->size == v.size());
    for (list_digi_node *n = a->head; n; n = n->next)
        assert(*n->value.value == v[i++]);
    assert(i == v.size());
    for (list_digi_node *n = a->tail; n; n = n->prev)
        assert(*n->value.value == v[--i]);
    assert(i == 0);
}

// deterministic paths the random sequences with random values seldom reach
static void test_edge_cases(void)
{
    list_digi a, b;
    list_digi_it first, last, it;
    list_digi_it *pos;
    digi key;

    // iterator and node helpers
    a = list_of({1, 2, 3, 4});
    first = list_digi_begin(&a);
    last = list_digi_begin(&a);
    list_digi_it_advance(&last, 2);
    list_digi_it_range(&first, &last);
    assert(first.end == last.node);
    assert(last.end == last.node);
    assert(list_digi_it_distance_range(&first) == 2);
    it = list_digi_begin(&a);
    list_digi_it_set_pos(&it, &last);
    assert(it.node == last.node);
    assert(*list_digi_it_ref(&it)->value == 3);
    assert(list_digi_node_next(a.head) == a.head->next);
    assert(*list_digi_node_next(a.head)->value.value == 2);
    assert(list_digi_node_next(a.tail) == NULL);

    // advance backwards, also from end(). NULL before begin
    it = list_digi_end(&a);
    assert(list_digi_it_advance(&it, -1) == &it);
    assert(it.node == a.tail);
    assert(*it.ref->value == 4);
    assert(list_digi_it_advance(&it, -2) == &it);
    assert(*it.ref->value == 2);
    assert(list_digi_it_advance(&it, -2) == NULL);
    assert(*it.ref->value == 2);
    assert(list_digi_it_advance(&it, -1) == &it);
    assert(it.node == a.head);

    // advance_end forwards, stays when leaving the list
    it = list_digi_begin(&a);
    it.end = it.node;
    list_digi_it_advance_end(&it, 2);
    assert(it.end == a.head->next->next);
    assert(list_digi_it_distance_range(&it) == 2);
    list_digi_it_advance_end(&it, 3); // too far
    assert(it.end == a.head->next->next);
    list_digi_it_advance_end(&it, 2);
    assert(it.end == NULL);
    list_digi_it_advance_end(&it, 1);
    assert(it.end == NULL);
    list_digi_it_advance_end(&it, -1);
    assert(it.end == a.tail);
    list_digi_it_advance_end(&it, -4); // before the range start
    assert(it.end == a.tail);
    list_digi_it_advance_end(&it, -3);
    assert(it.end == a.head);

    // connect before end() and after a middle node
    list_digi_connect_before(&a, NULL, list_digi_node_init(digi_init(5)));
    expect_list(&a, {1, 2, 3, 4, 5});
    list_digi_connect_after(&a, a.head, list_digi_node_init(digi_init(9)));
    expect_list(&a, {1, 9, 2, 3, 4, 5});
    list_digi_free(&a);

    // insert_count: in the middle, at the end, none
    a = list_of({1, 2});
    it = list_digi_begin(&a);
    list_digi_it_advance(&it, 1);
    pos = list_digi_insert_count(&it, 2, digi_init(7));
    assert(pos == &it);
    expect_list(&a, {1, 7, 7, 2});
    assert(pos->node == a.head->next);
    assert(*pos->ref->value == 7);
    it = list_digi_end(&a);
    pos = list_digi_insert_count(&it, 2, digi_init(8));
    expect_list(&a, {1, 7, 7, 2, 8, 8});
    assert(pos->node == a.tail->prev);
    assert(*pos->ref->value == 8);
    it = list_digi_begin(&a);
    pos = list_digi_insert_count(&it, 0, digi_init(6));
    expect_list(&a, {1, 7, 7, 2, 8, 8});
    assert(pos->node == a.head);
    list_digi_free(&a);

    // insert_range at the end and in the middle
    a = list_of({1, 2});
    b = list_of({3, 4, 5});
    it = list_digi_end(&a);
    first = list_digi_begin(&b);
    pos = list_digi_insert_range(&it, &first);
    expect_list(&a, {1, 2, 3, 4, 5});
    expect_list(&b, {3, 4, 5});
    assert(*pos->ref->value == 3);
    assert(pos->node == a.head->next->next);
    it = list_digi_begin(&a);
    first = list_digi_begin(&b);
    last = list_digi_begin(&b);
    list_digi_it_advance(&last, 2);
    list_digi_it_range(&first, &last);
    pos = list_digi_insert_range(&it, &first);
    expect_list(&a, {3, 4, 1, 2, 3, 4, 5});
    assert(pos->node == a.head);
    list_digi_free(&a);

    // insert_generic at the end and in the middle, unique with runs
    a = list_of({1, 1});
    it = list_digi_end(&a);
    first = list_digi_begin(&b);
    list_digi_insert_generic(&it, &first);
    expect_list(&a, {1, 1, 3, 4, 5});
    it = list_digi_begin(&a);
    list_digi_it_advance(&it, 2);
    first = list_digi_begin(&b);
    list_digi_it_advance(&first, 1);
    list_digi_insert_generic(&it, &first);
    expect_list(&a, {1, 1, 4, 5, 3, 4, 5});
    list_digi_free(&a);
    a = list_of({1, 1, 1, 2, 3, 3});
    list_digi_unique(&a);
    expect_list(&a, {1, 2, 3});
    list_digi_free(&a);

    // splice and splice_range into an empty list
    a = list_digi_init();
    a.compare = digi_compare;
    a.equal = digi_equal;
    it = list_digi_end(&a);
    list_digi_splice(&it, &b);
    expect_list(&a, {3, 4, 5});
    expect_list(&b, {});
    it = list_digi_end(&b);
    first = list_digi_begin(&a);
    list_digi_splice_range(&it, &first);
    expect_list(&a, {});
    expect_list(&b, {3, 4, 5});
    list_digi_free(&a);
    list_digi_free(&b);

    // iter_swap: neighbours in both orders, with the tail, across lists
    a = list_of({1, 2, 3, 4});
    first = list_digi_begin(&a);
    list_digi_it_advance(&first, 1);
    last = list_digi_begin(&a);
    list_digi_iter_swap(&first, &last); // second with first
    expect_list(&a, {2, 1, 3, 4});
    assert(*first.ref->value == 1);
    assert(*last.ref->value == 2);
    assert(last.node == a.head);
    list_digi_iter_swap(&last, &first); // first with second
    expect_list(&a, {1, 2, 3, 4});
    list_digi_iter_swap(&first, &first);
    expect_list(&a, {1, 2, 3, 4});
    first = list_digi_begin(&a);
    last = list_digi_end(&a);
    list_digi_it_advance(&last, -1);
    list_digi_iter_swap(&first, &last); // head with tail
    expect_list(&a, {4, 2, 3, 1});
    assert(first.node == a.head);
    assert(*first.ref->value == 4);
    assert(last.node == a.tail);
    assert(*last.ref->value == 1);
    list_digi_iter_swap(&last, &first); // tail with head
    expect_list(&a, {1, 2, 3, 4});
    assert(first.node == a.head);
    assert(*first.ref->value == 1);
    assert(last.node == a.tail);
    assert(*last.ref->value == 4);
    b = list_of({5, 6});
    first = list_digi_begin(&a);
    last = list_digi_end(&b);
    list_digi_it_advance(&last, -1);
    list_digi_iter_swap(&first, &last);
    expect_list(&a, {6, 2, 3, 4});
    expect_list(&b, {5, 1});
    list_digi_free(&b);
    b = list_of({7});
    first = list_digi_end(&a);
    list_digi_it_advance(&first, -1);
    last = list_digi_begin(&b);
    list_digi_iter_swap(&first, &last);
    expect_list(&a, {6, 2, 3, 7});
    expect_list(&b, {4});
    list_digi_free(&b);

    // move_range to a filled and to an empty list
    b = list_of({9});
    first = list_digi_begin(&a);
    list_digi_it_advance(&first, 1);
    last = list_digi_begin(&a);
    list_digi_it_advance(&last, 3);
    list_digi_it_range(&first, &last);
    assert(list_digi_move_range(&first, &b) == &b);
    expect_list(&a, {6, 7});
    expect_list(&b, {9, 2, 3});
    // the range is left empty, at its end
    assert(first.node == last.node && first.ref == last.ref);
    assert(*first.ref->value == 7);
    assert(list_digi_move_range(&first, &b) == &b); // empty range
    expect_list(&a, {6, 7});
    expect_list(&b, {9, 2, 3});
    list_digi_free(&b);
    b = list_digi_init();
    first = list_digi_begin(&a);
    list_digi_move_range(&first, &b);
    expect_list(&a, {});
    expect_list(&b, {6, 7});
    first = list_digi_begin(&a);
    list_digi_move_range(&first, &b); // nothing to move
    expect_list(&b, {6, 7});
    list_digi_free(&a);
    list_digi_free(&b);

    // unique_range: empty range, and with runs
    a = list_of({1, 1, 2, 2, 2, 3, 3});
    first = list_digi_begin(&a);
    first.end = first.node;
    it = list_digi_unique_range(&first);
    assert(it.node == a.head);
    expect_list(&a, {1, 1, 2, 2, 2, 3, 3});
    first = list_digi_begin(&a);
    last = list_digi_end(&a);
    list_digi_it_advance(&last, -1);
    list_digi_it_range(&first, &last);
    it = list_digi_unique_range(&first);
    expect_list(&a, {1, 2, 3, 3});
    assert(it.node == a.tail);
    assert(list_digi_it_done(&first));

    // find: found and missing
    key = digi_init(2);
    it = list_digi_find(&a, key);
    assert(it.node == a.head->next);
    assert(*it.ref->value == 2);
    *key.value = 5;
    it = list_digi_find(&a, key);
    assert(it.node == NULL);
    assert(list_digi_it_done(&it));
    digi_free(&key);
    list_digi_free(&a);

    // a single element
    a = list_of({1});
    expect_list(&a, {1});
    list_digi_pop_back(&a);
    expect_list(&a, {});
    list_digi_free(&a);
}

int main(void)
{
    int fail = 0;
    INIT_SRAND;
    INIT_TEST_LOOPS(10,false);
    test_edge_cases();
    for (unsigned loop = 0; loop < loops; loop++)
    {
        list_digi a, aa, aaa;
        std::list<DIGI> b, bb, bbb;
        list_digi_it first_a1, first_a2, it;
        list_digi_it *pos;
        std::list<DIGI>::iterator first_b1, last_b1, first_b2, last_b2, iter;
        bool found_a, found_b;
        int value = TEST_RAND(TEST_MAX_VALUE);
        int max_value = 0;
        const size_t size = TEST_RAND(TEST_MAX_SIZE);
        setup_lists(&a, b, size, &max_value);
        size_t index = TEST_RAND(a.size);
#ifdef NEED_RANDOM_ENGINE
        std::default_random_engine rng {seed};
#endif

        int which;
        if (tests.size)
        {
            which = *queue_int_front(&tests);
            queue_int_pop(&tests);
        } else
            which = (test >= 0 ? test : TEST_RAND(TEST_TOTAL));
        LOG("TEST %s %d (size %zu)\n", test_names[which], which, a.size);
        RECORD_WHICH;
        switch (which)
        {
        case TEST_PUSH_FRONT: {
            list_digi_push_front(&a, digi_init(value));
            b.push_front(DIGI{value});
            CHECK(a, b);
            break;
        }
        case TEST_PUSH_BACK: {
            list_digi_push_back(&a, digi_init(value));
            b.push_back(DIGI{value});
            CHECK(a, b);
            break;
        }
        case TEST_POP_FRONT: {
            if (a.size > 0)
            {
                list_digi_pop_front(&a);
                b.pop_front();
            }
            CHECK(a, b);
            break;
        }
        case TEST_POP_BACK: {
            if (a.size > 0)
            {
                list_digi_pop_back(&a);
                b.pop_back();
            }
            CHECK(a, b);
            break;
        }
        case TEST_ERASE: {
            if (a.size > 0) // we survive, but STL segfaults
            {
                iter = b.begin();
                std::advance(iter, index);
                it = list_digi_begin(&a);
                list_digi_it_advance(&it, index);
                LOG("erase %zu\n", index);
                list_digi_erase(&it);
                b.erase(iter);
                CHECK(a, b);
            }
            break;
        }
        case TEST_INSERT: {
            iter = b.begin();
            std::advance(iter, index);
            it = list_digi_begin(&a);
            list_digi_it_advance(&it, index);
            pos = list_digi_insert(&it, digi_init(value));
            iter = b.insert(iter, DIGI{value});
            // insert libstc++ seems to violate the specs, as insert_count
            // LOG("inserted %d at %zu\n", value, index);
            // print_lst(&a);
            // print_list(b);
            CHECK_ITER(*pos, b, iter);
            CHECK(a, b);
            break;
        }
        case TEST_CLEAR: {
            list_digi_clear(&a);
            b.clear();
            CHECK(a, b);
            break;
        }
        case TEST_RESIZE: {
            size_t resize = 2 * TEST_RAND(TEST_MAX_SIZE);
            list_digi_resize(&a, resize, digi_init(0));
            b.resize(resize);
            print_lst(&a);
            print_list(b);
            CHECK(a, b);
            break;
        }
        case TEST_ASSIGN: {
            size_t width = TEST_RAND(a.size);
            if (width > 2)
            {
                list_digi_assign(&a, width, digi_init(value));
                b.assign(width, DIGI{value});
            }
            CHECK(a, b);
            break;
        }
        case TEST_ASSIGN_RANGE: {
            int vals[] = {value, value + 1, value + 2};
            digi da[3] = {digi_init(vals[0]), digi_init(vals[1]), digi_init(vals[2])};
            std::vector<DIGI> dv = {DIGI{vals[0]}, DIGI{vals[1]}, DIGI{vals[2]}};
            list_digi_assign_range(&a, &da[0], &da[3]);
            b.assign(dv.begin(), dv.end());
            for (int i = 0; i < 3; i++)
                digi_free(&da[i]);
            CHECK(a, b);
            break;
        }
        case TEST_SWAP: {
            aa = list_digi_copy(&a);
            aaa = list_digi_init();
            bb = b;
            list_digi_swap(&aaa, &aa);
            std::swap(bb, bbb);
            CHECK(aaa, bbb)
            list_digi_free(&aaa);
            CHECK(a, b);
            break;
        }
        case TEST_COPY: {
            aa = list_digi_copy(&a);
            bb = b;
            CHECK(aa, bb);
            list_digi_free(&aa);
            CHECK(a, b);
            break;
        }
        case TEST_REVERSE: {
            list_digi_reverse(&a);
            b.reverse();
            CHECK(a, b);
            break;
        }
        case TEST_REMOVE:
            if (a.size) // not empty
            {
                digi *v = list_digi_front(&a);
                int vb = *v->value;
                LOG("before remove %d\n", vb);
                print_lst(&a);
#if __cpp_lib_erase_if >= 202002L
                size_t erased_a = list_digi_remove(&a, digi_init(vb));
                LOG("removed %zu\n", erased_a);
#else
                list_digi_remove(&a, digi_init(vb));
#endif
                print_lst(&a);
#if __cpp_lib_erase_if >= 202002L
                size_t erased_b = b.remove(DIGI{vb});
                assert(erased_a == erased_b);
#else
                b.remove(DIGI{vb});
#endif
                LOG("removed STL\n");
                print_list(b);
                CHECK(a, b);
            }
            break;
        case TEST_EMPLACE: {
            digi key = digi_init(value);
            if (a.size < 2)
            {
                list_digi_resize(&a, 10, digi_init(0));
                b.resize(10);
            }
#ifdef DEBUG
            list_digi_resize(&a, 10, digi_init(0));
            b.resize(10);
            LOG("before emplace\n");
            print_lst(&a);
#endif
            it = list_digi_begin(&a);
            list_digi_it_advance(&it, 1);
            list_digi_emplace(&it, &key);
            LOG("CTL emplace head->next %d\n", *key.value);
            // print_lst(&a);
            iter = b.begin();
#if __cplusplus >= 201103L
            b.emplace(++iter, DIGI{value});
#else
            b.insert(++iter, DIGI{value});
#endif
            LOG("STL emplace begin++ %d\n", *DIGI{value});
            // print_list(b);
            CHECK(a, b);
            digi_free(&key);
            break;
        }
        case TEST_EMPLACE_FRONT: {
            digi key = digi_init(value);
            list_digi_emplace_front(&a, &key);
#if __cplusplus >= 201103L
            b.emplace_front(DIGI{value});
#else
            b.push_front(DIGI{value});
#endif
            CHECK(a, b);
            digi_free(&key);
            break;
        }
        case TEST_EMPLACE_BACK: {
            digi key = digi_init(value);
            list_digi_emplace_back(&a, &key);
#if __cplusplus >= 201103L
            b.emplace_back(DIGI{value});
#else
            b.push_back(DIGI{value});
#endif
            CHECK(a, b);
            digi_free(&key);
            break;
        }
        case TEST_REMOVE_IF: {
            print_lst(&a);
            list_digi_remove_if(&a, digi_is_odd);
            b.remove_if(DIGI_is_odd);
            CHECK(a, b);
            break;
        }
        case TEST_ERASE_IF: {
            print_lst(&a);
#if __cpp_lib_erase_if >= 202002L
            size_t num_a = list_digi_erase_if(&a, digi_is_odd);
            size_t num_b = std::erase_if(b, DIGI_is_odd);
            assert(num_a == num_b);
#else
            list_digi_erase_if(&a, digi_is_odd);
            b.remove_if(DIGI_is_odd);
#endif
            CHECK(a, b);
            break;
        }
        case TEST_SPLICE: {
            iter = b.begin();
            it = list_digi_begin(&a);
            list_digi_it_advance(&it, index);
            std::advance(iter, index);
            LOG("splice at b[%zu]: bb => result, a\n", index);
            print_list(b);
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            print_list(bb);
            b.splice(iter, bb);
            print_list(b);
            list_digi_splice(&it, &aa);
            print_lst(&a);
            CHECK(a, b);
            break;
        }
        case TEST_MERGE: {
            aa = list_digi_init_from(&a);
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            list_digi_merge(&a, &aa);
            b.merge(bb);
            CHECK(a, b);
            list_digi_free(&aa);
            break;
        }
        case TEST_MERGE_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);

            aaa = list_digi_merge_range(&first_a1, &first_a2);
#if !defined(_MSC_VER)
            merge(first_b1, last_b1, first_b2, last_b2, std::back_inserter(bbb));
            CHECK(aaa, bbb);
#endif
            list_digi_free(&aa);
            list_digi_free(&aaa);
            break;
        }
        case TEST_EQUAL: {
            aa = list_digi_copy(&a);
            bb = b;
            assert(list_digi_equal(&a, &aa));
            assert(b == bb);
            list_digi_free(&aa);
            CHECK(a, b);
            break;
        }
        case TEST_SORT: {
            list_digi_sort(&a);
            b.sort();
            CHECK(a, b);
            break;
        }
        case TEST_UNIQUE: {
            list_digi_unique(&a);
            b.unique();
            CHECK(a, b);
            break;
        }
        case TEST_FIND: {
            value = pick_random(&a);
            digi key = digi_init(value);
            it = list_digi_find(&a, key);
            iter = find(b.begin(), b.end(), DIGI{value});
            CHECK_ITER(it, b, iter);
            digi_free(&key); // special
            CHECK(a, b);
            break;
        }
        case TEST_ALL_OF: {
            found_a = list_digi_all_of(&a, digi_is_odd);
            found_b = all_of(b.begin(), b.end(), DIGI_is_odd);
            if (found_a != found_b)
            {
                print_lst(&a);
                print_list(b);
                printf("%d != %d is_odd\n", (int)found_a, (int)found_b);
            }
            assert(found_a == found_b);
            break;
        }
        case TEST_ANY_OF: {
            found_a = list_digi_any_of(&a, digi_is_odd);
            found_b = any_of(b.begin(), b.end(), DIGI_is_odd);
            if (found_a != found_b)
            {
                print_lst(&a);
                print_list(b);
                printf("%d != %d is_odd FAIL\n", (int)found_a, (int)found_b);
                fail++;
            }
            assert(found_a == found_b);
            break;
        }
        case TEST_NONE_OF: {
            found_a = list_digi_none_of(&a, digi_is_odd);
            found_b = std::none_of(b.begin(), b.end(), DIGI_is_odd);
            assert(found_a == found_b);
            break;
        }
        case TEST_FIND_RANGE: {
            value = pick_random(&a);
            digi key = digi_init(value);
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            found_a = list_digi_find_range(&first_a1, key);
            iter = find(first_b1, last_b1, DIGI{value});
            if (found_a)
                assert(iter != last_b1);
            else
                assert(iter == last_b1);
            CHECK_RANGE(first_a1, iter, last_b1);
            digi_free(&key); // special
            CHECK(a, b);
            break;
        }
        case TEST_ALL_OF_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            found_a = list_digi_all_of_range(&first_a1, digi_is_odd);
            found_b = all_of(first_b1, last_b1, DIGI_is_odd);
            if (found_a != found_b)
            {
                print_lst(&a);
                print_list(b);
                printf("%d != %d is_odd\n", (int)found_a, (int)found_b);
            }
            assert(found_a == found_b);
            break;
        }
        case TEST_ANY_OF_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            found_a = list_digi_any_of_range(&first_a1, digi_is_odd);
            found_b = any_of(first_b1, last_b1, DIGI_is_odd);
            if (found_a != found_b)
            {
                print_lst(&a);
                print_list(b);
                printf("%d != %d is_odd\n", (int)found_a, (int)found_b);
            }
            assert(found_a == found_b);
            break;
        }
        case TEST_NONE_OF_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            found_a = list_digi_none_of_range(&first_a1, digi_is_odd);
            found_b = none_of(first_b1, last_b1, DIGI_is_odd);
            if (found_a != found_b)
            {
                print_lst(&a);
                print_list(b);
                printf("%d != %d is_odd\n", (int)found_a, (int)found_b);
            }
            assert(found_a == found_b);
            break;
        }
        case TEST_FIND_IF: {
            it = list_digi_find_if(&a, digi_is_odd);
            iter = find_if(b.begin(), b.end(), DIGI_is_odd);
            CHECK_ITER(it, b, iter);
            break;
        }
        case TEST_FIND_IF_NOT: {
            it = list_digi_find_if_not(&a, digi_is_odd);
            iter = find_if_not(b.begin(), b.end(), DIGI_is_odd);
            CHECK_ITER(it, b, iter);
            break;
        }
        case TEST_FIND_IF_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            it = list_digi_find_if_range(&first_a1, digi_is_odd);
            iter = find_if(first_b1, last_b1, DIGI_is_odd);
            print_lst(&a);
            print_list(b);
            CHECK_RANGE(it, iter, last_b1);
            break;
        }
        case TEST_FIND_IF_NOT_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            it = list_digi_find_if_not_range(&first_a1, digi_is_odd);
            iter = find_if_not(first_b1, last_b1, DIGI_is_odd);
            CHECK_RANGE(it, iter, last_b1);
            break;
        }
        case TEST_INSERT_COUNT: {
            size_t count = TEST_RAND(10);
            iter = b.begin();
            std::advance(iter, index);
            it = list_digi_begin(&a);
            list_digi_it_advance(&it, index);
            LOG("insert %d (%zux) at %zu\n", value, count, index);
            pos = list_digi_insert_count(&it, count, digi_init(value));
            // does libstc++ violate its docs?
            std::list<DIGI>::iterator iter2 = b.insert(iter, count, DIGI{value});
            // print_lst(&a);
            // print_list(b);
            CHECK_ITER(*pos, b, iter2);
            CHECK(a, b);
            break;
        }
        case TEST_COUNT: {
            int a_count = list_digi_count(&a, digi_init(value));
            int b_count = count(b.begin(), b.end(), DIGI{value});
            assert(a_count == b_count);
            break;
        }
        case TEST_COUNT_IF: {
            size_t a_count = list_digi_count_if(&a, digi_is_odd);
            size_t b_count = count_if(b.begin(), b.end(), DIGI_is_odd);
            assert(a_count == b_count);
            break;
        }
        case TEST_COUNT_RANGE: {
            int v = TEST_RAND(2) ? value : 0;
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            // used to fail with 0,0 of 0
            size_t numa = list_digi_count_range(&first_a1, digi_init(v));
            size_t numb = count(first_b1, last_b1, DIGI{v});
            assert(numa == numb);
            break;
        }
        case TEST_COUNT_IF_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            size_t numa = list_digi_count_if_range(&first_a1, digi_is_odd);
            size_t numb = count_if(first_b1, last_b1, DIGI_is_odd);
            if (numa != numb)
            {
                print_lst(&a);
                print_list(b);
                printf("%d != %d FAIL\n", (int)numa, (int)numb);
                fail++;
            }
            assert(numa == numb); // fails. off by one, counts one too much
            break;
        }
        case TEST_SPLICE_IT: {
            iter = b.begin();
            std::advance(iter, index);
            it = list_digi_begin(&a);
            list_digi_it_advance(&it, index);
            size_t bsize = TEST_RAND(TEST_MAX_SIZE);
            setup_lists(&aa, bb, bsize, NULL);
            // STL crashes with empty lists, CTL not
            if (b.size() && bb.size())
            {
                std::list<DIGI>::iterator bbpos = bb.begin();
                std::advance(bbpos, bsize / 2);
                list_digi_it aapos = list_digi_begin(&aa);
                list_digi_it_advance(&aapos, bsize / 2);
                LOG("splice at b[%zu]: bb[%zu] => result, a\n", index, bsize / 2);
                print_list(b);
                print_list(bb);
                b.splice(iter, bb, bbpos);
                print_list(b);
                list_digi_splice_it(&it, &aapos);
                print_lst(&a);
                CHECK(a, b);
            }
            list_digi_free(&aa);
            break;
        }
        case TEST_SPLICE_RANGE: {
            iter = b.begin();
            std::advance(iter, index);
            it = list_digi_begin(&a);
            list_digi_it_advance(&it, index);
            aa = list_digi_init_from(&a);
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);

            if (b.size() && bb.size())
            {
                b.splice(iter, bb, first_b2, last_b2);
                list_digi_splice_range(&it, &first_a2);
                CHECK(a, b);
            }
            list_digi_free(&aa);
            break;
        }
        // algorithms + ranges
        case TEST_INSERT_RANGE: {
            print_lst(&a);
            size_t size2 = TEST_RAND(TEST_MAX_SIZE);
            aa = list_digi_init_from(&a);
            for (size_t pushes = 0; pushes < size2; pushes++)
            {
                const int v = TEST_RAND(TEST_MAX_VALUE);
                list_digi_push_back(&aa, digi_init(v));
                bb.push_back(DIGI{v});
            }
            print_lst(&aa);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);
            it = list_digi_begin(&a);
            list_digi_it_advance(&it, index);
            iter = b.begin();
            advance(iter, index);
            b.insert(iter, first_b2, last_b2);
            list_digi_insert_range(&it, &first_a2);
            print_lst(&a);
            print_list(b);
            CHECK(a, b);
            list_digi_free(&aa);
            break;
        }
        case TEST_ERASE_RANGE:
            if (a.size)
            {
                print_lst(&a);
                get_random_iters(&a, &first_a1, b, first_b1, last_b1);
                /*auto it = */
                b.erase(first_b1, last_b1);
                list_digi_erase_range(&first_a1);
                print_lst(&a);
                print_list(b);
                // CHECK_RANGE(first_a1, it, last_b1);
                CHECK(a, b);
            }
            break;
        case TEST_INSERT_GENERIC: {
            print_lst(&a);
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            first_a1 = list_digi_begin(&a);
            first_a2 = list_digi_begin(&aa);
            print_lst(&aa);
            b.insert(b.begin(), bb.begin(), bb.end());
            list_digi_insert_generic(&first_a1, &first_a2);
            print_lst(&a);
            print_list(b);
            CHECK(a, b);
            list_digi_free(&aa);
            break;
        }
        case TEST_ASSIGN_GENERIC: {
            print_lst(&a);
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            first_a2 = list_digi_begin(&aa);
            print_lst(&aa);
            b.assign(bb.begin(), bb.end());
            list_digi_assign_generic(&a, &first_a2);
            print_lst(&a);
            print_list(b);
            CHECK(a, b);
            list_digi_free(&aa);
            break;
        }
        case TEST_ERASE_GENERIC: {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            first_a2 = list_digi_begin(&aa);
            list_digi_erase_generic(&a, &first_a2);
            for (auto &d : bb)
                b.remove(d);
            CHECK(a, b);
            CHECK(aa, bb);
            list_digi_free(&aa);
            break;
        }
        case TEST_ADVANCE_END: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            long dist = (long)std::distance(first_b1, last_b1);
            long rest = (long)std::distance(last_b1, b.end());
            // also out of range by one on both sides: end stays unchanged
            long n = (long)TEST_RAND(dist + rest + 3) - dist - 1;
            list_digi_it_advance_end(&first_a1, n);
            if (n >= -dist && n <= rest)
                std::advance(last_b1, n);
            assert((long)list_digi_it_distance_range(&first_a1) == std::distance(first_b1, last_b1));
            for (list_digi_it i = first_a1; !list_digi_it_done(&i); list_digi_it_next(&i))
            {
                assert(*i.ref->value == *first_b1->value);
                first_b1++;
            }
            assert(first_b1 == last_b1);
            break;
        }
        case TEST_GENERATE: {
            digi_generate_reset();
            list_digi_generate(&a, digi_generate);
            digi_generate_reset();
            std::generate(b.begin(), b.end(), DIGI_generate);
            CHECK(a, b);
            break;
        }
        case TEST_GENERATE_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            digi_generate_reset();
            list_digi_generate_range(&first_a1, digi_generate);
            digi_generate_reset();
            std::generate(first_b1, last_b1, DIGI_generate);
            CHECK(a, b);
            break;
        }
        case TEST_TRANSFORM: {
            aa = list_digi_transform(&a, digi_untrans);
            bb.resize(b.size());
            std::transform(b.begin(), b.end(), bb.begin(), DIGI_untrans);
            CHECK(aa, bb);
            CHECK(a, b);
            list_digi_free(&aa);
            break;
        }
        case TEST_IOTA: {
            digi key = digi_init(0);
            list_digi_iota(&a, key);
            print_lst(&a);
            std::iota(b.begin(), b.end(), DIGI{0});
            print_list(b);
            CHECK(a, b);
            digi_free(&key);
            break;
        }
        case TEST_IOTA_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            digi key = digi_init(0);
            list_digi_iota_range(&first_a1, key);
            print_lst_range(first_a1);
            std::iota(first_b1, last_b1, DIGI{0});
            print_list(b);
            CHECK(a, b);
            digi_free(&key);
            break;
        }
        case TEST_ACCUMULATE: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            digi key = digi_init(v);
            digi r = list_digi_accumulate(&a, key, digi_minus);
            DIGI s = std::accumulate(b.begin(), b.end(), DIGI{v}, DIGI_minus);
            assert(*r.value == *s.value);
            digi_free(&r);
            digi_free(&key);
            break;
        }
        case TEST_ACCUMULATE_RANGE: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            digi key = digi_init(v);
            digi r = list_digi_accumulate_range(&first_a1, key, digi_minus);
            DIGI s = std::accumulate(first_b1, last_b1, DIGI{v}, DIGI_minus);
            assert(*r.value == *s.value);
            digi_free(&r);
            digi_free(&key);
            break;
        }
        case TEST_REDUCE: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            digi key = digi_init(v);
            digi r = list_digi_reduce(&a, key, digi_bintrans);
            DIGI s = std::accumulate(b.begin(), b.end(), DIGI{v}, DIGI_bintrans);
            assert(*r.value == *s.value);
            digi_free(&r);
            digi_free(&key);
            break;
        }
        case TEST_REDUCE_RANGE: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            digi key = digi_init(v);
            digi r = list_digi_reduce_range(&first_a1, key, digi_bintrans);
            DIGI s = std::accumulate(first_b1, last_b1, DIGI{v}, DIGI_bintrans);
            assert(*r.value == *s.value);
            digi_free(&r);
            digi_free(&key);
            break;
        }
        case TEST_TRANSFORM_REDUCE: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            digi key = digi_init(v);
            digi r = list_digi_transform_reduce(&a, key, digi_bintrans, digi_untrans);
            DIGI s = std::accumulate(b.begin(), b.end(), DIGI{v}, [](const DIGI &acc, const DIGI &x) { return DIGI_bintrans(acc, DIGI_untrans(x)); });
            assert(*r.value == *s.value);
            digi_free(&r);
            digi_free(&key);
            break;
        }
        case TEST_TRANSFORM_REDUCE_RANGE: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            digi key = digi_init(v);
            digi r = list_digi_transform_reduce_range(&first_a1, key, digi_bintrans, digi_untrans);
            DIGI s = std::accumulate(first_b1, last_b1, DIGI{v}, [](const DIGI &acc, const DIGI &x) { return DIGI_bintrans(acc, DIGI_untrans(x)); });
            assert(*r.value == *s.value);
            digi_free(&r);
            digi_free(&key);
            break;
        }
        case TEST_INNER_PRODUCT: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            digi key = digi_init(v);
            digi r = list_digi_inner_product(&a, &aa, key, digi_minus, digi_bintrans);
            size_t n = MIN(b.size(), bb.size());
            DIGI s = std::inner_product(b.begin(), std::next(b.begin(), n), bb.begin(), DIGI{v}, DIGI_minus, DIGI_bintrans);
            assert(*r.value == *s.value);
            digi_free(&r);
            digi_free(&key);
            list_digi_free(&aa);
            break;
        }
        case TEST_INNER_PRODUCT_RANGE: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            setup_lists(&aa, bb, a.size, NULL);
            first_a2 = list_digi_begin(&aa);
            digi key = digi_init(v);
            digi r = list_digi_inner_product_range(&first_a1, &first_a2, key, digi_minus, digi_bintrans);
            DIGI s = std::inner_product(first_b1, last_b1, bb.begin(), DIGI{v}, DIGI_minus, DIGI_bintrans);
            assert(*r.value == *s.value);
            digi_free(&r);
            digi_free(&key);
            list_digi_free(&aa);
            break;
        }
        case TEST_ADJACENT_DIFFERENCE: {
            list_digi_adjacent_difference(&a, digi_minus);
            std::adjacent_difference(b.begin(), b.end(), b.begin(), DIGI_minus);
            CHECK(a, b);
            break;
        }
        case TEST_ADJACENT_DIFFERENCE_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            list_digi_adjacent_difference_range(&first_a1, digi_minus);
            std::adjacent_difference(first_b1, last_b1, first_b1, DIGI_minus);
            CHECK(a, b);
            break;
        }
        case TEST_PARTIAL_SUM: {
            list_digi_partial_sum(&a, digi_minus);
            std::partial_sum(b.begin(), b.end(), b.begin(), DIGI_minus);
            CHECK(a, b);
            break;
        }
        case TEST_PARTIAL_SUM_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            list_digi_partial_sum_range(&first_a1, digi_minus);
            std::partial_sum(first_b1, last_b1, first_b1, DIGI_minus);
            CHECK(a, b);
            break;
        }
        case TEST_INCLUSIVE_SCAN: {
            list_digi_inclusive_scan(&a, digi_minus);
#if __cplusplus >= 201703L
            std::inclusive_scan(b.begin(), b.end(), b.begin(), DIGI_minus);
#else
            std::partial_sum(b.begin(), b.end(), b.begin(), DIGI_minus);
#endif
            CHECK(a, b);
            break;
        }
        case TEST_INCLUSIVE_SCAN_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            list_digi_inclusive_scan_range(&first_a1, digi_minus);
#if __cplusplus >= 201703L
            std::inclusive_scan(first_b1, last_b1, first_b1, DIGI_minus);
#else
            std::partial_sum(first_b1, last_b1, first_b1, DIGI_minus);
#endif
            CHECK(a, b);
            break;
        }
        case TEST_EXCLUSIVE_SCAN: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            digi key = digi_init(v);
            list_digi_exclusive_scan(&a, key, digi_minus);
#if __cplusplus >= 201703L
            std::exclusive_scan(b.begin(), b.end(), b.begin(), DIGI{v}, DIGI_minus);
#else
            ex_scan(b.begin(), b.end(), DIGI{v}, DIGI_minus, DIGI_id);
#endif
            CHECK(a, b);
            digi_free(&key);
            break;
        }
        case TEST_EXCLUSIVE_SCAN_RANGE: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            digi key = digi_init(v);
            list_digi_exclusive_scan_range(&first_a1, key, digi_minus);
#if __cplusplus >= 201703L
            std::exclusive_scan(first_b1, last_b1, first_b1, DIGI{v}, DIGI_minus);
#else
            ex_scan(first_b1, last_b1, DIGI{v}, DIGI_minus, DIGI_id);
#endif
            CHECK(a, b);
            digi_free(&key);
            break;
        }
        case TEST_TRANSFORM_INCLUSIVE_SCAN: {
            list_digi_transform_inclusive_scan(&a, digi_minus, digi_untrans);
#if __cplusplus >= 201703L
            std::transform_inclusive_scan(b.begin(), b.end(), b.begin(), DIGI_minus, DIGI_untrans);
#else
            std::transform(b.begin(), b.end(), b.begin(), DIGI_untrans);
            std::partial_sum(b.begin(), b.end(), b.begin(), DIGI_minus);
#endif
            CHECK(a, b);
            break;
        }
        case TEST_TRANSFORM_INCLUSIVE_SCAN_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            list_digi_transform_inclusive_scan_range(&first_a1, digi_minus, digi_untrans);
#if __cplusplus >= 201703L
            std::transform_inclusive_scan(first_b1, last_b1, first_b1, DIGI_minus, DIGI_untrans);
#else
            std::transform(first_b1, last_b1, first_b1, DIGI_untrans);
            std::partial_sum(first_b1, last_b1, first_b1, DIGI_minus);
#endif
            CHECK(a, b);
            break;
        }
        case TEST_TRANSFORM_EXCLUSIVE_SCAN: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            digi key = digi_init(v);
            list_digi_transform_exclusive_scan(&a, key, digi_minus, digi_untrans);
#if __cplusplus >= 201703L
            std::transform_exclusive_scan(b.begin(), b.end(), b.begin(), DIGI{v}, DIGI_minus, DIGI_untrans);
#else
            ex_scan(b.begin(), b.end(), DIGI{v}, DIGI_minus, DIGI_untrans);
#endif
            CHECK(a, b);
            digi_free(&key);
            break;
        }
        case TEST_TRANSFORM_EXCLUSIVE_SCAN_RANGE: {
            int v = TEST_RAND(TEST_MAX_VALUE);
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            digi key = digi_init(v);
            list_digi_transform_exclusive_scan_range(&first_a1, key, digi_minus, digi_untrans);
#if __cplusplus >= 201703L
            std::transform_exclusive_scan(first_b1, last_b1, first_b1, DIGI{v}, DIGI_minus, DIGI_untrans);
#else
            ex_scan(first_b1, last_b1, DIGI{v}, DIGI_minus, DIGI_untrans);
#endif
            CHECK(a, b);
            digi_free(&key);
            break;
        }
        case TEST_SHUFFLE: {
            print_lst(&a);
            list_digi_shuffle(&a);
            print_lst(&a);
            std::vector<DIGI> bv;
            bv.assign(b.begin(), b.end());
#ifndef NEED_RANDOM_ENGINE
            // invalid for list
            //std::random_shuffle(b.begin(), b.end());
            std::random_shuffle(bv.begin(), bv.end());
#else
            // invalid until C++20 at least. maybe Boost?
            //std::shuffle(b.begin(), b.end(), rng);
            std::shuffle(bv.begin(), bv.end(), rng);
#endif
            b.assign(bv.begin(), bv.end());
            LOG("shuffle => ");
            print_list(b);
            list_digi_sort(&a);
            b.sort();
            CHECK(a, b);
            break;
        }
        case TEST_COPY_IF: {
            aa = list_digi_copy_if(&a, digi_is_odd);
#if __cplusplus >= 201103L && !defined(_MSC_VER)
            std::copy_if(b.begin(), b.end(), std::back_inserter(bb), DIGI_is_odd);
#else
            for (auto &d : b)
            {
                if (DIGI_is_odd(d))
                    bb.push_back(d);
            }
#endif
            CHECK(aa, bb);
            list_digi_free(&aa);
            CHECK(a, b);
            break;
        }
        case TEST_COPY_IF_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            aa = list_digi_copy_if_range(&first_a1, digi_is_odd);
#if __cplusplus >= 201103L && !defined(_MSC_VER)
            std::copy_if(first_b1, last_b1, std::back_inserter(bb), DIGI_is_odd);
#else
            for (auto d = first_b1; d != last_b1; d++) {
                if (DIGI_is_odd(*d))
                    bb.push_back(*d);
            }
#endif
            CHECK(aa, bb);
            list_digi_free(&aa);
            CHECK(a, b);
            break;
        }
        case TEST_INCLUDES: {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            found_a = list_digi_includes(&a, &aa);
            found_b = std::includes(b.begin(), b.end(), bb.begin(), bb.end());
            assert(found_a == found_b);
            print_list(b);
            print_list(bb);
            CHECK(aa, bb);
            list_digi_free(&aa);
            break;
        }
        case TEST_INCLUDES_RANGE: {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);

            LOG("CTL a includes aa\n");
            print_lst_range(first_a1);
            print_lst_range(first_a2);
            found_a = list_digi_includes_range(&first_a1, &first_a2);
            LOG("STL b - bb\n");
            print_list(b);
            print_list(bb);
            found_b = std::includes(first_b1, last_b1, first_b2, last_b2);
            assert(found_a == found_b);
            CHECK(aa, bb);
            list_digi_free(&aa);
            break;
        }
        case TEST_UNION: // 48
        {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            aaa = list_digi_union(&a, &aa);
#ifndef _MSC_VER
            std::set_union(b.begin(), b.end(), bb.begin(), bb.end(), std::back_inserter(bbb));
            print_list(b);
            print_list(bb);
            print_list(bbb);
            CHECK(aa, bb);
            CHECK(aaa, bbb);
#endif
            list_digi_free(&aaa);
            list_digi_free(&aa);
            break;
        }
        case TEST_INTERSECTION: {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            aaa = list_digi_intersection(&a, &aa);
#ifndef _MSC_VER
            std::set_intersection(b.begin(), b.end(), bb.begin(), bb.end(), std::back_inserter(bbb));
            CHECK(aa, bb);
            CHECK(aaa, bbb);
#endif
            list_digi_free(&aaa);
            list_digi_free(&aa);
            break;
        }
        case TEST_SYMMETRIC_DIFFERENCE: {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            aaa = list_digi_symmetric_difference(&a, &aa);
#ifndef _MSC_VER
            std::set_symmetric_difference(b.begin(), b.end(), bb.begin(), bb.end(), std::back_inserter(bbb));
            CHECK(aa, bb);
            CHECK(aaa, bbb);
#endif
            list_digi_free(&aaa);
            list_digi_free(&aa);
            break;
        }
        case TEST_DIFFERENCE: {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            print_lst(&a);
            aaa = list_digi_difference(&a, &aa);
#ifndef _MSC_VER
            std::set_difference(b.begin(), b.end(), bb.begin(), bb.end(), std::back_inserter(bbb));
            CHECK(aaa, bbb);
#endif
            CHECK(aa, bb);
            list_digi_free(&aaa);
            list_digi_free(&aa);
            break;
        }
        case TEST_UNION_RANGE: {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);

            LOG("CTL a + aa\n");
            print_lst_range(first_a1);
            print_lst_range(first_a2);
            aaa = list_digi_union_range(&first_a1, &first_a2);
            LOG("CTL => aaa\n");
            print_lst(&aaa);

            LOG("STL b + bb\n");
            print_list(b);
            print_list(bb);
#ifndef _MSC_VER
            std::set_union(first_b1, last_b1, first_b2, last_b2, std::back_inserter(bbb));
            LOG("STL => bbb\n");
            print_list(bbb);
            CHECK(aa, bb);
            CHECK(aaa, bbb);
#endif
            list_digi_free(&aaa);
            list_digi_free(&aa);
            break;
        }
        case TEST_INTERSECTION_RANGE: {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);

            LOG("CTL a + aa\n");
            print_lst_range(first_a1);
            print_lst_range(first_a2);
            aaa = list_digi_intersection_range(&first_a1, &first_a2);
            LOG("CTL => aaa\n");
            print_lst(&aaa);

            LOG("STL b + bb\n");
            print_list(b);
            print_list(bb);
#ifndef _MSC_VER
            std::set_intersection(first_b1, last_b1, first_b2, last_b2, std::back_inserter(bbb));
            LOG("STL => bbb\n");
            print_list(bbb);
            CHECK(aa, bb);
            CHECK(aaa, bbb);
#endif
            list_digi_free(&aaa);
            list_digi_free(&aa);
            break;
        }
        case TEST_DIFFERENCE_RANGE: {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);

            LOG("CTL a + aa\n");
            print_lst_range(first_a1);
            print_lst_range(first_a2);
            aaa = list_digi_difference_range(&first_a1, &first_a2);
            LOG("CTL => aaa\n");
            print_lst(&aaa);
            LOG("STL b + bb\n");
            print_list(b);
            print_list(bb);
#ifndef _MSC_VER
            std::set_difference(first_b1, last_b1, first_b2, last_b2, std::back_inserter(bbb));
            LOG("STL => bbb\n");
            print_list(bbb);
            CHECK(aa, bb);
            CHECK(aaa, bbb);
#endif
            list_digi_free(&aaa);
            list_digi_free(&aa);
            break;
        }
        case TEST_SYMMETRIC_DIFFERENCE_RANGE: {
            setup_lists(&aa, bb, TEST_RAND(TEST_MAX_SIZE), NULL);
            list_digi_sort(&a);
            list_digi_sort(&aa);
            b.sort();
            bb.sort();
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);

            LOG("CTL a + aa\n");
            print_lst_range(first_a1);
            print_lst_range(first_a2);
            aaa = list_digi_symmetric_difference_range(&first_a1, &first_a2);
            LOG("CTL => aaa\n");
            print_lst(&aaa);
            LOG("STL b + bb\n");
            print_list(b);
            print_list(bb);
#ifndef _MSC_VER
            std::set_symmetric_difference(first_b1, last_b1, first_b2, last_b2, std::back_inserter(bbb));
            LOG("STL => bbb\n");
            print_list(bbb);
            CHECK(aa, bb);
            CHECK(aaa, bbb);
#endif
            list_digi_free(&aaa);
            list_digi_free(&aa);
            break;
        }
        case TEST_EQUAL_VALUE: {
            size_t size1 = MIN(TEST_RAND(a.size), 5);
            list_digi_resize(&a, size1, digi_init(0));
            b.resize(size1);
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            value = a.size ? *a.head->value.value : 0;
            LOG("equal_value %d\n", value);
            print_lst(&a);
            bool same_a = list_digi_equal_value(&first_a1, digi_init(value));
            bool same_b = first_b1 != last_b1;
            for (; first_b1 != last_b1; first_b1++)
            {
                if (value != *(*first_b1).value)
                {
                    same_b = false;
                    break;
                }
            }
            LOG("same_a: %d same_b: %d\n", (int)same_a, (int)same_b);
            assert(same_a == same_b);
            break;
        }
        case TEST_EQUAL_RANGE: {
            aa = list_digi_copy(&a);
            bb = b;
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);
            bool same_a = list_digi_equal_range(&first_a1, &first_a2);
#if __cpp_lib_robust_nonmodifying_seq_ops >= 201304L
            bool same_b = std::equal(first_b1, last_b1, first_b2, last_b2);
            LOG("same_a: %d same_b %d\n", (int)same_a, (int)same_b);
            assert(same_a == same_b);
#else
            bool same_b = std::equal(first_b1, last_b1, first_b2);
            LOG("same_a: %d same_b %d\n", (int)same_a, (int)same_b);
            if (same_a != same_b)
                printf("std::equal requires C++14 with robust_nonmodifying_seq_ops\n");
#endif
            list_digi_free(&aa);
            break;
        }
        case TEST_GENERATE_N: // TEST=63
        {
            size_t count = TEST_RAND(20);
#ifndef _MSC_VER
            digi_generate_reset();
            list_digi_generate_n(&a, count, digi_generate);
            digi_generate_reset();
            /*
            std::generate_n(b.begin(), count, DIGI_generate);
            */
            // FIXME The STL is arguably broken here. Or we should use a
            // different generate_n.
            int n = MIN(count, b.size());
            auto end = b.begin();
            std::advance(end, n);
            b.erase(b.begin(), end);
            std::generate_n(std::inserter(b, b.begin()), n, DIGI_generate);
            print_list(b);
            CHECK(a, b);
#endif
            break;
        }
        case TEST_GENERATE_N_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            // generate_n writes count elements from first, which must stay inside the container
            size_t count = TEST_RAND(std::distance(first_b1, b.end()) + 1);
            digi_generate_reset();
            list_digi_generate_n_range(&first_a1, count, digi_generate);
            digi_generate_reset();
            std::generate_n(first_b1, count, DIGI_generate);
            CHECK(a, b);
            break;
        }
        case TEST_TRANSFORM_IT: {
            it = list_digi_begin(&a);
            list_digi_it_advance(&it, 1);
            aa = list_digi_transform_it(&a, &it, digi_bintrans);
            if (b.size() > 1)
            {
                std::transform(++b.begin(), b.end(), b.begin(), std::back_inserter(bb),
                               [](const DIGI &x, const DIGI &y) { return DIGI_bintrans(y, x); });
            }
            CHECK(aa, bb);
            CHECK(a, b);
            list_digi_free(&aa);
            break;
        }
        case TEST_TRANSFORM_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            size_t dist = std::distance(first_b1, last_b1);
            size_t dsize = TEST_RAND(dist + 2);
            aa = list_digi_init();
            list_digi_resize(&aa, dsize, digi_init(0));
            bb.resize(dsize, DIGI{0});
            list_digi_it dest = list_digi_begin(&aa);
            it = list_digi_transform_range(&first_a1, dest, digi_untrans);
            size_t n = MIN(dist, dsize);
            last_b1 = first_b1;
            std::advance(last_b1, n);
            iter = std::transform(first_b1, last_b1, bb.begin(), DIGI_untrans);
            CHECK_RANGE(it, iter, bb.end());
            CHECK(aa, bb);
            CHECK(a, b);
            list_digi_free(&aa);
            break;
        }
        case TEST_MISMATCH: {
            if (a.size < 2)
                break;
            setup_lists(&aa, bb, TEST_RAND(a.size), NULL);
            list_digi_it b1, b2;
            b1 = list_digi_begin(&a);
            b2 = list_digi_begin(&aa);
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);
            /*found_a = */ list_digi_mismatch(&first_a1, &first_a2);
#if __cpp_lib_robust_nonmodifying_seq_ops >= 201304L
            auto pair = std::mismatch(first_b1, last_b1, first_b2, last_b2);
#else
            if (!bb.size() || !distance(first_b2, last_b2))
            {
                printf("skip std::mismatch with empty 2nd range. use C++14\n");
                list_digi_free(&aa);
                break;
            }
            auto pair = std::mismatch(first_b1, last_b1, first_b2);
#endif
            int d1a = list_digi_it_distance(&b1, &first_a1);
            int d2a = list_digi_it_distance(&b2, &first_a2);
            LOG("iter1 %d, iter2 %d\n", d1a, d2a);
            // TODO check found_a against iter results
            assert(d1a == distance(b.begin(), pair.first));
            assert(d2a == distance(bb.begin(), pair.second));
            list_digi_free(&aa);
            break;
        }
        case TEST_SEARCH: // 57
        {
            print_lst(&a);
            aa = list_digi_copy(&a);
            bb = b;
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);
            if (aa.size && TEST_RAND(2))
            { // 50% unsuccessful
                if (first_a2.node)
                {
                    digi_free(first_a2.ref);
                    first_a2.node->value = digi_init(0);
                }
                *first_b2 = DIGI{0};
            }
            // print_lst_range(first_a);
            it = list_digi_search(&a, &first_a2);
            iter = search(b.begin(), b.end(), first_b2, last_b2);
            LOG("found a: %s\n", list_digi_it_done(&it) ? "no" : "yes");
            LOG("found b: %s\n", iter == b.end() ? "no" : "yes");
            CHECK_RANGE(it, iter, b.end());
            list_digi_free(&aa);
            break;
        }
        case TEST_SEARCH_RANGE: {
            aa = list_digi_copy(&a);
            bb = b;
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);
            if (aa.size && TEST_RAND(2))
            { // 50% unsuccessful
                if (first_a2.node)
                {
                    digi_free(first_a2.ref);
                    first_a2.node->value = digi_init(0);
                }
                *first_b2 = DIGI{0};
            }
            // print_list_range(needle);
            first_a1 = list_digi_begin(&a);
            found_a = list_digi_search_range(&first_a1, &first_a2);
            iter = search(b.begin(), b.end(), first_b2, last_b2);
            LOG("found a: %s\n", found_a ? "yes" : "no");
            LOG("found b: %s\n", iter == b.end() ? "no" : "yes");
            assert(found_a == !list_digi_it_done(&first_a1));
            CHECK_RANGE(first_a1, iter, b.end());
            list_digi_free(&aa);
            break;
        }
        case TEST_SEARCH_N: {
            print_lst(&a);
            size_t count = TEST_RAND(4);
            value = pick_random(&a);
            LOG("search_n %zu %d\n", count, value);
            it = list_digi_search_n(&a, count, digi_init(value));
            iter = search_n(b.begin(), b.end(), count, DIGI{value});
            CHECK_ITER(it, b, iter);
            LOG("found %s at %zu\n", list_digi_it_done(&it) ? "no" : "yes", list_digi_it_index(&it));
            break;
        }
        case TEST_SEARCH_N_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            size_t count = TEST_RAND(4);
            value = pick_random(&a);
            LOG("search_n_range %zu %d\n", count, value);
            print_lst_range(first_a1);
            pos = list_digi_search_n_range(&first_a1, count, digi_init(value));
            iter = search_n(first_b1, last_b1, count, DIGI{value});
            CHECK_RANGE(*pos, iter, last_b1);
            LOG("found %s at %zu\n", list_digi_it_done(pos) ? "no" : "yes", list_digi_it_index(pos));
            break;
        }
        case TEST_ADJACENT_FIND: {
            print_lst(&a);
            it = list_digi_adjacent_find(&a);
            iter = adjacent_find(b.begin(), b.end());
            CHECK_ITER(it, b, iter);
            LOG("found %s\n", list_digi_it_done(&it) ? "no" : "yes");
            break;
        }
        case TEST_ADJACENT_FIND_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            // print_list_range(range);
            pos = list_digi_adjacent_find_range(&first_a1);
            iter = adjacent_find(first_b1, last_b1);
            CHECK_RANGE(*pos, iter, last_b1);
            LOG("found %s\n", list_digi_it_done(pos) ? "no" : "yes");
            break;
        }
        case TEST_FIND_FIRST_OF: {
            setup_lists(&aa, bb, TEST_RAND(5), NULL);
            last_b2 = bb.end();
            first_a2 = list_digi_begin(&aa);
            if (list_digi_it_index(&first_a2) + 5 < aa.size)
            {
                list_digi_it last_a2 = first_a2;
                list_digi_it_advance(&last_a2, 5);
                list_digi_it_set_end(&first_a2, &last_a2);
                last_b2 = bb.begin();
                std::advance(last_b2, 5);
            }
            print_lst(&a);
            LOG("last_b2: %ld\n", std::distance(bb.begin(), last_b2));
            print_lst(&aa);
            it = list_digi_find_first_of(&a, &first_a2);
            iter = std::find_first_of(b.begin(), b.end(), bb.begin(), last_b2);
            LOG("=> %s/%s, %ld/%ld: %d/%d\n", !list_digi_it_done(&it) ? "yes" : "no", iter != b.end() ? "yes" : "no",
                list_digi_it_index(&it), distance(b.begin(), iter), !list_digi_it_done(&it) ? *it.ref->value : -1,
                iter != b.end() ? *iter->value : -1);
            CHECK_RANGE(it, iter, b.end());
            list_digi_free(&aa);
            break;
        }
        case TEST_FIND_FIRST_OF_RANGE: {
            setup_lists(&aa, bb, TEST_RAND(5), NULL);
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            print_lst(&a);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);
            print_lst(&aa);

            found_a = list_digi_find_first_of_range(&first_a1, &first_a2);
            iter = std::find_first_of(first_b1, last_b1, first_b2, last_b2);
            LOG("=> %s/%s, %ld/%ld\n", found_a ? "yes" : "no", iter != last_b1 ? "yes" : "no",
                list_digi_it_index(&first_a1), distance(b.begin(), iter));
            if (found_a)
                assert(iter != last_b1);
            else
                assert(iter == last_b1);
            // CHECK_RANGE(first_a1, iter, last_b1);
            list_digi_free(&aa);
            break;
        }
        case TEST_FIND_END: {
            setup_lists(&aa, bb, TEST_RAND(4), NULL);
            print_lst(&aa);
            first_a2 = list_digi_begin(&aa);
            it = list_digi_find_end(&a, &first_a2);
            iter = std::find_end(b.begin(), b.end(), bb.begin(), bb.end());
            found_a = !list_digi_it_done(&it);
            found_b = iter != b.end();
            CHECK_ITER(it, b, iter);
            assert(found_a == found_b);
            list_digi_free(&aa);
            break;
        }
        case TEST_FIND_END_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            setup_lists(&aa, bb, TEST_RAND(4), NULL);
            print_lst(&aa);
            first_a2 = list_digi_begin(&aa);
#if __cpp_lib_erase_if >= 202002L
            first_a1 = list_digi_find_end_range(&first_a1, &first_a2);
            iter = std::find_end(first_b1, last_b1, bb.begin(), bb.end());
            CHECK_RANGE(first_a1, iter, last_b1);
#endif
            list_digi_free(&aa);
            break;
        }
        case TEST_UNIQUE_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            print_lst_range(first_a1);
            it = list_digi_unique_range(&first_a1);
            found_a = !list_digi_it_done(&it);
            index = list_digi_it_index(&it);
            iter = unique(first_b1, last_b1);
            found_b = iter != last_b1;
            long dist = std::distance(b.begin(), iter);
            if (found_b)
                b.erase(iter, last_b1);
            print_lst_range(first_a1);
            print_list(b);
            LOG("found %s at %zu, ", found_a ? "yes" : "no", index);
            LOG("vs found %s at %ld\n", found_b ? "yes" : "no", dist);
            assert(found_a == found_b);
            assert((long)index == dist); // FIXME
            break;
        }
        case TEST_LOWER_BOUND: // 73
        {
            list_digi_sort(&a);
            b.sort();
            value = pick_random(&a);
            it = list_digi_lower_bound(&a, digi_init(value));
            iter = lower_bound(b.begin(), b.end(), DIGI{value});
            if (iter != b.end())
            {
                LOG("%d: %d vs %d\n", value, *it.ref->value, *iter->value);
            }
            CHECK_ITER(it, b, iter);
            break;
        }
        case TEST_UPPER_BOUND: {
            list_digi_sort(&a);
            b.sort();
            value = pick_random(&a);
            it = list_digi_upper_bound(&a, digi_init(value));
            iter = upper_bound(b.begin(), b.end(), DIGI{value});
            if (iter != b.end())
            {
                LOG("%d: %d vs %d\n", value, *it.ref->value, *iter->value);
            }
            CHECK_ITER(it, b, iter);
            break;
        }
        case TEST_LOWER_BOUND_RANGE: {
            list_digi_sort(&a);
            b.sort();
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            value = pick_random(&a);
            pos = list_digi_lower_bound_range(&first_a1, digi_init(value));
            iter = lower_bound(first_b1, last_b1, DIGI{value});
            if (iter != last_b1)
            {
                LOG("%d: %d vs %d\n", value, *pos->ref->value, *iter->value);
            }
            CHECK_RANGE(*pos, iter, last_b1);
            break;
        }
        case TEST_UPPER_BOUND_RANGE: {
            list_digi_sort(&a);
            b.sort();
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            value = pick_random(&a);
            pos = list_digi_upper_bound_range(&first_a1, digi_init(value));
            iter = upper_bound(first_b1, last_b1, DIGI{value});
            if (iter != last_b1)
            {
                LOG("%d: %d vs %d\n", value, *pos->ref->value, *iter->value);
            }
            CHECK_RANGE(*pos, iter, last_b1);
            break;
        }
        case TEST_BINARY_SEARCH: {
            list_digi_sort(&a);
            b.sort();
            value = pick_random(&a);
            found_a = list_digi_binary_search(&a, digi_init(value));
            found_b = binary_search(b.begin(), b.end(), DIGI{value});
            LOG("%d: %d vs %d\n", value, (int)found_a, (int)found_b);
            assert(found_a == found_b);
            break;
        }
        case TEST_BINARY_SEARCH_RANGE: {
            list_digi_sort(&a);
            b.sort();
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            value = pick_random(&a);
            found_a = list_digi_binary_search_range(&first_a1, digi_init(value));
            found_b = binary_search(first_b1, last_b1, DIGI{value});
            LOG("%d: %d vs %d\n", value, (int)found_a, (int)found_b);
            assert(found_a == found_b);
            break;
        }
        case TEST_LEXICOGRAPHICAL_COMPARE: {
            aa = list_digi_copy(&a);
            bb = b;
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            get_random_iters(&aa, &first_a2, bb, first_b2, last_b2);
            found_a = list_digi_lexicographical_compare(&first_a1, &first_a2);
            found_b = std::lexicographical_compare(first_b1, last_b1, first_b2, last_b2);
            LOG("found_a: %d found_b %d\n", (int)found_a, (int)found_b);
            assert(found_a == found_b);
            list_digi_free(&aa);
            break;
        }
        case TEST_IS_SORTED: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            print_lst_range(first_a1);
            found_a = list_digi_is_sorted(&first_a1);
            found_b = std::is_sorted(first_b1, last_b1);
            LOG("found_a: %d found_b %d\n", (int)found_a, (int)found_b);
            assert(found_a == found_b);
            break;
        }
        case TEST_IS_SORTED_UNTIL: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            print_lst_range(first_a1);
            first_a2 = first_a1;
            first_a2.node = first_a1.end;
            pos = list_digi_is_sorted_until(&first_a1, &first_a2);
            first_b1 = std::is_sorted_until(first_b1, last_b1);
            LOG("=> %s/%s, %ld/%ld: %d/%d\n", !list_digi_it_done(pos) ? "yes" : "no", first_b1 != last_b1 ? "yes" : "no",
                list_digi_it_index(pos), distance(b.begin(), first_b1), !list_digi_it_done(pos) ? *pos->ref->value : -1,
                first_b1 != last_b1 ? *first_b1->value : -1);
            CHECK_RANGE(*pos, first_b1, last_b1);
            break;
        }
        case TEST_REVERSE_RANGE: {
            get_random_iters(&a, &first_a1, b, first_b1, last_b1);
            print_lst_range(first_a1);
            list_digi_reverse_range(&first_a1);
            reverse(first_b1, last_b1);
            print_lst(&a);
            print_list(b);
            CHECK(a, b);
            break;
        }

        default:
#ifdef DEBUG
            printf("unhandled testcase %d %s\n", which, test_names[which]);
#else
            printf("unhandled testcase %d\n", which);
#endif
            break;
        }
        list_digi_verify(&a);
        CHECK(a, b);
        list_digi_free(&a);
    }
    FINISH_TEST(__FILE__);
}

#endif // C++11
