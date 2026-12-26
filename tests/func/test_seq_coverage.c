/* Rarely used paths of the sequence containers: array, vector, string, deque
   and the integral defaults. Fixed inputs with hand-computed results. */
#include <assert.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include <stdlib.h>

// owns its value: detects missing or duplicate frees
typedef struct
{
    int *value;
} digi;

static inline digi digi_init(int value)
{
    digi self = {(int *)malloc(sizeof(int))};
    *self.value = value;
    return self;
}

static inline void digi_free(digi *self)
{
    free(self->value);
}

static inline digi digi_copy(digi *self)
{
    return digi_init(*self->value);
}


typedef struct
{
    int x, y;
} point;
typedef int myint;

#define POD
#define T int
#define N 8
#include <ctl/array.h>

#define POD
#define T char
#define N 8
#include <ctl/array.h>

#define POD
#define NOT_INTEGRAL
#define T point
#define N 4
#include <ctl/array.h>

#define T digi
#define N 4
#include <ctl/array.h>

#define POD
#define T int
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include <ctl/vector.h>
#undef INCLUDE_ALGORITHM

#define POD
#define T myint
#include <ctl/vector.h>

#define T digi
#include <ctl/vector.h>

#include <ctl/string.h>

#define POD
#define DEQ_BUCKET_SIZE 4
#define T int
#include <ctl/deque.h>

#define DEQ_BUCKET_SIZE 4
#define T digi
#include <ctl/deque.h>

static void test_integral(void)
{
    int a = 1, b = 2;
    assert(_arr8_int__default_integral_compare3(&a, &b) == -1);
    assert(_arr8_int__default_integral_compare3(&b, &a) == 1);
    assert(_arr8_int__default_integral_compare3(&a, &a) == 0);
    assert(_arr8_int__type_is_integral());
    assert(_arr8_char__type_is_integral());
    // only detected by name
    assert(!_vec_myint__type_is_integral());

    // no default methods for non-integral types
    arr4_point p = arr4_point_init();
    assert(p.compare == NULL);
    assert(p.equal == NULL);
    assert(p.copy != NULL);
    {
        // through a volatile pointer, as the call of the empty function is optimized away
        void (*volatile set_default_methods)(arr4_point *) = _arr4_point__set_default_methods;
        const point pt = {1, 2};
        p.vector[1] = pt;
        set_default_methods(&p);
        assert(p.compare == NULL);
        assert(p.equal == NULL);
        assert(p.vector[1].x == 1 && p.vector[1].y == 2);
        arr4_point_clear(&p);
        for (int i = 0; i < 4; i++)
            assert(p.vector[i].x == 0 && p.vector[i].y == 0);
    }
    arr4_point_free(&p);
}

static arr8_int iota8(int start, int step)
{
    arr8_int a = arr8_int_init();
    for (int i = 0; i < 8; i++)
        arr8_int_set(&a, i, start + i * step);
    return a;
}

static void check_range(arr8_int_it *it, const int *expected, long n)
{
    assert(arr8_int_it_distance_range(it) == n);
    for (long i = 0; i < n; i++)
        assert(it->ref[i] == expected[i]);
    arr8_int_free(it->container);
    free(it->container);
}

static void test_array(void)
{
    arr8_int a = iota8(1, 1); // 1..8
    assert(arr8_int_max_size() == 8);
    assert(arr8_int_get(&a, 3) == 4);
    assert(arr8_int_zero(arr8_int_at(&a, 3)) == 1);
    assert(arr8_int_find(&a, 99) == NULL);
    assert(arr8_int_find(&a, 5) == &a.vector[4]);

    // iterators
    arr8_int_it first = arr8_int_begin(&a);
    arr8_int_it last = arr8_int_begin(&a);
    arr8_int_it_advance(&last, 5);
    assert(*last.ref == 6);
    arr8_int_it_set_pos(&first, &last);
    assert(first.ref == last.ref);
    first = arr8_int_begin(&a);
    arr8_int_it_range(&first, &last);
    assert(first.end == &a.vector[5]);
    assert(last.end == &a.vector[5]);
    assert(arr8_int_it_distance_range(&first) == 5);
    // out of range advances to the end
    first = arr8_int_begin(&a);
    arr8_int_it_advance(&first, 9);
    assert(arr8_int_it_done(&first));
    first = arr8_int_begin(&a);
    arr8_int_it_advance(&first, -1);
    assert(arr8_int_it_done(&first));

    // fill a range
    first = arr8_int_begin(&a);
    arr8_int_it_advance(&first, 2);
    arr8_int_it_range(&first, &last); // [2, 5)
    arr8_int_fill_range(&first, 42);
    {
        const int expected[8] = {1, 2, 42, 42, 42, 6, 7, 8};
        assert(memcmp(a.vector, expected, sizeof(expected)) == 0);
    }
    arr8_int_fill_zero(&first);
    {
        const int expected[8] = {1, 2, 0, 0, 0, 6, 7, 8};
        assert(memcmp(a.vector, expected, sizeof(expected)) == 0);
    }
    // the count is truncated to N
    arr8_int_assign(&a, 20, 7);
    for (int i = 0; i < 8; i++)
        assert(a.vector[i] == 7);
    arr8_int_free(&a);

    // bytes
    arr8_char c = arr8_char_init();
    arr8_char_fill(&c, 'a');
    arr8_char_it cfirst = arr8_char_begin(&c);
    arr8_char_it clast = arr8_char_begin(&c);
    arr8_char_it_advance(&cfirst, 1);
    arr8_char_it_advance(&clast, 4);
    arr8_char_it_range(&cfirst, &clast); // [1, 4)
    arr8_char_fill_range(&cfirst, 'b');
    assert(memcmp(c.vector, "abbbaaaa", 8) == 0);
    arr8_char_it_advance(&cfirst, 1);
    arr8_char_fill_zero(&cfirst); // [2, 4)
    assert(memcmp(c.vector, "ab\0\0aaaa", 8) == 0);
    arr8_char_fill_n(&c, 3, 'z');
    assert(memcmp(c.vector, "zzz\0aaaa", 8) == 0);
    arr8_char_fill_n(&c, 9, 'y'); // too many: ignored
    assert(memcmp(c.vector, "zzz\0aaaa", 8) == 0);
    arr8_char_free(&c);

    // non-POD
    arr4_digi d = arr4_digi_init();
    arr4_digi_fill(&d, digi_init(1));
    arr4_digi_it dfirst = arr4_digi_begin(&d);
    arr4_digi_it dlast = arr4_digi_begin(&d);
    arr4_digi_it_advance(&dfirst, 1);
    arr4_digi_it_advance(&dlast, 3);
    arr4_digi_it_range(&dfirst, &dlast); // [1, 3)
    arr4_digi_fill_range(&dfirst, digi_init(9));
    assert(*d.vector[0].value == 1);
    assert(*d.vector[1].value == 9);
    assert(*d.vector[2].value == 9);
    assert(*d.vector[3].value == 1);
    assert(d.vector[1].value != d.vector[2].value);
    // too many: ignored, but the value is consumed
    arr4_digi_fill_n(&d, 5, digi_init(3));
    assert(*d.vector[0].value == 1);
    assert(*d.vector[1].value == 9);
    assert(*d.vector[3].value == 1);
    // fill_zero does not free: the range must be empty or given up
    digi_free(&d.vector[1]);
    digi_free(&d.vector[2]);
    arr4_digi_fill_zero(&dfirst);
    assert(*d.vector[0].value == 1);
    assert(d.vector[1].value == NULL);
    assert(d.vector[2].value == NULL);
    assert(*d.vector[3].value == 1);
    arr4_digi_free(&d);
}

// with elements in both ranges
static void test_array_set_ops(void)
{
    arr8_int a = iota8(1, 1);                         // 1 2 3 4 5 6 7 8
    arr8_int b = iota8(2, 2);                         // 2 4 6 8 10 12 14 16
    arr8_int_it r1, r2, it;

    r1 = arr8_int_begin(&a);
    r2 = arr8_int_begin(&b);
    it = arr8_int_intersection_range(&r1, &r2);
    {
        const int expected[] = {2, 4, 6, 8};
        check_range(&it, expected, 4);
    }

    r1 = arr8_int_begin(&a);
    r2 = arr8_int_begin(&b);
    it = arr8_int_difference_range(&r1, &r2);
    {
        const int expected[] = {1, 3, 5, 7};
        check_range(&it, expected, 4);
    }

    r1 = arr8_int_begin(&a);
    r2 = arr8_int_begin(&b);
    it = arr8_int_symmetric_difference_range(&r1, &r2);
    {
        const int expected[] = {1, 3, 5, 7, 10, 12, 14, 16};
        check_range(&it, expected, 8);
    }

    // a value of the second range below the first one
    arr8_int_free(&a);
    a = iota8(3, 1);                                  // 3 4 5 6 7 8 9 10
    r1 = arr8_int_begin(&a);
    r2 = arr8_int_begin(&b);
    it = arr8_int_symmetric_difference_range(&r1, &r2);
    {
        const int expected[] = {2, 3, 5, 7, 9, 12, 14, 16};
        check_range(&it, expected, 8);
    }
    arr8_int_free(&a);
    arr8_int_free(&b);
}

static void check_vec(vec_int *v, const int *expected, size_t n)
{
    assert(v->size == n);
    for (size_t i = 0; i < n; i++)
        assert(v->vector[i] == expected[i]);
}

static void test_vector(void)
{
    vec_int v = vec_int_init();
    for (int i = 1; i <= 5; i++)
        vec_int_push_back(&v, i);

    // iterators
    vec_int_it first = vec_int_begin(&v);
    vec_int_it last = vec_int_it_iter(&v, 3);
    vec_int_it_range(&first, &last);
    assert(first.end == &v.vector[3]);
    assert(last.end == &v.vector[3]);
    assert(vec_int_it_distance_range(&first) == 3);
    vec_int_it_set_pos(&first, &last);
    assert(first.ref == &v.vector[3]);
    assert(vec_int_it_done(&first));
    // out of range advances to the end
    first = vec_int_begin(&v);
    vec_int_it_advance(&first, 6);
    assert(first.ref == &v.vector[5]);
    first = vec_int_begin(&v);
    vec_int_it_advance(&first, -1);
    assert(first.ref == &v.vector[5]);

    // insert from itself, in the middle: the sources are shifted
    {
        vec_int_it pos = vec_int_it_iter(&v, 1);
        vec_int_it range = vec_int_it_iter(&v, 2); // 3 4 5
        vec_int_insert_range(&pos, &range);
        const int expected[] = {1, 3, 4, 5, 2, 3, 4, 5};
        check_vec(&v, expected, 8);
    }
    // and at the end
    {
        vec_int_it pos = vec_int_end(&v);
        vec_int_it range = vec_int_begin(&v);
        vec_int_it stop = vec_int_it_iter(&v, 2);
        vec_int_it_set_end(&range, &stop); // 1 3
        vec_int_insert_range(&pos, &range);
        const int expected[] = {1, 3, 4, 5, 2, 3, 4, 5, 1, 3};
        check_vec(&v, expected, 10);
    }
    {
        vec_int_it pos = vec_int_end(&v);
        int value = 7;
        vec_int_emplace(&pos, &value);
        pos = vec_int_end(&v);
        vec_int_insert_count(&pos, 2, 9);
        const int expected[] = {1, 3, 4, 5, 2, 3, 4, 5, 1, 3, 7, 9, 9};
        check_vec(&v, expected, 13);
    }
    // assign more than there are
    {
        const int source[] = {10, 11, 12, 13, 14};
        int from[5];
        memcpy(from, source, sizeof(source));
        vec_int_clear(&v);
        vec_int_push_back(&v, 1);
        vec_int_push_back(&v, 2);
        vec_int_assign_range(&v, from, from + 5);
        check_vec(&v, source, 5);
    }
    // insert at the end
    {
        vec_int_it pos = vec_int_end(&v);
        vec_int_insert(&pos, 15);
        const int expected[] = {10, 11, 12, 13, 14, 15};
        check_vec(&v, expected, 6);
        assert(pos.ref == &v.vector[6]);
        assert(vec_int_it_done(&pos));
    }
    // adjacent_difference
    {
        v.vector[2] = 20; // 10 11 20 13 14 15
        // an empty range changes nothing
        vec_int_it range = vec_int_end(&v);
        vec_int_adjacent_difference_range(&range, NULL);
        const int same[] = {10, 11, 20, 13, 14, 15};
        check_vec(&v, same, 6);
        range = vec_int_begin(&v);
        vec_int_adjacent_difference_range(&range, NULL);
        const int expected[] = {10, 1, 9, -7, 1, 1};
        check_vec(&v, expected, 6);
    }
    vec_int_free(&v);

    // move a range to another vector
    vec_digi a = vec_digi_init();
    vec_digi b = vec_digi_init();
    for (int i = 0; i < 6; i++)
        vec_digi_push_back(&a, digi_init(i));
    vec_digi_push_back(&b, digi_init(100));
    vec_digi_it range = vec_digi_it_iter(&a, 1);
    vec_digi_it stop = vec_digi_it_iter(&a, 4);
    vec_digi_it_set_end(&range, &stop); // 1 2 3
    int *moved = a.vector[2].value;
    assert(vec_digi_move_range(&range, &b) == &b);
    assert(vec_digi_it_done(&range));
    assert(a.size == 3);
    assert(*a.vector[0].value == 0);
    assert(*a.vector[1].value == 4);
    assert(*a.vector[2].value == 5);
    assert(b.size == 4);
    assert(*b.vector[0].value == 100);
    assert(*b.vector[1].value == 1);
    assert(*b.vector[2].value == 2);
    assert(*b.vector[3].value == 3);
    assert(b.vector[2].value == moved); // moved, not copied
    // into itself: nothing to do
    range = vec_digi_begin(&b);
    assert(vec_digi_move_range(&range, &b) == &b);
    assert(b.size == 4);
    assert(*b.vector[0].value == 100);
    assert(*b.vector[3].value == 3);
    vec_digi_free(&a);
    vec_digi_free(&b);
}

static void test_string(void)
{
    str s = str_init("hello world");
    assert(str_end(&s) == s.vector + 11);
    assert(*str_end(&s) == '\0');
    assert(str_find(&s, "world") == 6);
    assert(str_find(&s, "hello") == 0);
    assert(str_find(&s, "worlds") == SIZE_MAX);
    assert(str_end(&s) - str_begin(&s) == (long)s.size);

    // sub-ranges of both strings
    str chars = str_init("wolxyz");
    str_it range1 = str_it_begin(&s);
    str_it stop1 = str_it_iter(&s, 5);
    str_it_set_end(&range1, &stop1); // hello
    str_it range2 = str_it_begin(&chars);
    str_it stop2 = str_it_iter(&chars, 2);
    str_it_set_end(&range2, &stop2); // wo
    assert(str_find_first_of_range(&range1, &range2));
    assert(range1.ref == &s.vector[4]);
    assert(strcmp(s.vector, "hello world") == 0);
    assert(strcmp(chars.vector, "wolxyz") == 0);
    // l is not in range2, and the o's are not in range1
    range1 = str_it_begin(&s);
    stop1 = str_it_iter(&s, 4);
    str_it_set_end(&range1, &stop1); // hell
    assert(!str_find_first_of_range(&range1, &range2));
    assert(str_it_done(&range1));
    assert(strcmp(s.vector, "hello world") == 0);
    assert(strcmp(chars.vector, "wolxyz") == 0);
    // an empty range2: not found, range1 at its end
    range1 = str_it_begin(&s);
    range2 = str_it_end(&chars);
    assert(!str_find_first_of_range(&range1, &range2));
    assert(str_it_done(&range1));
    assert(range1.ref == &s.vector[11]);
    // an empty range1
    range1 = str_it_iter(&s, 3);
    str_it_set_end(&range1, &range1);
    range2 = str_it_begin(&chars);
    assert(!str_find_first_of_range(&range1, &range2));
    assert(str_it_done(&range1));
    assert(range1.ref == &s.vector[3]);
    str_free(&chars);

    // short strings shrink to 15, as in the STL
    str_reserve(&s, 100);
    assert(s.capacity >= 100);
    str_shrink_to_fit(&s);
    assert(s.capacity == 15);
    assert(s.size == 11);
    assert(strcmp(s.vector, "hello world") == 0);
    str_free(&s);
    s = str_init("");
    str_reserve(&s, 100);
    str_shrink_to_fit(&s);
    assert(s.capacity == 15);
    assert(s.size == 0);
    assert(*s.vector == '\0');
    str_free(&s);
}

static void test_deque(void)
{
    deq_int d = deq_int_init();
    // into an empty deque
    deq_int_insert_index(&d, 0, 0);
    assert(d.size == 1);
    assert(*deq_int_at(&d, 0) == 0);
    deq_int_clear(&d);
    assert(d.size == 0);
    {
        deq_int_it pos = deq_int_begin(&d);
        deq_int_insert(&pos, 0);
        assert(d.size == 1);
        assert(*deq_int_at(&d, 0) == 0);
    }
    for (int i = 1; i < 10; i++)
        deq_int_push_back(&d, i);

    {
        // a no-op: through a volatile pointer, as the call is optimized away
        void (*volatile shrink_to_fit)(deq_int *) = deq_int_shrink_to_fit;
        shrink_to_fit(&d);
    }
    assert(d.size == 10);
    for (int i = 0; i < 10; i++)
        assert(*deq_int_at(&d, i) == i);

    {
        deq_int_bucket *page = *deq_int_first(&d);
        assert(deq_int_bucket_next(page) == page);
    }
    {
        deq_int_it found = deq_int_find(&d, 7);
        assert(found.index == 7);
        assert(*found.ref == 7);
        found = deq_int_find(&d, 99);
        assert(deq_int_it_done(&found));
        assert(found.index == 10);
    }

    // iterators
    deq_int_it first = deq_int_begin(&d);
    deq_int_it last = deq_int_begin(&d);
    deq_int_it_advance(&last, 6);
    assert(*last.ref == 6);
    deq_int_it_range(&first, &last);
    assert(first.end == 6);
    assert(last.end == 6);
    assert(deq_int_it_distance_range(&first) == 6);
    deq_int_it_set_pos(&first, &last);
    assert(first.index == 6);
    assert(deq_int_it_done(&first));
    // out of range advances to the end
    first = deq_int_begin(&d);
    deq_int_it_advance(&first, 13);
    assert(first.index == 10);
    assert(first.ref == NULL);
    first = deq_int_begin(&d);
    deq_int_it_advance(&first, -1);
    assert(first.index == 10);
    assert(first.ref == NULL);
    // the end stays within [index, size]
    first = deq_int_begin(&d);
    deq_int_it_advance(&first, 2);
    deq_int_it_advance_end(&first, -3);
    assert(first.end == 7);
    deq_int_it_advance_end(&first, 4);
    assert(first.end == 7);
    deq_int_it_advance_end(&first, -6);
    assert(first.end == 7);
    deq_int_it_advance_end(&first, 3);
    assert(first.end == 10);
    assert(first.index == 2);
    deq_int_free(&d);

    // move a range to another deque
    deq_digi a = deq_digi_init();
    deq_digi b = deq_digi_init();
    for (int i = 0; i < 10; i++)
        deq_digi_push_back(&a, digi_init(i));
    deq_digi_push_back(&b, digi_init(100));
    deq_digi_it range = deq_digi_begin(&a);
    deq_digi_it stop = deq_digi_begin(&a);
    deq_digi_it_advance(&range, 2);
    deq_digi_it_advance(&stop, 5);
    deq_digi_it_set_end(&range, &stop); // 2 3 4
    int *moved = deq_digi_at(&a, 3)->value;
    assert(deq_digi_move_range(&range, &b) == &b);
    assert(range.end == range.index);
    {
        const int expected_a[] = {0, 1, 5, 6, 7, 8, 9};
        const int expected_b[] = {100, 2, 3, 4};
        assert(a.size == 7);
        for (size_t i = 0; i < a.size; i++)
            assert(*deq_digi_at(&a, i)->value == expected_a[i]);
        assert(b.size == 4);
        for (size_t i = 0; i < b.size; i++)
            assert(*deq_digi_at(&b, i)->value == expected_b[i]);
        assert(deq_digi_at(&b, 2)->value == moved); // moved, not copied
    }
    deq_digi_free(&a);
    deq_digi_free(&b);
}

int main(void)
{
    test_integral();
    test_array();
    test_array_set_ops();
    test_vector();
    test_string();
    test_deque();
    return 0;
}
