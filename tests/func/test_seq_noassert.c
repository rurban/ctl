/* The out of range handling of vector, string and deque in a release build.
   Without NDEBUG these arguments are caught by an assertion. */
#ifndef NDEBUG
#define NDEBUG
#endif
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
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


#define POD
#define T int
#include <ctl/vector.h>

#include <ctl/string.h>

#define POD
#define DEQ_BUCKET_SIZE 4
#define T int
#include <ctl/deque.h>

#define DEQ_BUCKET_SIZE 4
#define T digi
#include <ctl/deque.h>

// assert is disabled
#define CHECK(x)                                                                                                       \
    if (!(x))                                                                                                          \
    {                                                                                                                  \
        fprintf(stderr, "%s:%d: CHECK(%s) failed\n", __FILE__, __LINE__, #x);                                          \
        abort();                                                                                                       \
    }

int main(void)
{
    // reserve above max_size is ignored
    vec_int v = vec_int_init();
    vec_int_push_back(&v, 1);
    const size_t capacity = v.capacity;
    int *vector = v.vector;
    vec_int_reserve(&v, vec_int_max_size() + 1);
    CHECK(v.capacity == capacity);
    CHECK(v.vector == vector);
    CHECK(v.size == 1);
    CHECK(v.vector[0] == 1);
    vec_int_free(&v);

    // substr behind the end is empty
    str s = str_init("hello");
    str sub = str_substr(&s, 100, 3);
    CHECK(sub.size == 0);
    CHECK(strcmp(sub.vector, "") == 0);
    str_free(&sub);
    sub = str_substr(&s, 3, 100);
    CHECK(strcmp(sub.vector, "lo") == 0);
    str_free(&sub);
    str_free(&s);

    // at behind the end
    deq_int d = deq_int_init();
    CHECK(deq_int_at(&d, 0) == NULL);
    CHECK(deq_int_at(&d, 3) == NULL);
    CHECK(d.pages == NULL);
    CHECK(d.size == 0);
    CHECK(d.capacity == 0);
    for (int i = 0; i < 6; i++)
        deq_int_push_back(&d, i);
    deq_int_bucket **pages = d.pages;
    const size_t deq_capacity = d.capacity;
    CHECK(deq_int_at(&d, 6) == NULL);
    CHECK(deq_int_at(&d, 7) == NULL);
    CHECK(d.pages == pages);
    CHECK(d.capacity == deq_capacity);
    CHECK(d.size == 6);
    for (int i = 0; i < 6; i++)
        CHECK(*deq_int_at(&d, i) == i);
    deq_int_free(&d);

    // insert_count with an overflowing count: ignored, but the value is consumed
    deq_digi a = deq_digi_init();
    for (int i = 0; i < 3; i++)
        deq_digi_push_back(&a, digi_init(i));
    deq_digi_it pos = deq_digi_begin(&a);
    CHECK(deq_digi_insert_count(&pos, SIZE_MAX, digi_init(7)) == NULL);
    pos = deq_digi_begin(&a);
    CHECK(deq_digi_insert_count(&pos, deq_digi_max_size(), digi_init(7)) == NULL);
    CHECK(a.size == 3);
    for (int i = 0; i < 3; i++)
        CHECK(*deq_digi_at(&a, i)->value == i);
    deq_digi_free(&a);
    return 0;
}
