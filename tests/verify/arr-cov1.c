/* array: init empty max_size get set front back data begin end fill fill_range fill_zero clear zero swap find free */
#include "verify.h"

#define POD
#define T int
#define N 4
#include "ctl/array.h"

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    ASSUME(x >= -8 && x <= 8 && y >= -8 && y < 0);
    arr4_int a = arr4_int_init();
    arr4_int b = arr4_int_init();
    assert(!arr4_int_empty(&a));
    assert(arr4_int_max_size() == 4);
    assert(arr4_int_zero(&a.vector[0]));
    arr4_int_fill(&a, x);
    for (size_t i = 0; i < 4; i++)
        assert(arr4_int_get(&a, i) == x);
    arr4_int_set(&a, 0, y);
    arr4_int_set(&a, 3, y + 1);
    assert(*arr4_int_front(&a) == y && *arr4_int_back(&a) == y + 1);
    assert(arr4_int_data(&a) == &a.vector[0]);
    arr4_int_it r = arr4_int_it_iter(&a, 1);
    r.end = &a.vector[3];
    arr4_int_fill_range(&r, y);
    assert(a.vector[1] == y && a.vector[2] == y && a.vector[3] == y + 1);
    r = arr4_int_it_iter(&a, 2);
    arr4_int_fill_zero(&r);
    assert(a.vector[0] == y && a.vector[1] == y && a.vector[2] == 0 && a.vector[3] == 0);
    arr4_int_it e = arr4_int_end(&a);
    arr4_int_it bg = arr4_int_begin(&a);
    assert(arr4_int_it_distance(&bg, &e) == 4);
    assert(arr4_int_find(&a, y) == &a.vector[0]);
    assert(arr4_int_find(&a, 0) == &a.vector[2]);
    assert(arr4_int_find(&a, 9) == NULL);
    arr4_int_fill(&b, x);
    arr4_int_swap(&a, &b);
    assert(a.vector[0] == x && b.vector[0] == y && b.vector[2] == 0);
    arr4_int_clear(&a);
    for (size_t i = 0; i < 4; i++)
        assert(a.vector[i] == 0);
    arr4_int_free(&a);
    arr4_int_free(&b);
    return 0;
}
