/* algorithm.h inplace_merge on vector and list: two sorted runs of 2 merged */
#include "verify.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/vector.h"

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include "ctl/list.h"

static int less(int *a, int *b)
{
    return *a < *b;
}

int main(void)
{
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(4);
    const int b1 = NONDET_INT(2);
    const int b2 = NONDET_INT(3);
    // two sorted runs [a1 a2] [b1 b2], values distinct and small
    ASSUME(a1 >= 0 && a1 < a2 && a2 < 8 && b1 >= 0 && b1 < b2 && b2 < 8);
    ASSUME(a1 != b1 && a1 != b2 && a2 != b1 && a2 != b2);

    vec_int v = vec_int_init();
    v.compare = less;
    vec_int_push_back(&v, a1);
    vec_int_push_back(&v, a2);
    vec_int_push_back(&v, b1);
    vec_int_push_back(&v, b2);
    vec_int_it first = vec_int_begin(&v);
    vec_int_it middle = vec_int_begin(&v);
    vec_int_it_advance(&middle, 2);
    vec_int_it last = vec_int_end(&v);
    vec_int_inplace_merge(&first, &middle, &last);
    assert(v.size == 4);
    for (size_t i = 1; i < 4; i++)
        assert(v.vector[i - 1] < v.vector[i]);
    // a permutation of the input: the minimum and maximum are in place
    assert(v.vector[0] == (a1 < b1 ? a1 : b1));
    assert(v.vector[3] == (a2 > b2 ? a2 : b2));
    vec_int_free(&v);

    // empty second range: unchanged
    list_int l = list_int_init();
    l.compare = less;
    list_int_push_back(&l, b2);
    list_int_push_back(&l, a1 + 8);
    list_int_it lf = list_int_begin(&l);
    list_int_it le = list_int_end(&l);
    list_int_inplace_merge(&lf, &le, &le);
    assert(*list_int_front(&l) == b2 && *list_int_back(&l) == a1 + 8);
    // runs [b2] [a1]: merged ascending
    list_int_free(&l);
    l = list_int_init();
    l.compare = less;
    list_int_push_back(&l, b2);
    list_int_push_back(&l, a1);
    lf = list_int_begin(&l);
    list_int_it lm = list_int_begin(&l);
    list_int_it_next(&lm);
    le = list_int_end(&l);
    list_int_inplace_merge(&lf, &lm, &le);
    assert(*list_int_front(&l) == (a1 < b2 ? a1 : b2));
    assert(*list_int_back(&l) == (a1 < b2 ? b2 : a1));
    list_int_free(&l);
    return 0;
}
