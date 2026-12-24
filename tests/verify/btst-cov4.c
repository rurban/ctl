/* btree_set: generate, generate_n, generate_n_range (generate_range:
   btst-cov6)
   (values are inserted, never written in place) */
#include "verify.h"

#define BTSET_MAX_KEYS 3
#define POD
#define T int
#include "ctl/btree_set.h"

static int compare3(int *l, int *r)
{
    return (*l > *r) - (*l < *r);
}

static int g;
static int gen(void)
{
    return g++;
}

int main(void)
{
    const int start = NONDET_INT(2);
    ASSUME(start >= 0 && start < 8);
    btset_int a = btset_int_init(compare3);
    btset_int_insert(&a, 10);
    btset_int_insert(&a, 20);
    g = start;
    btset_int_generate(&a, gen); // replaces both values
    assert(a.size == 2 && *btset_int_front(&a) == start && *btset_int_back(&a) == start + 1);
    btset_int_generate_n(&a, 1, gen);
    assert(a.size == 3 && *btset_int_back(&a) == start + 2);
    btset_int_it r = btset_int_begin(&a);
    btset_int_generate_n_range(&r, 1, gen);
    assert(a.size == 4 && *btset_int_back(&a) == start + 3);
    btset_int_free(&a);
    return 0;
}
