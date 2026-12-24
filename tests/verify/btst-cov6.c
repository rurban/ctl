/* btree_set: generate_range on the first two of 4 fixed values (generate,
   generate_n, generate_n_range: btst-cov4) */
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
    const int start = 2; // concrete: with a nondet start it exceeds 600s
    btset_int a = btset_int_init(compare3);
    btset_int_insert(&a, 10);
    btset_int_insert(&a, 20);
    btset_int_insert(&a, start);
    btset_int_insert(&a, start + 1);
    g = 30;
    btset_int_it r2 = btset_int_begin(&a);
    btset_int_it e = btset_int_begin(&a);
    btset_int_it_advance(&e, 2);
    btset_int_it_set_end(&r2, &e);
    btset_int_generate_range(&r2, gen); // start, start+1 replaced by 30, 31
    assert(a.size == 4 && *btset_int_front(&a) == 10 && *btset_int_back(&a) == 31);
    btset_int_free(&a);
    return 0;
}
