/* set: generate, generate_n, generate_range, generate_n_range, transform, transform_it, transform_range, transform_it_range */
#include "verify.h"

#define POD
#define T int
#include "ctl/set.h"

static int counter;
static int gen(void)
{
    return counter++;
}
static int dbl(int *v)
{
    return *v * 2;
}
static int add(int *a, int *b)
{
    return *a + *b;
}

int main(void)
{
    const int a1 = NONDET_INT(5);
    ASSUME(a1 >= 4 && a1 < 8);
    set_int a = set_int_init(NULL);
    set_int_insert(&a, 1);
    set_int_insert(&a, a1);
    counter = 10;
    set_int_generate(&a, gen); // {10,11}
    assert(a.size == 2 && set_int_contains(&a, 10) && set_int_contains(&a, 11));
    set_int_generate_n(&a, 1, gen); // + 12
    assert(a.size == 3 && set_int_contains(&a, 12));
    set_int_it r = set_int_begin(&a);
    set_int_generate_n_range(&r, 1, gen); // + 13
    assert(a.size == 4 && set_int_contains(&a, 13));
    set_int_clear(&a);
    set_int_insert(&a, 1);
    set_int_insert(&a, a1);
    counter = 1;
    r = set_int_begin(&a);
    set_int_generate_range(&r, gen); // 1 kept, a1 replaced by 2
    assert(a.size == 2 && set_int_contains(&a, 1) && set_int_contains(&a, 2));

    set_int t = set_int_transform(&a, dbl); // {2,4}
    assert(t.size == 2 && set_int_contains(&t, 2) && set_int_contains(&t, 4));
    set_int_it p = set_int_begin(&t);
    set_int u = set_int_transform_it(&a, &p, add); // {1+2, 2+4}
    assert(u.size == 2 && set_int_contains(&u, 3) && set_int_contains(&u, 6));
    set_int_free(&u);

    set_int o = set_int_init(NULL);
    r = set_int_begin(&a);
    set_int_transform_range(&r, set_int_begin(&o), dbl);
    assert(o.size == 2 && set_int_contains(&o, 2) && set_int_contains(&o, 4));
    set_int_clear(&o);
    r = set_int_begin(&a);
    p = set_int_begin(&t);
    set_int_transform_it_range(&r, &p, set_int_begin(&o), add);
    assert(o.size == 2 && set_int_contains(&o, 3) && set_int_contains(&o, 6));
    set_int_free(&o);
    set_int_free(&t);
    set_int_free(&a);
    return 0;
}
