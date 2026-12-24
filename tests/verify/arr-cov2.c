/* array: copy init_from assign_range assign_generic copy_if copy_if_range transform_it copy_range */
#include "verify.h"

#define POD
#define T int
#define N 4
#include "ctl/array.h"

static int is_neg(int *a) { return *a < 0; }
static int add(int *a, int *b) { return *a + *b; }

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    ASSUME(x >= 0 && x <= 8 && y >= -8 && y < 0);
    arr4_int a = arr4_int_init();
    a.vector[0] = x; a.vector[1] = y; a.vector[2] = x + 1; a.vector[3] = y - 1;
    arr4_int c = arr4_int_copy(&a);
    for (size_t i = 0; i < 4; i++)
        assert(c.vector[i] == a.vector[i]);
    arr4_int z = arr4_int_init_from(&a);
    assert(z.compare == a.compare && z.copy == a.copy);
    for (size_t i = 0; i < 4; i++)
        assert(z.vector[i] == 0);
    arr4_int_assign_range(&c, &c.vector[1], &c.vector[3]);
    // copies [1, 3) to the front
    assert(c.vector[0] == y && c.vector[1] == x + 1 && c.vector[2] == x + 1 && c.vector[3] == y - 1);
    arr4_int_it r = arr4_int_it_iter(&a, 1);
    r.end = &a.vector[3];
    arr4_int_assign_generic(&z, &r);
    assert(z.vector[0] == y && z.vector[1] == x + 1 && z.vector[2] == 0);
    arr4_int f = arr4_int_copy_if(&a, is_neg);
    assert(f.vector[0] == 0 && f.vector[1] == y && f.vector[2] == 0 && f.vector[3] == y - 1);
    r = arr4_int_it_iter(&a, 2);
    arr4_int g = arr4_int_copy_if_range(&r, is_neg);
    assert(g.vector[1] == 0 && g.vector[2] == 0 && g.vector[3] == y - 1);
    arr4_int_it p = arr4_int_begin(&c);
    arr4_int t = arr4_int_transform_it(&a, &p, add);
    for (size_t i = 0; i < 4; i++)
        assert(t.vector[i] == a.vector[i] + c.vector[i]);
    arr4_int out = arr4_int_init();
    arr4_int_it o = arr4_int_begin(&out);
    r = arr4_int_it_iter(&a, 0);
    r.end = &a.vector[2];
    arr4_int_it res = arr4_int_copy_range(&o, &r);
    assert(arr4_int_it_distance_range(&res) == 2);
    assert(out.vector[0] == x && out.vector[1] == y && out.vector[2] == 0);
    arr4_int_free(&a); arr4_int_free(&c); arr4_int_free(&z); arr4_int_free(&f);
    arr4_int_free(&g); arr4_int_free(&t); arr4_int_free(&out);
    return 0;
}
