/* inplace_vector: assign assign_range copy init_from swap remove_if erase_if */
#include "verify.h"

#define POD
#define N 4
#define T int
#include "ctl/inplace_vector.h"

static int is_neg(int *a) { return *a < 0; }

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    ASSUME(x >= 0 && x <= 8 && y >= -8 && y < 0);
    inplace_vec4_int a = inplace_vec4_int_init();
    inplace_vec4_int_assign(&a, 3, x);
    assert(a.size == 3 && a.vector[0] == x && a.vector[2] == x);
    int src[4] = {y, x + 1, y - 1, x + 2};
    inplace_vec4_int_assign_range(&a, &src[0], &src[4]);
    assert(a.size == 4 && a.vector[0] == y && a.vector[3] == x + 2);
    inplace_vec4_int_assign_range(&a, &a.vector[1], &a.vector[3]);
    assert(a.size == 2 && a.vector[0] == x + 1 && a.vector[1] == y - 1 && a.vector[2] == 0);
    inplace_vec4_int c = inplace_vec4_int_copy(&a);
    assert(c.size == 2 && c.vector[0] == x + 1 && c.vector[1] == y - 1);
    inplace_vec4_int z = inplace_vec4_int_init_from(&a);
    assert(z.size == 0 && z.compare == a.compare);
    inplace_vec4_int_push_back(&z, y);
    inplace_vec4_int_swap(&z, &c);
    assert(z.size == 2 && c.size == 1 && c.vector[0] == y);
    assert(inplace_vec4_int_remove_if(&z, is_neg) == 1);
    assert(z.size == 1 && z.vector[0] == x + 1);
    assert(inplace_vec4_int_erase_if(&a, is_neg) == 1);
    assert(a.size == 1 && a.vector[0] == x + 1);
    assert(inplace_vec4_int_erase_if(&c, is_neg) == 1 && c.size == 0);
    inplace_vec4_int_free(&a);
    inplace_vec4_int_free(&c);
    inplace_vec4_int_free(&z);
    return 0;
}
