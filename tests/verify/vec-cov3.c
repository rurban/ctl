/* vector: insert_index, insert_count, insert_range, insert_generic, erase_range,
   remove_if, move_range */
#include "verify.h"

#define POD
#define T int
#include "ctl/vector.h"

static int is_neg(int *v)
{
    return *v < 0;
}

int main(void)
{
    const int x = NONDET_INT(3);
    const int y = NONDET_INT(-2);
    ASSUME(x > -8 && x < 8 && y > -8 && y < 8);
    vec_int a = vec_int_init();
    vec_int_push_back(&a, x);
    vec_int_insert_index(&a, 0, y); // y x
    assert(a.size == 2 && a.vector[0] == y && a.vector[1] == x);
    vec_int_it p = vec_int_begin(&a);
    vec_int_it_advance(&p, 1);
    vec_int_insert_count(&p, 2, 7); // y 7 7 x
    assert(a.size == 4 && a.vector[0] == y && a.vector[1] == 7 && a.vector[2] == 7 && a.vector[3] == x);

    vec_int b = vec_int_init();
    vec_int_push_back(&b, 1);
    vec_int_it pb = vec_int_begin(&b);
    vec_int_it ra = vec_int_begin(&a);
    vec_int_it_advance(&ra, 2); // 7 x
    vec_int_insert_range(&pb, &ra); // 7 x 1
    assert(b.size == 3 && b.vector[0] == 7 && b.vector[1] == x && b.vector[2] == 1);
    pb = vec_int_end(&b);
    vec_int_it r2 = vec_int_begin(&a);
    vec_int_it e1 = vec_int_begin(&a);
    vec_int_it_advance(&e1, 1);
    vec_int_it_set_end(&r2, &e1); // y
    vec_int_insert_generic(&pb, &r2); // 7 x 1 y
    assert(b.size == 4 && b.vector[3] == y);

    // erase [1,3) of a: y x
    vec_int_it er = vec_int_begin(&a);
    vec_int_it_advance(&er, 1);
    vec_int_it e3 = vec_int_begin(&a);
    vec_int_it_advance(&e3, 3);
    vec_int_it_set_end(&er, &e3);
    vec_int_erase_range(&er);
    assert(a.size == 2 && a.vector[0] == y && a.vector[1] == x);

    size_t n = vec_int_remove_if(&b, is_neg);
    assert(n == (size_t)((x < 0) + (y < 0)));
    assert(b.size == 4 - n && b.vector[0] == 7);

    // move all of a to the end of c
    vec_int c = vec_int_init();
    vec_int_it m = vec_int_begin(&a);
    vec_int_move_range(&m, &c);
    assert(a.size == 0 && c.size == 2 && c.vector[0] == y && c.vector[1] == x);
    vec_int_free(&a);
    vec_int_free(&b);
    vec_int_free(&c);
    return 0;
}
