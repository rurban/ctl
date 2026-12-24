/* set: emplace, emplace_hint, find, find_node, end, first, last, verify, copy, init_from, clear, swap */
#include "verify.h"

#define USE_INTERNAL_VERIFY
#define POD
#define T int
#include "ctl/set.h"

int main(void)
{
    const int a1 = NONDET_INT(1);
    const int a2 = NONDET_INT(5);
    ASSUME(a1 >= 0 && a1 < 4 && a2 >= 4 && a2 < 8);
    set_int a = set_int_init(NULL);
    int v = a1;
    set_int_it it = set_int_emplace(&a, &v);
    assert(*it.ref == a1 && a.size == 1);
    set_int_it e = set_int_end(&a);
    assert(e.node == NULL);
    v = a2;
    it = set_int_emplace_hint(&e, &v); // hint at end, a2 > a1
    assert(*it.ref == a2 && a.size == 2);
    v = 9;
    set_int_it b = set_int_begin(&a);
    it = set_int_emplace_hint(&b, &v); // bad hint: falls back to insert
    assert(*it.ref == 9 && a.size == 3);
    set_int_verify(&a);
    assert(set_int_first(&a)->value == a1);
    assert(set_int_last(&a)->value == 9);
    assert(set_int_find_node(&a, a2)->value == a2);
    assert(set_int_find_node(&a, 8) == NULL);
    assert(*set_int_find(&a, a1).ref == a1);
    assert(set_int_find(&a, 8).node == set_int_end(&a).node);

    set_int c = set_int_copy(&a);
    assert(c.size == 3 && set_int_count(&c, a2) == 1);
    set_int d = set_int_init_from(&a);
    assert(d.size == 0 && d.compare == a.compare);
    set_int_insert(&d, 7);
    set_int_swap(&c, &d);
    assert(c.size == 1 && d.size == 3 && set_int_count(&c, 7) == 1);
    set_int_clear(&d);
    assert(d.size == 0 && d.root == NULL);
    set_int_free(&a);
    set_int_free(&c);
    set_int_free(&d);
    return 0;
}
