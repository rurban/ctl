/* set: erase_node, free_node, erase_range, remove_if, erase_if, rotate_l, rotate_r, join, split */
#include "verify.h"

#define POD
#define T int
#include "ctl/set.h"

static int is_odd(int *v)
{
    return *v & 1;
}

int main(void)
{
    const int a1 = NONDET_INT(3);
    ASSUME(a1 >= 0 && a1 < 8);
    set_int a = set_int_init(NULL);
    set_int_insert(&a, 1);
    set_int_insert(&a, 2);
    set_int_insert(&a, 4);
    // root is 2 with children 1 and 4
    assert(a.root->value == 2);
    set_int_rotate_l(&a, a.root);
    assert(a.root->value == 4 && a.root->l->value == 2 && a.root->l->l->value == 1);
    set_int_rotate_r(&a, a.root);
    assert(a.root->value == 2 && a.root->l->value == 1 && a.root->r->value == 4);

    set_int l = set_int_init(NULL);
    set_int g = set_int_init(NULL);
    bool found = set_int_split(&a, a1, &l, &g);
    assert(found == (a1 == 1 || a1 == 2 || a1 == 4));
    assert(l.size + g.size + found == 3);
    assert(l.size == (size_t)((a1 > 1) + (a1 > 2) + (a1 > 4)));
    set_int j = set_int_join(&l, &g);
    assert(j.size == (size_t)(3 - found) && a.size == 3);
    set_int_free(&l);
    set_int_free(&g);
    set_int_free(&j);

    set_int_erase_node(&a, set_int_find_node(&a, 2));
    assert(a.size == 2 && !set_int_contains(&a, 2));
    set_int_node *n = (set_int_node *)malloc(sizeof(set_int_node));
    set_int_free_node(&a, n);

    set_int_insert(&a, 3);
    set_int_insert(&a, 5); // {1,3,4,5}
    assert(set_int_remove_if(&a, is_odd) == 3 && a.size == 1);
    set_int_insert(&a, 7);
    assert(set_int_erase_if(&a, is_odd) == 1 && a.size == 1);
    set_int_insert(&a, 6);
    set_int_insert(&a, 8); // {4,6,8}
    set_int_it r = set_int_begin(&a);
    r.end = set_int_find_node(&a, 8);
    set_int_erase_range(&r);
    assert(a.size == 1 && set_int_contains(&a, 8));
    set_int_free(&a);
    return 0;
}
