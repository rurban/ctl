/* flat_set: emplace, emplace_hint, insert_found, find, upper_bound, erase_it, insert_range, replace */
#include "verify.h"

#define POD
#define T int
#include "ctl/flat_set.h"

int main(void)
{
    const int a1 = NONDET_INT(3);
    ASSUME(a1 >= 1 && a1 < 8);
    fset_int s = fset_int_init(NULL);
    int v = 4;
    fset_int_it it = fset_int_emplace(&s, &v);
    assert(*it.ref == 4 && s.size == 1);
    fset_int_it e = fset_int_end(&s);
    v = 6;
    it = fset_int_emplace_hint(&e, &v); // good hint
    assert(*it.ref == 6 && s.size == 2 && s.vector[1] == 6);
    e = fset_int_end(&s);
    v = 2;
    it = fset_int_emplace_hint(&e, &v); // bad hint, falls back
    assert(*it.ref == 2 && s.size == 3 && s.vector[0] == 2);
    int found = -1;
    it = fset_int_insert_found(&s, a1, &found);
    assert(found == (a1 == 2 || a1 == 4 || a1 == 6) && *it.ref == a1);
    const size_t n = found ? 3 : 4;
    assert(s.size == n);
    assert(*fset_int_find(&s, 4).ref == 4);
    assert(fset_int_find(&s, 9).ref == fset_int_end(&s).ref);
    it = fset_int_upper_bound(&s, 4);
    assert(*it.ref == (a1 == 5 ? 5 : 6));
    it = fset_int_find(&s, 2);
    fset_int_erase_it(&it);
    assert(s.size == n - 1 && !fset_int_contains(&s, 2));

    fset_int t = fset_int_init(NULL);
    fset_int_insert(&t, 1);
    fset_int_it r = fset_int_begin(&s);
    fset_int_insert_range(&t, &r);
    assert(t.size == n - (a1 == 1) && t.vector[0] == 1);
    for (size_t i = 1; i < t.size; i++)
        assert(t.vector[i - 1] < t.vector[i]);
    fset_int_replace(&s, &t);
    assert(s.size == n - (a1 == 1) && t.size == 0 && s.vector[0] == 1);
    fset_int_free(&t);
    fset_int_free(&s);
    return 0;
}
