/* list and forward_list from C, with the default methods of a POD type.
   g++ does not instrument all the returns of an iterator. */
#include "../test.h"

#define POD
#define T int
#include <ctl/forward_list.h>

#define POD
#define T int
#include <ctl/list.h>

static slist_int slist_of(const int *v, int n)
{
    slist_int a = slist_int_init();
    while (n--)
        slist_int_push_front(&a, v[n]);
    return a;
}

static void expect_slist(slist_int *a, const int *v, size_t n)
{
    size_t i = 0;
    foreach (slist_int, a, it)
    {
        assert(i < n);
        assert(*it.ref == v[i]);
        i++;
    }
    assert(i == n);
    assert(slist_int_length(a) == n);
}

static list_int list_of(const int *v, int n)
{
    list_int a = list_int_init();
    for (int i = 0; i < n; i++)
        list_int_push_back(&a, v[i]);
    return a;
}

static void expect_list(list_int *a, const int *v, size_t n)
{
    size_t i = 0;
    assert(a->size == n);
    for (list_int_node *node = a->head; node; node = node->next)
        assert(node->value == v[i++]);
    assert(i == n);
    for (list_int_node *node = a->tail; node; node = node->prev)
        assert(node->value == v[--i]);
    assert(i == 0);
}

static void test_slist(void)
{
    const int v[] = {3, 1, 2, 2, 5};
    const int sorted[] = {1, 2, 2, 3, 5};
    const int uniq[] = {1, 2, 3, 5};
    slist_int a = slist_of(v, 5);
    expect_slist(&a, v, 5);

    // find: the head, in the middle, the tail, missing
    slist_int_it it = slist_int_find(&a, 3);
    assert(it.node == a.head);
    assert(*it.ref == 3);
    it = slist_int_find(&a, 2);
    assert(it.node == a.head->next->next);
    assert(*it.ref == 2);
    it = slist_int_find(&a, 5);
    assert(it.node == slist_int_tail(&a));
    it = slist_int_find(&a, 4);
    assert(slist_int_it_done(&it));
    assert(it.node == NULL);

    slist_int_sort(&a);
    expect_slist(&a, sorted, 5);
    slist_int_unique(&a);
    expect_slist(&a, uniq, 4);
    assert(slist_int_remove(&a, 3) == 1);
    assert(*slist_int_front(&a) == 1);
    assert(slist_int_length(&a) == 3);
    slist_int_free(&a);
    assert(slist_int_empty(&a));
}

static void test_list(void)
{
    const int v[] = {1, 1, 2, 2, 2, 3, 3};
    const int uniq[] = {1, 2, 3, 3};
    list_int a = list_of(v, 7);
    expect_list(&a, v, 7);

    // unique_range: an empty range stays
    list_int_it range = list_int_begin(&a);
    range.end = range.node;
    list_int_it it = list_int_unique_range(&range);
    assert(it.node == a.head);
    expect_list(&a, v, 7);
    // an empty range at the end
    range = list_int_end(&a);
    it = list_int_unique_range(&range);
    assert(it.node == NULL);
    expect_list(&a, v, 7);

    // all but the last
    range = list_int_begin(&a);
    range.end = a.tail;
    it = list_int_unique_range(&range);
    expect_list(&a, uniq, 4);
    assert(it.node == a.tail);

    // find: found and missing
    it = list_int_find(&a, 2);
    assert(it.node == a.head->next);
    assert(*it.ref == 2);
    it = list_int_find(&a, 4);
    assert(it.node == NULL);
    list_int_free(&a);
    assert(list_int_empty(&a));
}

int main(void)
{
    test_slist();
    test_list();
    TEST_PASS(__FILE__);
}
