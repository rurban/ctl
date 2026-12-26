#include <assert.h>
#include <stdlib.h>
#include <ctl/bvector.h>

#define MAXN 400

static int is_true(bool b)
{
    return b;
}

static void check(bvec *v, const bool *ref, size_t n)
{
    assert(bvec_size(v) == n);
    assert(bvec_capacity(v) >= n);
    for (size_t i = 0; i < n; i++)
        assert(bvec_at(v, i) == ref[i]);
}

int main(void)
{
    bvec v = bvec_init();
    assert(bvec_max_size(&v) >= SIZE_MAX / 2);
    assert(bvec_max_size(&v) % 64 == 0);
    bvec_reserve(&v, 100);
    assert(bvec_capacity(&v) == 128 && bvec_size(&v) == 0);
    bvec_reserve(&v, 10); // never shrinks
    assert(bvec_capacity(&v) == 128);
    bvec_free(&v);
    for (size_t i = 0; i < 130; i++)
        bvec_push_back(&v, i % 3 == 0);
    assert(v.size == 130);
    assert(v.capacity == 256);
    for (size_t i = 0; i < 130; i++)
        assert(bvec_at(&v, i) == (i % 3 == 0));
    bvec_set(&v, 64, true);
    assert(bvec_at(&v, 64));
    bvec_pop_back(&v);
    assert(v.size == 129);
    assert(bvec_front(&v) == true);
    assert(bvec_back(&v) == (128 % 3 == 0));

    // iterators
    size_t i = 0;
    for (bvec_it it = bvec_begin(&v); !bvec_it_done(&it); bvec_it_next(&it), i++)
    {
        assert(bvec_it_index(&it) == i);
        assert(bvec_it_ref(&it) == bvec_at(&v, i));
    }
    assert(i == v.size);
    {
        bvec_it first = bvec_begin(&v);
        bvec_it last = bvec_end(&v);
        assert(bvec_it_distance(&first, &last) == 129);
        bvec_it_advance(&first, 10);
        assert(bvec_it_index(&first) == 10);
        bvec_it_advance(&last, -9);
        assert(bvec_it_index(&last) == 120);
        bvec_it_range(&first, &last);
        size_t n = 0;
        for (; !bvec_it_done(&first); bvec_it_next(&first))
            n++;
        assert(n == 110);
        // out of range advances to the end
        first = bvec_it_iter(&v, 5);
        bvec_it_advance(&first, -6);
        assert(bvec_it_done(&first));
        assert(bvec_it_index(&first) == 129);
        first = bvec_it_iter(&v, 5);
        bvec_it_advance(&first, 125);
        assert(bvec_it_done(&first));
        assert(bvec_it_index(&first) == 129);
        bvec_it it = bvec_it_iter(&v, 5);
        bool b = bvec_it_ref(&it);
        bvec_it_flip(&it);
        assert(bvec_at(&v, 5) == !b);
        bvec_it_set(&it, b);
        assert(bvec_at(&v, 5) == b);
    }

    // copy, equal, swap, init_from
    bvec c = bvec_copy(&v);
    assert(bvec_equal(&c, &v));
    bvec_flip_at(&c, 100);
    assert(!bvec_equal(&c, &v));
    bvec_flip_at(&c, 100);
    assert(bvec_equal(&c, &v));
    // differs in the last, partial word only
    bvec_flip_at(&c, 128);
    assert(!bvec_equal(&c, &v));
    bvec_flip_at(&c, 128);
    assert(bvec_equal(&c, &v));
    bvec e = bvec_init_from(&v);
    assert(bvec_empty(&e));
    bvec_swap(&e, &c);
    assert(bvec_empty(&c) && bvec_equal(&e, &v));
    bvec_flip(&e);
    for (i = 0; i < v.size; i++)
        assert(bvec_at(&e, i) != bvec_at(&v, i));
    bvec_free(&e);
    bvec_free(&c);

    // assign, resize, shrink_to_fit
    bvec_assign(&v, 200, true);
    assert(v.size == 200);
    for (i = 0; i < 200; i++)
        assert(bvec_at(&v, i));
    bvec_resize(&v, 70, true);
    bvec_resize(&v, 300, false);
    assert(v.size == 300);
    for (i = 0; i < 300; i++)
        assert(bvec_at(&v, i) == (i < 70));
    bvec_resize(&v, 10, false);
    bvec_shrink_to_fit(&v);
    assert(v.capacity == 64);
    bvec_clear(&v);
    bvec_shrink_to_fit(&v);
    assert(v.capacity == 0 && v.words == NULL);

    // assign_range, insert_range, erase_if
    {
        bool a[100], r[200];
        for (i = 0; i < 100; i++)
            a[i] = (i % 7) < 3;
        bvec_assign_range(&v, a, a + 100);
        check(&v, a, 100);
        bvec_insert_range(&v, 0, a, a); // empty
        check(&v, a, 100);
        bvec_insert_range(&v, 30, a + 5, a + 95);
        for (i = 0; i < 30; i++)
            r[i] = a[i];
        for (i = 0; i < 90; i++)
            r[30 + i] = a[5 + i];
        for (i = 30; i < 100; i++)
            r[90 + i] = a[i];
        check(&v, r, 190);
        bvec_insert_range(&v, 190, a, a + 3); // at end
        r[190] = a[0], r[191] = a[1], r[192] = a[2];
        check(&v, r, 193);
        size_t trues = 0;
        for (i = 0; i < 193; i++)
            trues += r[i];
        assert(bvec_erase_if(&v, is_true) == trues);
        assert(v.size == 193 - trues);
        for (i = 0; i < v.size; i++)
            assert(!bvec_at(&v, i));
        bvec_clear(&v);
    }

    // insert, emplace, erase, emplace_back against a reference array
    bool ref[MAXN];
    size_t n = 0;
    srand(0xb17);
    for (int k = 0; k < 4000; k++)
    {
        int op = rand() % 4;
        bool val = rand() & 1;
        if (op < 2 && n < MAXN)
        {
            size_t idx = (size_t)rand() % (n + 1);
            for (size_t j = n; j > idx; j--)
                ref[j] = ref[j - 1];
            ref[idx] = val;
            n++;
            if (op)
                bvec_insert(&v, idx, val);
            else
                bvec_emplace(&v, idx, val);
        }
        else if (op == 2 && n)
        {
            size_t idx = (size_t)rand() % n;
            for (size_t j = idx; j + 1 < n; j++)
                ref[j] = ref[j + 1];
            n--;
            bvec_erase(&v, idx);
        }
        else if (n < MAXN)
        {
            ref[n++] = val;
            bvec_emplace_back(&v, val);
        }
        check(&v, ref, n);
    }
    bvec_free(&v);
}
