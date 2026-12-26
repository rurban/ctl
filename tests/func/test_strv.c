#include <assert.h>
#include <ctl/strv.h>
int main(void)
{
    strv hello = strv_init("hello world");
    assert(strv_size(&hello) == 11);
    assert(!strv_empty(&hello));
    assert(strv_front(&hello) == 'h');
    assert(strv_back(&hello) == 'd');
    assert(strv_at(&hello, 6) == 'w');
    assert(strv_data(&hello) == hello.data && strv_data(&hello)[4] == 'o');

    strv world = strv_substr(&hello, 6, STRV_NPOS);
    assert(world.size == 5);
    strv expect_world = strv_init("world");
    assert(strv_equal(&world, &expect_world));

    strv needle = strv_init("wor");
    assert(strv_find(&hello, &needle) == 6);
    strv missing = strv_init("xyz");
    assert(strv_find(&hello, &missing) == STRV_NPOS);
    assert(strv_find(&missing, &hello) == STRV_NPOS); // needle longer than self

    strv prefix = strv_init("hello");
    assert(strv_starts_with(&hello, &prefix));
    strv suffix = strv_init("world");
    assert(strv_ends_with(&hello, &suffix));
    assert(!strv_starts_with(&hello, &suffix));

    strv a = strv_init("abc");
    strv b = strv_init("abd");
    assert(strv_compare(&a, &b) < 0);
    assert(strv_compare(&b, &a) > 0);
    assert(strv_compare(&a, &a) == 0);
    strv ab = strv_init("ab"); // a prefix sorts first
    assert(strv_compare(&ab, &a) == -1);
    assert(strv_compare(&a, &ab) == 1);

    strv empty = strv_init_n(NULL, 0);
    assert(strv_empty(&empty));
    assert(strv_find(&hello, &empty) == 0);

    // rfind
    strv o = strv_init("o");
    assert(strv_rfind(&hello, &o) == 7);
    assert(strv_rfind(&hello, &missing) == STRV_NPOS);
    assert(strv_rfind(&hello, &empty) == hello.size);
    assert(strv_rfind(&empty, &empty) == 0);
    assert(strv_rfind(&empty, &o) == STRV_NPOS);
    assert(strv_rfind(&hello, &hello) == 0);
    // find_*_of
    strv lo = strv_init("lo");
    assert(strv_find_first_of(&hello, &lo) == 2);
    assert(strv_find_last_of(&hello, &lo) == 9);
    assert(strv_find_first_of(&hello, &empty) == STRV_NPOS);
    assert(strv_find_last_of(&hello, &missing) == STRV_NPOS);
    strv hel = strv_init("hel");
    assert(strv_find_first_not_of(&hello, &hel) == 4);
    assert(strv_find_last_not_of(&hello, &hel) == 10);
    assert(strv_find_first_not_of(&hello, &empty) == 0);
    assert(strv_find_last_not_of(&hello, &empty) == hello.size - 1);
    assert(strv_find_first_not_of(&empty, &empty) == STRV_NPOS);
    assert(strv_find_last_not_of(&lo, &lo) == STRV_NPOS);
    // swap
    {
        strv x = strv_init("x"), y = strv_init("yy");
        strv_swap(&x, &y);
        assert(x.size == 2 && y.size == 1 && *x.data == 'y');
    }
    // copy
    {
        char buf[16] = {0};
        assert(strv_copy(&hello, buf, 3, 6) == 3);
        assert(memcmp(buf, "wor", 3) == 0);
        assert(strv_copy(&hello, buf, 100, 6) == 5);
        assert(memcmp(buf, "world", 5) == 0);
        assert(strv_copy(&hello, buf, 5, hello.size) == 0);
    }

    size_t sum = 0;
    for (const char *it = strv_begin(&hello); it != strv_end(&hello); it++)
        sum += (size_t)*it;
    assert(sum > 0);
    return 0;
}
