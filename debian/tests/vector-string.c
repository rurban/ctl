#include <stdio.h>
#define POD
#define T int
#include <ctl/vector.h>
#include <ctl/string.h>
int main(void)
{
    vec_int v = vec_int_init();
    for (int i = 0; i < 100; i++)
        vec_int_push_back(&v, i);
    int ok = v.size == 100 && *vec_int_at(&v, 42) == 42;
    vec_int_free(&v);
    str s = str_init("hello");
    str_append(&s, " world");
    ok = ok && str_size(&s) == 11;
    str_free(&s);
    return !ok;
}
