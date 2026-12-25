/* u8id: compare, key_compare, equal and hash of any two identifiers of at
   most 2 bytes are by the stored bytes and consistent */
#include "verify.h"

#include "u8id.h"

static int sign(int cmp)
{
    return cmp < 0 ? -1 : cmp > 0;
}

int main(void)
{
    char x[3] = {0, 0, 0};
    char y[3] = {0, 0, 0};
    unsigned scripts;
    x[0] = NONDET_CHAR('a');
    x[1] = NONDET_CHAR('b');
    y[0] = NONDET_CHAR('a');
    y[1] = NONDET_CHAR(0);
    const size_t xn = x[0] == 0 ? 0 : x[1] == 0 ? 1 : 2;
    const size_t yn = y[0] == 0 ? 0 : y[1] == 0 ? 1 : 2;
    const enum u8id_errors wantx = verify_id_expect((const unsigned char *)x, xn, 0, &scripts);
    ASSUME(wantx == U8ID_EOK);
    assert(wantx == U8ID_EOK);
    const enum u8id_errors wanty = verify_id_expect((const unsigned char *)y, yn, 0, &scripts);
    ASSUME(wanty == U8ID_EOK);
    assert(wanty == U8ID_EOK);
    // bytes as unsigned, the shorter first: both are NUL-padded
    const unsigned char x0 = (unsigned char)x[0], x1 = (unsigned char)x[1];
    const unsigned char y0 = (unsigned char)y[0], y1 = (unsigned char)y[1];
    const int want = x0 != y0 ? (x0 < y0 ? -1 : 1) : x1 != y1 ? (x1 < y1 ? -1 : 1) : 0;

    u8id a = u8id_init(x);
    (void)u8id_new_ctx(); // any script again
    u8id b = u8id_init(y);
    assert(u8id_valid(&a) && u8id_valid(&b));
    assert(sign(u8id_key_compare(&a, &b)) == want);
    assert(sign(u8id_key_compare(&b, &a)) == -want);
    assert(u8id_key_compare(&a, &a) == 0);
    assert(!!u8id_equal(&a, &b) == (want == 0));
    assert(!!u8id_equal(&b, &a) == (want == 0));
    assert(u8id_equal(&a, &a));
    assert(sign(u8id_compare(&a, y)) == want);
    assert(sign(u8id_compare(&b, x)) == -want);
    assert(u8id_compare(&a, u8id_c_str(&a)) == 0);
    assert(u8id_compare(&a, "") > 0);
    // equal identifiers have equal hashes
    if (want == 0)
        assert(u8id_hash(&a) == u8id_hash(&b));
    u8id_free(&a);
    u8id_free(&b);
    return 0;
}
