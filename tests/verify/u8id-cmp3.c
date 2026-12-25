/* u8id: invalid identifiers are the empty string: all equal, before every
   valid one. The hash of one byte is injective. */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char x[2] = {0, 0};
    char y[2] = {0, 0};
    x[0] = NONDET_CHAR('a');
    y[0] = NONDET_CHAR('_');
    ASSUME(verify_id_alpha((unsigned char)x[0]) || x[0] == '_');
    ASSUME(verify_id_alpha((unsigned char)y[0]) || y[0] == '_');
    u8id a = u8id_init(x);
    u8id b = u8id_init(y);
    u8id bad1 = u8id_init("1");
    u8id bad2 = u8id_init("\x80");
    assert(u8id_error(&bad1) == U8ID_ERR_XID && u8id_error(&bad2) == U8ID_ERR_ENCODING);
    assert(u8id_equal(&bad1, &bad2));
    assert(u8id_key_compare(&bad1, &bad2) == 0);
    assert(u8id_hash(&bad1) == u8id_hash(&bad2));
    assert(u8id_compare(&bad1, "") == 0 && u8id_compare(&bad1, "1") < 0);
    assert(u8id_key_compare(&bad1, &a) < 0 && u8id_key_compare(&a, &bad1) > 0);
    assert(!u8id_equal(&bad1, &a));

    assert((u8id_hash(&a) == u8id_hash(&b)) == (x[0] == y[0]));
    assert(!!u8id_equal(&a, &b) == (x[0] == y[0]));
    assert(u8id_hash(&a) != u8id_hash(&bad1));
    u8id_free(&a);
    u8id_free(&b);
    u8id_free(&bad1);
    u8id_free(&bad2);
    return 0;
}
