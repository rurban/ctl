/* u8id: swap of any identifier of at most 2 bytes with an invalid one, and
   with itself */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned scripts;
    buf[0] = NONDET_CHAR('_');
    buf[1] = NONDET_CHAR((char)0);
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : 2;
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, n, 0, &scripts);
    ASSUME(want == U8ID_EOK);
    assert(want == U8ID_EOK);
    u8id a = u8id_init(buf);
    u8id b = u8id_init("a b");
    const char8_t *const adata = u8id_data(&a);
    const char8_t *const bdata = u8id_data(&b);
    assert(u8id_error(&a) == U8ID_EOK && u8id_error(&b) == U8ID_ERR_XID);

    u8id_swap(&a, &b);
    verify_id_invariants(&a);
    verify_id_invariants(&b);
    assert(u8id_data(&a) == bdata && u8id_data(&b) == adata);
    assert(!u8id_valid(&a) && u8id_error(&a) == U8ID_ERR_XID && u8id_empty(&a));
    assert(u8id_valid(&b) && u8id_error(&b) == U8ID_EOK && u8id_size(&b) == n);
    assert(u8id_compare(&b, buf) == 0);

    u8id_swap(&b, &b);
    verify_id_invariants(&b);
    assert(u8id_data(&b) == adata && u8id_size(&b) == n);
    assert(u8id_error(&b) == U8ID_EOK);

    u8id_swap(&b, &a);
    assert(u8id_data(&a) == adata && u8id_data(&b) == bdata);
    assert(u8id_valid(&a) && !u8id_valid(&b));
    u8id_free(&a);
    u8id_free(&b);
    return 0;
}
