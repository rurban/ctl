/* u8id: clear makes any identifier of at most 2 bytes the empty, invalid
   one, which can be assigned again */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned scripts;
    buf[0] = NONDET_CHAR('a');
    buf[1] = NONDET_CHAR('1');
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : 2;
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, n, 0, &scripts);
    ASSUME(want == U8ID_EOK);
    assert(want == U8ID_EOK);
    u8id a = u8id_init(buf);
    assert(u8id_valid(&a));
    u8id_clear(&a);
    verify_id_invariants(&a);
    assert(u8id_empty(&a) && !u8id_valid(&a));
    assert(u8id_error(&a) == U8ID_ERR_ENCODING);
    assert(!u8id_normalized(&a));
    assert(u8id_c_str(&a)[0] == '\0');
    assert(u8id_length(&a) == 0);
    // again: no change
    u8id_clear(&a);
    verify_id_invariants(&a);
    assert(u8id_error(&a) == U8ID_ERR_ENCODING);

    // the copy of an invalid one has its error
    u8id b = u8id_copy(&a);
    verify_id_invariants(&b);
    assert(u8id_error(&b) == U8ID_ERR_ENCODING && u8id_equal(&a, &b));
    u8id_free(&b);

    assert(u8id_assign(&a, buf));
    verify_id_invariants(&a);
    assert(u8id_error(&a) == U8ID_EOK && u8id_size(&a) == n);
    u8id_free(&a);
    assert(a.str.vector == NULL && u8id_size(&a) == 0);
    assert(!u8id_valid(&a) && u8id_error(&a) == U8ID_ERR_ENCODING);
    return 0;
}
