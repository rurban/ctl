/* u8id: append of any identifier of at most 2 bytes to an invalid one is as
   assign. The rejected: u8id-append4. */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned scripts;
    buf[0] = NONDET_CHAR('_');
    buf[1] = NONDET_CHAR('7');
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : 2;
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, n, 0, &scripts);
    ASSUME(want == U8ID_EOK);
    assert(want == U8ID_EOK);
    u8id id = u8id_init("1");
    assert(u8id_error(&id) == U8ID_ERR_XID);

    assert(u8id_append(&id, buf));
    verify_id_invariants(&id);
    assert(u8id_error(&id) == U8ID_EOK);
    assert(u8id_size(&id) == n);
    assert(memcmp(u8id_c_str(&id), buf, n + 1) == 0);
    assert(verify_id_scripts() == scripts);
    u8id_free(&id);
    return 0;
}
