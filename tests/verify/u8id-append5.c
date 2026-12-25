/* u8id: append of any ill-formed or empty C string of at most 2 bytes to an
   invalid identifier keeps its error: nothing appended is no identifier */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned scripts;
    buf[0] = NONDET_CHAR(0);
    buf[1] = NONDET_CHAR(0);
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : 2;
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, n, 0, &scripts);
    ASSUME(want == U8ID_ERR_ENCODING);
    assert(want == U8ID_ERR_ENCODING);
    u8id id = u8id_init("1");
    assert(u8id_error(&id) == U8ID_ERR_XID);
    const unsigned checks = verify_id_checks;

    assert(!u8id_append(&id, buf));
    verify_id_invariants(&id);
    assert(u8id_error(&id) == U8ID_ERR_XID);
    assert(verify_id_checks == checks);
    u8id_free(&id);
    return 0;
}
