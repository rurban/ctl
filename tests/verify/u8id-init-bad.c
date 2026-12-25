/* u8id: init_n of any 3 bytes which are no identifier is empty, with the
   reason. Ill-formed bytes and a NUL are not repaired. */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3];
    unsigned scripts;
    buf[0] = NONDET_CHAR('a');
    buf[1] = NONDET_CHAR(0);
    buf[2] = NONDET_CHAR('b');
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, 3, 0, &scripts);
    ASSUME(want < 0);
    assert(want < 0);
    u8id id = u8id_init_n(buf, 3);
    verify_id_invariants(&id);
    assert(!u8id_valid(&id));
    assert(u8id_error(&id) == want);
    assert(!u8id_normalized(&id));
    assert(u8id_empty(&id) && u8id_size(&id) == 0);
    assert(u8id_c_str(&id)[0] == '\0');
    // ill-formed input never reaches the backend, and a NUL is ill-formed
    if (!verify_wellformed((const unsigned char *)buf, 3))
        assert(u8id_error(&id) == U8ID_ERR_ENCODING && verify_id_checks == 0);
    if (!buf[0] || !buf[1] || !buf[2])
        assert(u8id_error(&id) == U8ID_ERR_ENCODING);
    // nothing is remembered
    assert(verify_id_scripts() == 0);
    u8id_free(&id);
    assert(id.str.vector == NULL);
    return 0;
}
