/* u8id: a rejected append of any well-formed C string of at most 2 bytes to
   an invalid identifier keeps its error. Ill-formed: u8id-append5. */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned scripts;
    buf[0] = NONDET_CHAR('7');
    buf[1] = NONDET_CHAR('a');
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : 2;
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, n, 0, &scripts);
    ASSUME(want < 0 && want != U8ID_ERR_ENCODING);
    assert(want < 0 && want != U8ID_ERR_ENCODING);
    u8id id = u8id_init("\xCC\x8A");
    assert(u8id_error(&id) == U8ID_ERR_COMBINE);

    assert(!u8id_append(&id, buf));
    verify_id_invariants(&id);
    assert(u8id_error(&id) == U8ID_ERR_COMBINE);
    assert(verify_id_scripts() == 0);
    u8id_free(&id);
    return 0;
}
