/* u8id: init_n of any 2 bytes with a NUL after them is ill-formed, as are
   no bytes */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    buf[0] = NONDET_CHAR('a');
    buf[1] = NONDET_CHAR('b');
    u8id a = u8id_init_n(buf, 3);
    verify_id_invariants(&a);
    assert(u8id_error(&a) == U8ID_ERR_ENCODING);
    assert(u8id_c_str(&a)[0] == '\0');
    u8id_free(&a);
    a = u8id_init_n(buf, 0);
    verify_id_invariants(&a);
    assert(u8id_error(&a) == U8ID_ERR_ENCODING);
    u8id_free(&a);
    // nothing reached the backend
    assert(verify_id_checks == 0);
    return 0;
}
