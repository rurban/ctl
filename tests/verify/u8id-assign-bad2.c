/* u8id: assign of any ill-formed or empty C string of at most 2 bytes
   changes nothing, and is not repaired as u8str does */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned scripts;
    buf[0] = NONDET_CHAR('a');
    buf[1] = NONDET_CHAR((char)0x80); // a stray continuation byte
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : 2;
    u8id id = u8id_init("ab");
    const char8_t *const data = u8id_data(&id);
    const unsigned checks = verify_id_checks;
    const enum u8id_errors want =
        verify_id_expect((const unsigned char *)buf, n, VERIFY_ID_LATIN, &scripts);
    ASSUME(want == U8ID_ERR_ENCODING);
    assert(want == U8ID_ERR_ENCODING);

    assert(!u8id_assign(&id, buf));
    verify_id_invariants(&id);
    assert(u8id_error(&id) == U8ID_EOK);
    assert(u8id_data(&id) == data && u8id_size(&id) == 2);
    assert(data[0] == 'a' && data[1] == 'b');
    // the backend did not see it
    assert(verify_id_checks == checks);
    u8id_free(&id);
    return 0;
}
