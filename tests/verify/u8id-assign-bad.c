/* u8id: a rejected assign of any well-formed C string of at most 2 bytes
   changes nothing, also not the error. Ill-formed: u8id-assign-bad2. */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned scripts;
    buf[0] = NONDET_CHAR((char)0xD0);
    buf[1] = NONDET_CHAR((char)0xB0); // U+0430 after Latin
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : 2;
    u8id id = u8id_init("ab");
    const char8_t *const data = u8id_data(&id);
    assert(u8id_error(&id) == U8ID_EOK);
    const enum u8id_errors want =
        verify_id_expect((const unsigned char *)buf, n, VERIFY_ID_LATIN, &scripts);
    ASSUME(want < 0 && want != U8ID_ERR_ENCODING);
    assert(want < 0 && want != U8ID_ERR_ENCODING);

    assert(!u8id_assign(&id, buf));
    verify_id_invariants(&id);
    assert(u8id_error(&id) == U8ID_EOK);
    assert(u8id_data(&id) == data && u8id_size(&id) == 2);
    assert(data[0] == 'a' && data[1] == 'b');
    // the context too
    assert(verify_id_scripts() == VERIFY_ID_LATIN);
    u8id_free(&id);
    return 0;
}
