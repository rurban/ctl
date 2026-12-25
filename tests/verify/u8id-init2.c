/* u8id: init of any C string of at most 2 bytes agrees with check. With a NUL: u8id-init3. */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned scripts;
    buf[0] = NONDET_CHAR((char)0xD0);
    buf[1] = NONDET_CHAR((char)0xB0); // U+0430
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : 2;
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, n, 0, &scripts);
    assert(want != U8ID_EOK_NORM); // needs 3 bytes
    if (n == 0)
        assert(want == U8ID_ERR_ENCODING);
    assert(u8id_check(buf) == want);
    assert(verify_id_scripts() == scripts);

    // the same again: its own scripts do not conflict
    u8id a = u8id_init(buf);
    verify_id_invariants(&a);
    assert(u8id_error(&a) == want);
    assert(u8id_size(&a) == (want == U8ID_EOK ? n : 0));
    assert(!u8id_normalized(&a));
    assert(verify_id_scripts() == scripts);
    u8id_free(&a);
    return 0;
}
