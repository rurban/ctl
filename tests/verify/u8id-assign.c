/* u8id: assign of any identifier of at most 2 bytes replaces the old one.
   The rejected: u8id-assign-bad. */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned scripts;
    buf[0] = NONDET_CHAR((char)0xC3);
    buf[1] = NONDET_CHAR((char)0xA9); // U+00E9
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : 2;
    u8id id = u8id_init("ab");
    assert(u8id_error(&id) == U8ID_EOK);
    // Latin is remembered
    const enum u8id_errors want =
        verify_id_expect((const unsigned char *)buf, n, VERIFY_ID_LATIN, &scripts);
    ASSUME(want == U8ID_EOK);
    assert(want == U8ID_EOK);

    assert(u8id_assign(&id, buf));
    verify_id_invariants(&id);
    assert(u8id_error(&id) == U8ID_EOK);
    assert(u8id_size(&id) == n);
    assert(memcmp(u8id_c_str(&id), buf, n + 1) == 0);
    u8id_free(&id);
    return 0;
}
