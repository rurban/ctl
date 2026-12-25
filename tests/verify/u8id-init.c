/* u8id: init_n of any 3 bytes which are an identifier stores them, or their
   NFC form. The others: u8id-init-bad. */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3];
    unsigned scripts;
    buf[0] = NONDET_CHAR('A');
    buf[1] = NONDET_CHAR((char)0xCC);
    buf[2] = NONDET_CHAR((char)0x8A);
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, 3, 0, &scripts);
    ASSUME(want >= 0);
    assert(want >= 0);
    u8id id = u8id_init_n(buf, 3);
    verify_id_invariants(&id);
    assert(u8id_valid(&id));
    assert(u8id_error(&id) == want);
    assert(u8id_normalized(&id) == (want == U8ID_EOK_NORM));
    if (want == U8ID_EOK) // stored as is
    {
        assert(u8id_size(&id) == 3);
        assert(memcmp(u8id_data(&id), buf, 3) == 0);
    }
    else // 'A' U+030A as U+00C5
    {
        assert(u8id_size(&id) == 2);
        assert(u8id_data(&id)[0] == 0xC3 && u8id_data(&id)[1] == 0x85);
    }
    // its scripts are remembered
    assert(verify_id_scripts() == scripts);
    // the backend was initialized once: profile 4, NFC, TR39 Allowed
    assert(verify_id_inits == 1 && verify_id_checks == 1);
    assert(verify_id_profile == U8ID_PROFILE_4);
    assert(verify_id_norm == U8ID_NFC);
    assert(verify_id_options == U8ID_TR31_ALLOWED);
    u8id_free(&id);
    assert(id.str.vector == NULL && id.str.size == 0);
    assert(!u8id_valid(&id) && u8id_error(&id) == U8ID_ERR_ENCODING);
    return 0;
}
