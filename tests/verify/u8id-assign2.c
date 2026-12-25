/* u8id: assign makes an invalid identifier valid, normalizes, and takes a
   part of the identifier itself */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[2] = {0, 0};
    buf[0] = NONDET_CHAR('x');
    ASSUME(verify_id_alpha((unsigned char)buf[0]) || buf[0] == '_');
    u8id id = u8id_init("9");
    assert(u8id_error(&id) == U8ID_ERR_XID);
    // rejected: the error stays
    assert(!u8id_assign(&id, "a b"));
    assert(!u8id_assign(&id, "\xD0"));
    assert(u8id_error(&id) == U8ID_ERR_XID && u8id_empty(&id));
    assert(u8id_assign(&id, buf));
    verify_id_invariants(&id);
    assert(u8id_error(&id) == U8ID_EOK);
    assert(u8id_size(&id) == 1 && u8id_front(&id) == (char32_t)buf[0]);

    // the assigned identifier is normalized
    assert(u8id_assign(&id, "A\xCC\x8A"));
    verify_id_invariants(&id);
    assert(u8id_error(&id) == U8ID_EOK_NORM && u8id_normalized(&id));
    assert(u8id_size(&id) == 2);
    assert(u8id_data(&id)[0] == 0xC3 && u8id_data(&id)[1] == 0x85);
    // and the flag is of the last assign
    assert(u8id_assign(&id, "ab_"));
    assert(!u8id_normalized(&id));

    // a rejected one keeps identifier and flag
    assert(u8id_assign(&id, "A\xCC\x8A"));
    assert(!u8id_assign(&id, "1"));
    assert(u8id_error(&id) == U8ID_EOK_NORM && u8id_size(&id) == 2);
    assert(u8id_assign(&id, "ab_"));

    // its own tail
    assert(u8id_assign(&id, u8id_c_str(&id) + 1));
    verify_id_invariants(&id);
    assert(u8id_compare(&id, "b_") == 0);
    assert(!u8id_assign(&id, u8id_c_str(&id) + 2)); // ""
    assert(u8id_compare(&id, "b_") == 0);
    u8id_free(&id);
    return 0;
}
