/* u8id: append of the identifier itself, and of strings which are no
   identifiers alone */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    u8id a = u8id_init("a");
    // digits and marks can be appended
    assert(u8id_check("9") == U8ID_ERR_XID);
    assert(u8id_append(&a, "9"));
    assert(u8id_check("\xCC\x8A") == U8ID_ERR_COMBINE);
    assert(!u8id_append(&a, "\xCC\x8A")); // not after a digit
    assert(u8id_compare(&a, "a9") == 0 && u8id_error(&a) == U8ID_EOK);
    // itself
    assert(u8id_append(&a, u8id_c_str(&a)));
    verify_id_invariants(&a);
    assert(u8id_compare(&a, "a9a9") == 0);
    // nothing
    assert(u8id_append(&a, ""));
    // another script, ill-formed
    assert(!u8id_append(&a, "\xD0\xB0"));
    assert(!u8id_append(&a, "\xD0"));
    verify_id_invariants(&a);
    assert(u8id_size(&a) == 4 && u8id_error(&a) == U8ID_EOK);
    assert(u8id_back(&a) == '9');
    u8id_free(&a);

    // a mark is composed with the last character: U+00C5
    a = u8id_init("A");
    assert(u8id_error(&a) == U8ID_EOK);
    assert(u8id_append(&a, "\xCC\x8A"));
    verify_id_invariants(&a);
    assert(u8id_error(&a) == U8ID_EOK_NORM && u8id_normalized(&a));
    assert(u8id_size(&a) == 2 && u8id_front(&a) == 0xC5);
    assert(u8id_data(&a)[0] == 0xC3 && u8id_data(&a)[1] == 0x85);
    u8id_free(&a);
    return 0;
}
