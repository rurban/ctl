/* u8id: identifiers are compared by code points, not by canonical
   equivalence as u8str: both agree, as they are stored in NFC */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char tail[2] = {0, 0};
    tail[0] = NONDET_CHAR('x');
    ASSUME(verify_id_alpha((unsigned char)tail[0]) || (tail[0] >= '0' && tail[0] <= '9'));
    u8id a = u8id_init("\xC3\x85");  // U+00C5
    u8id b = u8id_init("A\xCC\x8A"); // 'A' U+030A
    verify_id_invariants(&a);
    verify_id_invariants(&b);
    assert(u8id_error(&a) == U8ID_EOK && u8id_error(&b) == U8ID_EOK_NORM);
    assert(!u8id_normalized(&a) && u8id_normalized(&b));
    // the same identifier
    assert(u8id_equal(&a, &b));
    assert(u8id_key_compare(&a, &b) == 0);
    assert(u8id_hash(&a) == u8id_hash(&b));
    assert(u8id_compare(&b, "\xC3\x85") == 0);
    // compare is by bytes: not with the input
    assert(u8id_compare(&b, "A\xCC\x8A") > 0);
    assert(u8id_compare(&b, "A") > 0 && u8id_compare(&b, "\xC3\x86") < 0);

    // also after the same change
    assert(u8id_append(&a, tail));
    assert(u8id_append(&b, tail));
    verify_id_invariants(&a);
    verify_id_invariants(&b);
    assert(u8id_equal(&a, &b));
    assert(u8id_hash(&a) == u8id_hash(&b));
    assert(u8id_size(&a) == 3 && u8id_length(&a) == 2);
    assert(u8id_front(&a) == 0xC5 && u8id_back(&a) == (char32_t)tail[0]);
    u8id_free(&a);
    u8id_free(&b);
    return 0;
}
