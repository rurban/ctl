/* u8id: the medials ' - . : and U+00B7 are valid between two other
   characters only: <Start> <Continue>* (<Medial> <Continue>+)* */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    static const char medials[4] = {'\'', '-', '.', ':'};
    char buf[6] = {'a', 0, 'b', 0, 'c', 0};
    const int i = NONDET_INT(1), j = NONDET_INT(3);
    ASSUME(i >= 0 && i < 4 && j >= 0 && j < 4);
    buf[1] = medials[i];
    buf[3] = medials[j];
    // a:b:c
    u8id a = u8id_init(buf);
    verify_id_invariants(&a);
    assert(u8id_valid(&a) && u8id_error(&a) == U8ID_EOK && !u8id_normalized(&a));
    assert(u8id_size(&a) == 5 && u8id_compare(&a, buf) == 0); // stored as given
    assert(u8id_at(&a, 1) == (char32_t)medials[i]);
    assert(verify_id_scripts() == VERIFY_ID_LATIN);
    // at the end
    buf[4] = 0;
    assert(u8id_check(buf) == U8ID_ERR_XID); // a:b:
    assert(!u8id_append(&a, &buf[3]));
    assert(u8id_size(&a) == 5);
    assert(u8id_append(&a, "-d") && u8id_size(&a) == 7); // a:b:c-d
    // two in a row
    buf[2] = medials[j];
    buf[3] = 'b';
    assert(u8id_check(buf) == U8ID_ERR_XID); // a::b
    // at the start
    assert(u8id_check(&buf[1]) == U8ID_ERR_XID); // ::b
    assert(u8id_check(&buf[2]) == U8ID_ERR_XID); // :b
    buf[1] = 0;
    assert(u8id_check(&buf[2]) == U8ID_ERR_XID && u8id_check(buf) == U8ID_EOK);
    // U+00B7
    assert(u8id_check("a\xC2\xB7" "1") == U8ID_EOK);
    assert(u8id_check("\xC2\xB7" "a") == U8ID_ERR_XID);
    assert(u8id_check("a\xC2\xB7") == U8ID_ERR_XID);
    assert(u8id_check("a\xC2\xB7-b") == U8ID_ERR_XID);
    // the medials do not take part in the normalization
    assert(u8id_assign(&a, "A\xCC\x8A-b"));
    assert(u8id_normalized(&a) && u8id_compare(&a, "\xC3\x85-b") == 0);
    verify_id_invariants(&a);
    u8id_free(&a);
    return 0;
}
