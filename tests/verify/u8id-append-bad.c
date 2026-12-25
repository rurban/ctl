/* u8id: a rejected append of any C string of at most 2 bytes to "A" changes
   nothing */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    unsigned char cat[4] = {'A', 0, 0, 0};
    unsigned scripts;
    cat[1] = (unsigned char)NONDET_CHAR((char)0xD0);
    cat[2] = (unsigned char)NONDET_CHAR((char)0xB0); // U+0430 after Latin
    const size_t n = cat[1] == 0 ? 0 : cat[2] == 0 ? 1 : 2;
    u8id id = u8id_init("A");
    const char8_t *const data = u8id_data(&id);
    assert(u8id_error(&id) == U8ID_EOK);
    const enum u8id_errors want = verify_id_expect(cat, 1 + n, VERIFY_ID_LATIN, &scripts);
    ASSUME(want < 0);
    assert(want < 0);
    assert(n != 0); // nothing appended is no change, but accepted

    assert(!u8id_append(&id, (const char *)cat + 1));
    verify_id_invariants(&id);
    assert(u8id_error(&id) == U8ID_EOK);
    assert(u8id_data(&id) == data && u8id_size(&id) == 1);
    assert(data[0] == 'A');
    assert(verify_id_scripts() == VERIFY_ID_LATIN);
    u8id_free(&id);
    return 0;
}
