/* u8id: append of any C string of at most 2 bytes to "A", where the whole
   is an identifier in NFC. The rejected: u8id-append-bad, composing:
   u8id-append2. */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    unsigned char cat[4] = {'A', 0, 0, 0};
    unsigned scripts;
    cat[1] = (unsigned char)NONDET_CHAR((char)0xC3);
    cat[2] = (unsigned char)NONDET_CHAR((char)0xA9); // U+00E9
    const size_t n = cat[1] == 0 ? 0 : cat[2] == 0 ? 1 : 2;
    u8id id = u8id_init("A");
    assert(u8id_error(&id) == U8ID_EOK);
    const enum u8id_errors want = verify_id_expect(cat, 1 + n, VERIFY_ID_LATIN, &scripts);
    ASSUME(want == U8ID_EOK);
    assert(want == U8ID_EOK);

    // also nothing appended
    assert(u8id_append(&id, (const char *)cat + 1));
    verify_id_invariants(&id);
    assert(u8id_error(&id) == U8ID_EOK);
    assert(u8id_size(&id) == 1 + n);
    assert(memcmp(u8id_data(&id), cat, 2 + n) == 0);
    assert(u8id_front(&id) == 'A');
    u8id_free(&id);
    return 0;
}
