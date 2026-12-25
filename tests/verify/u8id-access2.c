/* u8id: access to the empty string of an invalid identifier, and to a
   normalized one */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    unsigned scripts;
    buf[0] = NONDET_CHAR('1');
    buf[1] = NONDET_CHAR('a');
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : 2;
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, n, 0, &scripts);
    ASSUME(want < 0);
    assert(want < 0);
    u8id bad = u8id_init(buf);
    verify_id_invariants(&bad);
    assert(u8id_size(&bad) == 0 && u8id_length(&bad) == 0);
    assert(u8id_empty(&bad));
    assert(u8id_c_str(&bad)[0] == '\0' && u8id_data(&bad)[0] == 0);
    assert(u8str_size((u8str *)u8id_str(&bad)) == 0);
    // nothing to iterate
    u8id_it it = u8id_begin(&bad);
    u8id_it end = u8id_end(&bad);
    assert(u8str_it_done(&it) && u8str_it_done(&end));
    assert(it.ref == end.ref && u8str_it_index(&it) == 0);
    u8id_free(&bad);

    // 'A' U+030A is the one code point U+00C5
    u8id id = u8id_init("A\xCC\x8A");
    verify_id_invariants(&id);
    assert(u8id_size(&id) == 2 && u8id_length(&id) == 1);
    assert(u8id_front(&id) == 0xC5 && u8id_back(&id) == 0xC5 && u8id_at(&id, 0) == 0xC5);
    it = u8id_begin(&id);
    assert(!u8str_it_done(&it) && u8str_it_cp(&it) == 0xC5);
    u8str_it_next(&it);
    end = u8id_end(&id);
    assert(u8str_it_done(&it) && it.ref == end.ref);
    assert(u8str_it_index(&it) == 2);
    u8id_free(&id);
    return 0;
}
