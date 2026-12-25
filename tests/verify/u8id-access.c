/* u8id: element access, iterators, size and length of any identifier of 3
   bytes */
#include "verify.h"

#include "u8id.h"

// the code point at s: the characters of the model have 1 or 2 bytes
static char32_t decode(const unsigned char *s, size_t *len)
{
    if (s[0] < 0x80)
    {
        *len = 1;
        return s[0];
    }
    *len = 2;
    return ((char32_t)(s[0] & 0x1F) << 6) | (s[1] & 0x3F);
}

int main(void)
{
    char32_t cp[3] = {0, 0, 0};
    size_t pos[4] = {0, 0, 0, 0};
    size_t length = 0;
    unsigned scripts;
    char buf[3];
    buf[0] = NONDET_CHAR('a');
    buf[1] = NONDET_CHAR((char)0xC3);
    buf[2] = NONDET_CHAR((char)0xA9); // a U+00E9
    // stored as is
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, 3, 0, &scripts);
    ASSUME(want == U8ID_EOK);
    assert(want == U8ID_EOK);
    for (size_t i = 0; i < 3; length++)
    {
        size_t len;
        pos[length] = i;
        cp[length] = decode((const unsigned char *)buf + i, &len);
        i += len;
    }
    pos[length] = 3;
    assert(length == 2 || length == 3);

    u8id id = u8id_init_n(buf, 3);
    verify_id_invariants(&id);
    assert(u8id_str(&id) == &id.str);
    assert(u8id_c_str(&id) == (const char *)id.str.vector);
    assert(u8id_data(&id) == id.str.vector);
    assert(u8id_size(&id) == 3);
    assert(u8id_length(&id) == length);
    assert(!u8id_empty(&id));
    assert(u8id_front(&id) == cp[0]);
    assert(u8id_back(&id) == cp[length - 1]);

    u8id_it it = u8id_begin(&id);
    u8id_it end = u8id_end(&id);
    assert(u8str_it_done(&end));
    assert(u8str_it_index(&end) == 3);
    // forwards
    for (size_t k = 0; k < 3; k++)
    {
        if (k < length)
        {
            assert(!u8str_it_done(&it));
            assert(u8str_it_index(&it) == pos[k]);
            assert(u8str_it_cp(&it) == cp[k]);
            assert(u8id_at(&id, pos[k]) == cp[k]);
            u8str_it_next(&it);
        }
    }
    assert(u8str_it_done(&it));
    assert(it.ref == end.ref);
    // and backwards
    for (size_t k = 3; k-- > 0;)
    {
        if (k < length)
        {
            u8str_it_prev(&end);
            assert(u8str_it_index(&end) == pos[k]);
            assert(u8str_it_cp(&end) == cp[k]);
        }
    }
    assert(end.ref == id.str.vector);
    u8id_free(&id);
    return 0;
}
