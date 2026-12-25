/* u8id: check of any C string of at most 3 bytes, in a context which
   remembers nothing, Latin or Cyrillic */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[4] = {0, 0, 0, 0};
    unsigned scripts;
    const int before = NONDET_INT(2);
    ASSUME(before >= 0 && before <= 2);
    buf[0] = NONDET_CHAR('p');
    buf[1] = NONDET_CHAR((char)0xD0);
    buf[2] = NONDET_CHAR((char)0xB0); // p U+0430: mixed in itself
    const size_t n = buf[0] == 0 ? 0 : buf[1] == 0 ? 1 : buf[2] == 0 ? 2 : 3;
    unsigned ctx = 0;
    if (before == 1)
    {
        assert(u8id_check("\xC3\xA9") == U8ID_EOK);
        ctx = VERIFY_ID_LATIN;
    }
    else if (before == 2)
    {
        assert(u8id_check("\xD0\xB0") == U8ID_EOK);
        ctx = VERIFY_ID_CYRILLIC;
    }
    const enum u8id_errors want = verify_id_expect((const unsigned char *)buf, n, ctx, &scripts);
    assert(u8id_check(buf) == want);
    // a rejected string leaves the context as it was
    assert(verify_id_scripts() == (ctx | scripts));
    // checked again it is the same
    assert(u8id_check(buf) == want);
    // without letters the context does not matter
    assert(u8id_check("_1") == U8ID_EOK);
    assert(verify_id_scripts() == (ctx | scripts));
    return 0;
}
