/* u8id: error_str describes every error, and error, valid and normalized
   agree on each kind of result */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    const int e = NONDET_INT(-3);
    const char *s = u8id_error_str((enum u8id_errors)e);
    assert(s && s[0] != '\0');
    // "valid" or "valid, ..." exactly for the valid results
    const bool valid = s[0] == 'v' && s[1] == 'a' && s[2] == 'l' && s[3] == 'i' && s[4] == 'd';
    const bool unknown = s[0] == 'u' && s[1] == 'n' && s[2] == 'k';
    assert(unknown == (e < U8ID_ERR_CONFUS || e > U8ID_EOK_NORM_WARN_CONFUS));
    assert(valid == (e >= 0 && !unknown));
    if (e == U8ID_EOK)
        assert(s[5] == '\0');
    else if (valid)
        assert(s[5] == ',');
    if (e == U8ID_ERR_SCRIPTS)
        assert(s[0] == 's');
    assert(u8id_error_str(U8ID_ERR_XID) != u8id_error_str(U8ID_ERR_ENCODING));

    // one identifier of each kind
    u8id ok = u8id_init("_a1");
    u8id norm = u8id_init("A\xCC\x8A");
    u8id xid = u8id_init("1a");
    u8id xid2 = u8id_init("a b");
    u8id enc = u8id_init("a\x80");
    u8id empty = u8id_init("");
    u8id comb = u8id_init("_\xCC\x8A");
    u8id scr = u8id_init("p\xD0\xB0");
    verify_id_invariants(&ok);
    verify_id_invariants(&norm);
    verify_id_invariants(&xid);
    verify_id_invariants(&xid2);
    verify_id_invariants(&enc);
    verify_id_invariants(&empty);
    verify_id_invariants(&comb);
    verify_id_invariants(&scr);
    assert(u8id_valid(&ok) && u8id_error(&ok) == U8ID_EOK && !u8id_normalized(&ok));
    assert(u8id_valid(&norm) && u8id_error(&norm) == U8ID_EOK_NORM && u8id_normalized(&norm));
    assert(!u8id_valid(&xid) && u8id_error(&xid) == U8ID_ERR_XID);
    assert(!u8id_valid(&xid2) && u8id_error(&xid2) == U8ID_ERR_XID);
    assert(!u8id_valid(&enc) && u8id_error(&enc) == U8ID_ERR_ENCODING);
    assert(!u8id_valid(&empty) && u8id_error(&empty) == U8ID_ERR_ENCODING);
    assert(!u8id_valid(&comb) && u8id_error(&comb) == U8ID_ERR_COMBINE);
    assert(!u8id_valid(&scr) && u8id_error(&scr) == U8ID_ERR_SCRIPTS);
    assert(u8id_error_str(u8id_error(&scr))[0] == 's');
    u8id_free(&ok);
    u8id_free(&norm);
    u8id_free(&xid);
    u8id_free(&xid2);
    u8id_free(&enc);
    u8id_free(&empty);
    u8id_free(&comb);
    u8id_free(&scr);
    return 0;
}
