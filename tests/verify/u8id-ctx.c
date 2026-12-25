/* u8id: each context remembers its scripts; unknown contexts are refused */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    const bool cyrillic = NONDET_BOOL(true);
    const u8id_ctx_t unknown = NONDET_UINT(7);
    ASSUME(unknown > 2);
    const char *const first = cyrillic ? "\xD0\xB0" : "\xC3\xA9";
    const char *const other = cyrillic ? "\xC3\xA9" : "\xD0\xB0";

    // the default context
    assert(u8id_check(first) == U8ID_EOK);
    assert(u8id_check(other) == U8ID_ERR_SCRIPTS);
    assert(u8id_check(first) == U8ID_EOK);

    // a fresh one, which is now the current
    const u8id_ctx_t c1 = u8id_new_ctx();
    assert(c1 == 1);
    assert(u8id_check(other) == U8ID_EOK);
    assert(u8id_check(first) == U8ID_ERR_SCRIPTS);
    const u8id_ctx_t c2 = u8id_new_ctx();
    assert(c2 == 2);
    assert(u8id_check("_9") == U8ID_EOK);
    assert(u8id_check(first) == U8ID_EOK);

    // back: still remembered
    assert(u8id_set_ctx(0));
    assert(u8id_check(other) == U8ID_ERR_SCRIPTS);
    assert(u8id_set_ctx(c1));
    assert(u8id_check(first) == U8ID_ERR_SCRIPTS);

    // no such context: refused, and the current one stays
    assert(!u8id_set_ctx(unknown));
    assert(!u8id_free_ctx(unknown));
    assert(u8id_check(first) == U8ID_ERR_SCRIPTS);
    assert(u8id_check(other) == U8ID_EOK);

    // init is in the current context too
    u8id bad = u8id_init(first);
    u8id good = u8id_init(other);
    verify_id_invariants(&bad);
    verify_id_invariants(&good);
    assert(u8id_error(&bad) == U8ID_ERR_SCRIPTS);
    assert(u8id_valid(&good) && u8id_compare(&good, other) == 0);

    // a deleted context is unknown. The other contexts are not touched.
    assert(u8id_free_ctx(c2));
    assert(!u8id_set_ctx(c2));
    assert(!u8id_free_ctx(c2));
    assert(u8id_check(first) == U8ID_ERR_SCRIPTS);
    // the identifiers of a deleted context stay valid
    assert(u8id_free_ctx(c1));
    assert(!u8id_set_ctx(c1));
    assert(u8id_valid(&good));
    assert(u8id_set_ctx(0));
    assert(u8id_check(other) == U8ID_ERR_SCRIPTS);

    // a new context is fresh
    const u8id_ctx_t c3 = u8id_new_ctx();
    assert(c3 != 0);
    assert(u8id_check(other) == U8ID_EOK);
    assert(u8id_free_ctx(c3));
    u8id_free(&bad);
    u8id_free(&good);
    return 0;
}
