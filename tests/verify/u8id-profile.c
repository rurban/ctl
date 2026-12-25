/* u8id: set_profile of any number. A profile the backend has deletes all
   contexts, any other changes nothing. */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    const int profile = NONDET_INT(U8ID_PROFILE_C11_6);
    // the model backend has all but C11_6
    const bool has = profile >= 1 && profile <= 8 && profile != U8ID_PROFILE_C11_6;

    assert(u8id_check("\xD0\xB0") == U8ID_EOK); // Cyrillic in the default context
    const u8id_ctx_t c1 = u8id_new_ctx();
    assert(c1 == 1);
    assert(u8id_check("\xC3\xA9") == U8ID_EOK); // Latin in c1
    assert(verify_id_inits == 1 && verify_id_profile == U8ID_PROFILE_4);

    assert(u8id_set_profile(profile) == has);
    if (has)
    {
        assert(verify_id_inits == 2);
        assert(verify_id_profile == profile);
        assert(verify_id_norm == U8ID_NFC);
        assert(verify_id_options == U8ID_TR31_ALLOWED);
        // c1 is gone, and the default context forgot its Cyrillic
        assert(!u8id_set_ctx(c1));
        assert(!u8id_free_ctx(c1));
        assert(u8id_set_ctx(0));
        assert(u8id_check("\xC3\xA9") == U8ID_EOK);
        assert(u8id_check("\xD0\xB0") == U8ID_ERR_SCRIPTS);
        assert(u8id_new_ctx() == 1);
        assert(u8id_check("\xD0\xB0") == U8ID_EOK);
    }
    else
    {
        assert(verify_id_inits == 1);
        assert(verify_id_profile == U8ID_PROFILE_4);
        // still in c1, with its Latin
        assert(u8id_check("\xD0\xB0") == U8ID_ERR_SCRIPTS);
        assert(u8id_set_ctx(0));
        assert(u8id_check("\xC3\xA9") == U8ID_ERR_SCRIPTS);
        assert(u8id_set_ctx(c1));
        assert(u8id_free_ctx(c1));
    }
    // identifiers do not belong to a context or profile
    u8id id = u8id_init("_1");
    verify_id_invariants(&id);
    assert(u8id_valid(&id));
    assert(u8id_set_profile(U8ID_PROFILE_4));
    assert(!u8id_set_profile(0));
    assert(!u8id_set_profile(9));
    assert(u8id_valid(&id) && u8id_compare(&id, "_1") == 0);
    u8id_free(&id);
    return 0;
}
