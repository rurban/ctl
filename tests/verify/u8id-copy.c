/* u8id: the copy of any identifier of at most 2 bytes, valid or not, is
   equal and independent, and not checked again */
#include "verify.h"

#include "u8id.h"

int main(void)
{
    char buf[3] = {0, 0, 0};
    buf[0] = NONDET_CHAR((char)0xC3);
    buf[1] = NONDET_CHAR((char)0xA9); // U+00E9
    u8id a = u8id_init(buf);
    const enum u8id_errors err = u8id_error(&a);
    const size_t size = u8id_size(&a);
    const unsigned checks = verify_id_checks;

    u8id b = u8id_copy(&a);
    verify_id_invariants(&b);
    assert(verify_id_checks == checks);
    assert(u8id_error(&b) == err && u8id_size(&b) == size);
    assert(u8id_valid(&b) == u8id_valid(&a));
    assert(u8id_data(&b) != u8id_data(&a));
    assert(u8id_equal(&a, &b));
    u8id_free(&a);
    // the copy stays
    assert(u8id_error(&b) == err && u8id_size(&b) == size);
    if (size)
        assert(u8id_data(&b)[0] == (unsigned char)buf[0]);
    u8id_free(&b);
    return 0;
}
