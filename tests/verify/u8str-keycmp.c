/* u8str: key_compare and compare order by the NFC forms, compare_bytes by the
   stored bytes */
#include "verify.h"

#include "u8str.h"

int main(void)
{
    char buf[4] = {0x41, (char)0xCC, 0, 0};
    buf[2] = NONDET_CHAR((char)0x8A);
    ASSUME((unsigned char)buf[2] >= 0x80 && (unsigned char)buf[2] <= 0xBF);
    const bool pair = (unsigned char)buf[2] == 0x8A;
    u8str a = u8str_init("\xC3\x85"); // U+00C5
    u8str b = u8str_init(buf);

    // U+00C5 sorts after 'A'
    const int cmp = u8str_key_compare(&a, &b);
    assert(pair ? cmp == 0 : cmp > 0);
    assert(u8str_key_compare(&b, &a) == -cmp);
    assert(u8str_compare(&a, buf) == cmp);
    assert(u8str_compare(&b, "\xC3\x85") == -cmp);
    assert(u8str_compare_bytes(&a, &b) > 0);
    assert(u8str_compare_bytes(&b, &a) < 0);
    u8str_free(&a);
    u8str_free(&b);
    return 0;
}
