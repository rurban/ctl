// Known-answer and property tests for the hash functions in
// <ctl/bits/wyhash.h> and <ctl/bits/stanford_hash.h>.
// The expected values are the test vectors published in wyhash.h, and for the
// others the results of an independent bignum implementation.
#include "../test.h"
#include <ctl/bits/stanford_hash.h>
#include <ctl/bits/wyhash.h>

static void test_wyhash(void)
{
    // the portability test vectors from wyhash.h. They cover all length
    // classes: 0, 1-3, 4-16, 17-48 and > 48 with a tail.
    static const struct
    {
        const char *msg;
        uint64_t hash;
    } vectors[] = {
        {"", 0x42bc986dc5eec4d3ULL},
        {"a", 0x84508dc903c31551ULL},
        {"abc", 0x0bc54887cfc9ecb1ULL},
        {"message digest", 0x6e2ff3298208a67cULL},
        {"abcdefghijklmnopqrstuvwxyz", 0x9a64e42e897195b9ULL},
        {"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789", 0x9199383239c32554ULL},
        {"12345678901234567890123456789012345678901234567890123456789012345678901234567890",
         0x7c1ccf6bba30f5a5ULL},
    };
    for (size_t i = 0; i < sizeof(vectors) / sizeof(*vectors); i++)
        assert(wyhash(vectors[i].msg, strlen(vectors[i].msg), i, _wyp) == vectors[i].hash);

    // every length up to 3 rounds of the 48 byte loop: independent of the
    // alignment, and each byte and the seed matter
    unsigned char buf[160 + 8];
    for (size_t i = 0; i < sizeof(buf); i++)
        buf[i] = (unsigned char)TEST_RAND(256);
    for (size_t len = 0; len <= 150; len++)
    {
        unsigned char copy[160 + 8];
        const uint64_t h = wyhash(buf, len, 1, _wyp);
        memcpy(copy + 3, buf, len);
        assert(wyhash(copy + 3, len, 1, _wyp) == h);
        assert(wyhash(buf, len, 2, _wyp) != h);
        assert(wyhash(buf, len + 1, 1, _wyp) != h);
        if (len)
        {
            const size_t pos = (size_t)TEST_RAND(len);
            // only 3 bytes are read of the lengths 1-3: first, middle and last
            if (len > 3 || pos == 0 || pos == len >> 1 || pos == len - 1)
            {
                copy[3 + pos] ^= 0x10;
                assert(wyhash(copy + 3, len, 1, _wyp) != h);
            }
        }
    }

    assert(_wyrot(0x0123456789abcdefULL) == 0x89abcdef01234567ULL);
    assert(_wyrot(_wyrot(0xdeadbeefcafebabeULL)) == 0xdeadbeefcafebabeULL);
    const uint8_t bytes[] = {0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88};
    assert(_wyr8(bytes) == 0x8877665544332211ULL);
    assert(_wyr4(bytes) == 0x44332211ULL);
    assert(_wyr3(bytes, 1) == 0x111111ULL);
    assert(_wyr3(bytes, 2) == 0x112222ULL);
    assert(_wyr3(bytes, 3) == 0x112233ULL);
}

static void test_wyrand(void)
{
    assert(wyhash64(0, 0) == 0x60c06e5aa6716029ULL);
    assert(wyhash64(1, 2) == 0x12f633807d6dd48cULL);
    assert(wyhash64(UINT64_MAX, 0x0123456789abcdefULL) == 0x71809c82facdac83ULL);

    uint64_t seed = 42;
    assert(wyrand(&seed) == 0xae4a7cbfdda9b434ULL);
    assert(wyrand(&seed) == 0xe9cc09d33d38d9d2ULL);
    assert(wyrand(&seed) == 0xcb5756512b93433aULL);
    assert(seed == 0xe162582d6a382cb7ULL);

    // [0,1)
    assert(wy2u01(0) == 0.0);
    assert(wy2u01(1ULL << 63) == 0.5);
    assert(wy2u01(1ULL << 62) == 0.25);
    assert(wy2u01(UINT64_MAX) < 1.0);
    assert(wy2u01(UINT64_MAX) > 0.9999999);
    // the sum of three 21 bit numbers scaled to [0,2), minus 3: [-3,3)
    assert(wy2gau(0) == -3.0);
    assert(wy2gau(1ULL << 20) == -2.0);
    assert(wy2gau((1ULL << 20) | (1ULL << 41) | (1ULL << 62)) == 0.0);
    assert(wy2gau(UINT64_MAX) < 3.0);
    assert(wy2gau(UINT64_MAX) > 2.9999);
    // high word of r * k: [0,k)
    assert(wy2u0k(0, 10) == 0);
    assert(wy2u0k(1ULL << 63, 10) == 5);
    assert(wy2u0k(UINT64_MAX, 1000) == 999);
    assert(wy2u0k(0x123456789abcdef0ULL, 100) == 7);

    seed = (uint64_t)TEST_RAND(INT_MAX);
    const uint64_t k = 1 + (uint64_t)TEST_RAND(1000);
    double sum = 0.0, gsum = 0.0;
    size_t hist[8] = {0};
    const int n = 8000;
    for (int i = 0; i < n; i++)
    {
        const uint64_t r = wyrand(&seed);
        const double u = wy2u01(r);
        const double g = wy2gau(r);
        assert(u >= 0.0 && u < 1.0);
        assert(g >= -3.0 && g < 3.0);
        assert(wy2u0k(r, k) < k);
        sum += u;
        gsum += g;
        hist[wy2u0k(r, 8)]++;
    }
    // uniform: mean 1/2 with sigma 0.0032, each of the 8 bins n/8 with
    // sigma 30. gauss: mean 0 with sigma 0.011. All checked to > 10 sigma.
    assert(sum / n > 0.45 && sum / n < 0.55);
    assert(gsum / n > -0.15 && gsum / n < 0.15);
    for (int i = 0; i < 8; i++)
        assert(hist[i] > 600 && hist[i] < 1400);
}

static int popcount64(uint64_t x)
{
    int n = 0;
    for (; x; x &= x - 1)
        n++;
    return n;
}

static void test_stanford_hash(void)
{
    // MurmurHash3 fmix32 and fmix64
    assert(stanford_hash32(0) == 0);
    assert(stanford_hash32(1) == 0x514e28b7u);
    assert(stanford_hash32(42) == 0x087fcd5cu);
    assert(stanford_hash32(0xdeadbeefu) == 0x0de5c6a9u);
    assert(stanford_hash32(0xffffffffu) == 0x81f16f39u);
    assert(stanford_hash64(0) == 0);
    assert(stanford_hash64(1) == 0xb456bcfc34c2cb2cULL);
    assert(stanford_hash64(42) == 0x810879608e4259ccULL);
    assert(stanford_hash64(0xdeadbeefcafebabeULL) == 0x7082995008f0c48cULL);
    assert(stanford_hash64(UINT64_MAX) == 0x64b5720b4b825f21ULL);

    // dispatches on the size_t width
    const size_t v = (size_t)TEST_RAND(INT_MAX);
    if (sizeof(size_t) > 4)
        assert(stanford_hash(v) == (size_t)stanford_hash64(v));
    else
        assert(stanford_hash(v) == (size_t)stanford_hash32((uint32_t)v));

    // avalanche: flipping one input bit flips half of the output bits.
    // binomial, per bit position over n samples: 32-bit mean 16 with
    // sigma 0.2, 64-bit mean 32 with sigma 0.28.
    const int n = 200;
    for (int bit = 0; bit < 64; bit++)
    {
        long flips32 = 0, flips64 = 0;
        for (int i = 0; i < n; i++)
        {
            const uint64_t x = ((uint64_t)TEST_RAND(INT_MAX) << 33) ^ ((uint64_t)TEST_RAND(INT_MAX) << 16) ^
                               (uint64_t)TEST_RAND(INT_MAX);
            flips64 += popcount64(stanford_hash64(x) ^ stanford_hash64(x ^ (1ULL << bit)));
            if (bit < 32)
                flips32 += popcount64(stanford_hash32((uint32_t)x) ^ stanford_hash32((uint32_t)x ^ (1U << bit)));
        }
        assert(flips64 > 29L * n && flips64 < 35L * n);
        if (bit < 32)
            assert(flips32 > 14L * n && flips32 < 18L * n);
    }
}

int main(void)
{
    INIT_SRAND;
    (void)seed;
    test_wyhash();
    test_wyrand();
    test_stanford_hash();
    return 0;
}
