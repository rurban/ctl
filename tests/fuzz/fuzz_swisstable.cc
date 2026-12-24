/* libFuzzer harness: ctl/swisstable.h vs std::unordered_map<int, int>,
   strong and weak (key % 8) hashes. SPDX-License-Identifier: MIT */
#include "fuzz.h"

#include <algorithm>
#include <unordered_map>
#include <vector>

#define POD
#define TK int
#define T int
#include <ctl/swisstable.h>

#define FZ_A swiss_int_int
#define FZ_INIT(h, e) swiss_int_int_init((h) ? (h) : fz_hash, (e) ? (e) : fz_equal)
#define FZ_RUN fuzz_swiss
#include "fuzz_oamap_driver.h"

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    fuzz_swiss(&in);
    return 0;
}
