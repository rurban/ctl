/* libFuzzer harness: ctl/hashmap.h vs std::unordered_map<int, int>, with
   the default (stanford) hash from _init() and strong and weak (key % 8)
   hashes via _init_with(). SPDX-License-Identifier: MIT */
#include "fuzz.h"

#include <algorithm>
#include <unordered_map>
#include <vector>

#define POD
#define TK int
#define T int
#include <ctl/hashmap.h>

#define FZ_A hmap_int_int
#define FZ_INIT(h, e) ((h) ? hmap_int_int_init_with((h), (e)) : hmap_int_int_init())
#define FZ_RUN fuzz_hmap
#include "fuzz_oamap_driver.h"

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    fuzz_hmap(&in);
    return 0;
}
