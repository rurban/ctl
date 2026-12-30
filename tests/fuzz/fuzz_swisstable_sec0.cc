/* libFuzzer harness: ctl/swisstable.h with CTL_USET_SECURITY_COLLCOUNTING 0,
   no collision counting, vs std::unordered_map. SPDX-License-Identifier: MIT */
#define CTL_USET_SECURITY_COLLCOUNTING 0
#include "fuzz_swisstable.cc"
