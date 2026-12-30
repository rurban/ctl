/* libFuzzer harness: ctl/unordered_set.h with CTL_USET_SECURITY_COLLCOUNTING 1,
   a sorted vector index from the start, vs std::unordered_set. SPDX-License-Identifier: MIT */
#define FUZZ_USET_MODE 1
#include "fuzz_unordered_set.cc"
