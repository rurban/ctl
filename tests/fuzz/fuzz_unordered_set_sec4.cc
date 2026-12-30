/* libFuzzer harness: ctl/unordered_set.h with CTL_USET_SECURITY_COLLCOUNTING 4,
   a sorted vector index after collisions, vs std::unordered_set. SPDX-License-Identifier: MIT */
#define FUZZ_USET_MODE 4
#include "fuzz_unordered_set.cc"
