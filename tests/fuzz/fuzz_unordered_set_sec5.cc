/* libFuzzer harness: ctl/unordered_set.h with CTL_USET_SECURITY_COLLCOUNTING 5,
   a tree index after collisions, vs std::unordered_set. SPDX-License-Identifier: MIT */
#define FUZZ_USET_MODE 5
#include "fuzz_unordered_set.cc"
