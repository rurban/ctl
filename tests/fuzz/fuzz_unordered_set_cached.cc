/* libFuzzer harness: the CTL_USET_CACHED_HASH build of ctl/unordered_set.h
   vs std::unordered_set. SPDX-License-Identifier: MIT */
#define FUZZ_USET_CACHED
#include "fuzz_unordered_set.cc"
