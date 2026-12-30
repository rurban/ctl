/* libFuzzer harness: ctl/swisstable.h with CTL_USET_SECURITY_COLLCOUNTING 2
   and a threshold of 4 probes, which the weak (key % 8) hash reaches all
   the time. The action only counts, so the counting paths must never change
   a result compared to std::unordered_map. SPDX-License-Identifier: MIT */
#define CTL_USET_SECURITY_COLLCOUNTING 2
#define CTL_USET_SECURITY_COLLISIONS 4
static unsigned long fz_sec_actions;
#define CTL_USET_SECURITY_ACTION fz_sec_actions++
#include "fuzz_swisstable.cc"
