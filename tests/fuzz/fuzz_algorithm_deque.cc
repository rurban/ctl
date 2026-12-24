/* libFuzzer harness: ctl/algorithm.h on deque<int> and deque<hint> vs <algorithm>.
   SPDX-License-Identifier: MIT */
#include "fuzz.h"
#include "fuzz_hint.h"
#include <deque>

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include <ctl/deque.h>

#define T hint
#define INCLUDE_ALGORITHM
#include <ctl/deque.h>

#define ALGO_DEQ
#define CA deq_int
#define ET int
#define MK(v) (v)
#define VAL(p) (*(p))
#define STLC std::deque<int>
#define RUNNER run_int
#include "fuzz_algorithm.hh"

#define CA deq_hint
#define ET hint
#define MK(v) hint_mk(v)
#define VAL(q) (*(q)->p)
#define STLC std::deque<int>
#define RUNNER run_hint
#define SETUP(c) ((c)->compare = hint_compare, (c)->equal = hint_equal)
#include "fuzz_algorithm.hh"

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    if (fuzz_u8(&in) & 1)
        run_hint(&in);
    else
        run_int(&in);
    return 0;
}
