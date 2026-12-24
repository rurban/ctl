/* libFuzzer harness: ctl/algorithm.h on vector<int> and vector<hint> vs <algorithm>.
   SPDX-License-Identifier: MIT */
#include "fuzz.h"
#include "fuzz_hint.h"
#include <vector>

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include <ctl/vector.h>

#define T hint
#define INCLUDE_ALGORITHM
#include <ctl/vector.h>

#define ALGO_VEC
#define CA vec_int
#define ET int
#define MK(v) (v)
#define VAL(p) (*(p))
#define STLC std::vector<int>
#define RUNNER run_int
#include "fuzz_algorithm.hh"

#define CA vec_hint
#define ET hint
#define MK(v) hint_mk(v)
#define VAL(q) (*(q)->p)
#define STLC std::vector<int>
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
