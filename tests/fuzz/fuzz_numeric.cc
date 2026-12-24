/* libFuzzer harness: ctl/numeric.h on vector and list (int and the non-POD
   hint) vs <numeric>.
   SPDX-License-Identifier: MIT */
#include "fuzz.h"
#include "fuzz_hint.h"
#include <list>
#include <vector>

#define POD
#define T int
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include <ctl/vector.h>

#define T hint
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include <ctl/vector.h>

#define POD
#define T int
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include <ctl/list.h>

#define T hint
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include <ctl/list.h>

#define NUM_POD
#define CA vec_int
#define ET int
#define MK(v) (v)
#define VAL(q) (*(q))
#define STLC std::vector<int>
#define RUNNER run_vec_int
#include "fuzz_numeric.hh"

#define CA vec_hint
#define ET hint
#define MK(v) hint_mk(v)
#define VAL(q) (*(q)->p)
#define STLC std::vector<int>
#define RUNNER run_vec_hint
#define SETUP(c) ((c)->compare = hint_compare, (c)->equal = hint_equal)
#include "fuzz_numeric.hh"

#define NUM_POD
#define CA list_int
#define ET int
#define MK(v) (v)
#define VAL(q) (*(q))
#define STLC std::list<int>
#define RUNNER run_list_int
#include "fuzz_numeric.hh"

#define CA list_hint
#define ET hint
#define MK(v) hint_mk(v)
#define VAL(q) (*(q)->p)
#define STLC std::list<int>
#define RUNNER run_list_hint
#define SETUP(c) ((c)->compare = hint_compare, (c)->equal = hint_equal)
#include "fuzz_numeric.hh"

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    switch (fuzz_u8(&in) & 3)
    {
    case 0:
        run_vec_int(&in);
        break;
    case 1:
        run_vec_hint(&in);
        break;
    case 2:
        run_list_int(&in);
        break;
    default:
        run_list_hint(&in);
        break;
    }
    return 0;
}
