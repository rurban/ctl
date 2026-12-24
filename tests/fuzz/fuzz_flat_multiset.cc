/* libFuzzer harness: ctl/flat_multiset.h vs std::multiset (std::multimap<int,int> with value 0), for a POD int and a heap-owning key.
   SPDX-License-Identifier: MIT */
#include <assert.h>
#include <algorithm>
#include <iterator>
#include <map>
#include <type_traits>
#include <vector>
#include "fuzz.h"
#include "fuzz_own.h"

#define POD
#define T int
#include <ctl/flat_multiset.h>

#define T own
#include <ctl/flat_multiset.h>

#define MULTI 1
#define ISMAP 0

#define CT fmset_int
#define ELT int
#define RUN run_pod
#define KEY(p) (*(p))
#define VAL(p) 0
#define MAKE(k, v) (k)
#define BORROW(kp) (*(kp))
#define INITC fmset_int_init(NULL)
#define PRED int_mod3
#define VALUED 0
#include "flat_body.h"
#undef CT
#undef ELT
#undef RUN
#undef KEY
#undef VAL
#undef MAKE
#undef BORROW
#undef INITC
#undef PRED
#undef VALUED

#define CT fmset_own
#define ELT own
#define RUN run_own
#define KEY(p) (*(p)->k)
#define VAL(p) ((p)->v)
#define MAKE(k, v) own_make(k, v)
#define BORROW(kp) own_borrow(kp)
#define INITC fmset_own_init(own_less)
#define PRED own_mod3
#define VALUED 1
#include "flat_body.h"

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    if (fuzz_u8(&in) & 1)
        run_own(in);
    else
        run_pod(in);
    return 0;
}
