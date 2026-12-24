/* libFuzzer harness: ctl/flat_multimap.h vs std::multimap<int,int>, for a POD intint and a heap-owning key.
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
#define NOT_INTEGRAL
#define T intint
#include <ctl/flat_multimap.h>

#define T own
#include <ctl/flat_multimap.h>

#define MULTI 1
#define ISMAP 0

#define CT fmmap_intint
#define ELT intint
#define RUN run_pod
#define KEY(p) ((p)->key)
#define VAL(p) ((p)->value)
#define MAKE(k, v) intint_make(k, v)
#define BORROW(kp) intint_make(*(kp), 0)
#define INITC fmmap_intint_init(intint_less)
#define PRED intint_mod3
#define VALUED 1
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

#define CT fmmap_own
#define ELT own
#define RUN run_own
#define KEY(p) (*(p)->k)
#define VAL(p) ((p)->v)
#define MAKE(k, v) own_make(k, v)
#define BORROW(kp) own_borrow(kp)
#define INITC fmmap_own_init(own_less)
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
