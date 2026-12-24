/* libFuzzer harness: ctl/hive.h vs a model of live elements by stable
   address plus the LIFO stack of erased slots, for a POD int and a
   heap-owning key.
   SPDX-License-Identifier: MIT */
#include <assert.h>
#include <algorithm>
#include <map>
#include <utility>
#include <vector>
#include "fuzz.h"
#include "fuzz_own.h"

/* small blocks, so the fuzzer reaches multi-block layouts quickly */
#define CTL_HIVE_BLOCK 4

#define POD
#define T int
#include <ctl/hive.h>

#define T own
#include <ctl/hive.h>

static hive_own hive_own_make(void)
{
    hive_own h = hive_own_init();
    h.compare = own_less;
    h.equal = own_key_equal;
    return h;
}

#define CT hive_int
#define ELT int
#define RUN run_int
#define KEY(p) (*(p))
#define VAL(p) 0
#define MAKE(k, v) (k)
#define BORROW(kp) (*(kp))
#define INITC hive_int_init()
#define PRED int_mod3
#define VALUED 0
#define KEYONLY 0
#include "hive_body.h"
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
#undef KEYONLY

#define CT hive_own
#define ELT own
#define RUN run_own
#define KEY(p) (*(p)->k)
#define VAL(p) ((p)->v)
#define MAKE(k, v) own_make(k, v)
#define BORROW(kp) own_borrow(kp)
#define INITC hive_own_make()
#define PRED own_mod3
#define VALUED 1
#define KEYONLY 1
#include "hive_body.h"

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    if (fuzz_u8(&in) & 1)
        run_own(in);
    else
        run_int(in);
    return 0;
}
