/* Common helpers for the bounded model checker tests in tests/verify/.
   `make verify` compiles and runs each test natively with fixed values,
   then checks it with esbmc (or cbmc) with -DVERIFY_NONDET, where the
   NONDET_* values are unconstrained except for the ASSUME()s.
   SPDX-License-Identifier: MIT */
#ifndef CTL_VERIFY_H
#define CTL_VERIFY_H

#include <assert.h>
#include <stdbool.h>

#ifdef VERIFY_NONDET
int nondet_int(void);
unsigned int nondet_uint(void);
_Bool nondet_bool(void);
char nondet_char(void);
#ifdef __CPROVER__
#define ASSUME(cond) __CPROVER_assume(cond)
#else
#define ASSUME(cond) __ESBMC_assume(cond)
#endif
#ifndef __CPROVER__
/* ESBMC 8.9 reports memory from realloc(p, n) with a NULL-valued pointer
   variable p that is later freed as "forgotten memory". Use malloc for that
   case. Upstream: https://github.com/esbmc/esbmc/issues/13181, fixed by
   https://github.com/esbmc/esbmc/pull/13194. Remove this workaround once an
   esbmc release includes that PR. */
#include <stdlib.h>
static inline void *verify_realloc(void *ptr, size_t size)
{
    return ptr ? realloc(ptr, size) : malloc(size);
}
#define realloc verify_realloc
#endif
#define NONDET_INT(fixed) nondet_int()
#define NONDET_UINT(fixed) nondet_uint()
#define NONDET_BOOL(fixed) nondet_bool()
#define NONDET_CHAR(fixed) nondet_char()
#else
#define ASSUME(cond) ((void)0)
#define NONDET_INT(fixed) (fixed)
#define NONDET_UINT(fixed) (fixed)
#define NONDET_BOOL(fixed) (fixed)
#define NONDET_CHAR(fixed) (fixed)
#endif

#endif
