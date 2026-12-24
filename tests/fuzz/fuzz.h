/* Shared helpers for the libFuzzer harnesses in tests/fuzz/.
   Each harness decodes the fuzz input into a sequence of method calls on a
   CTL container and the matching C++ STL container (or a model), and
   asserts after each step that both agree (FUZZ_ASSERT aborts, so libFuzzer
   reports the input as a crash).
   SPDX-License-Identifier: MIT */
#ifndef FUZZ_H
#define FUZZ_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

/* reads the input front to back; 0 once it is exhausted */
typedef struct
{
    const uint8_t *data;
    size_t size;
} fuzz_in;

static inline int fuzz_more(fuzz_in *in)
{
    return in->size > 0;
}

static inline uint8_t fuzz_u8(fuzz_in *in)
{
    if (!in->size)
        return 0;
    in->size--;
    return *in->data++;
}

static inline uint16_t fuzz_u16(fuzz_in *in)
{
    uint16_t v = fuzz_u8(in);
    return (uint16_t)(v | (uint16_t)fuzz_u8(in) << 8);
}

/* small signed value in [-range, range) keeps duplicates and collisions likely */
static inline int fuzz_int(fuzz_in *in, int range)
{
    return (int)(fuzz_u16(in) % (unsigned)(2 * range)) - range;
}

/* index in [0, n), 0 for n == 0 */
static inline size_t fuzz_index(fuzz_in *in, size_t n)
{
    return n ? fuzz_u16(in) % n : 0;
}

/* the operation selector */
static inline unsigned fuzz_op(fuzz_in *in, unsigned nops)
{
    return fuzz_u8(in) % nops;
}

/* upper bound on container sizes, to keep each run fast */
#ifndef FUZZ_MAX_SIZE
#define FUZZ_MAX_SIZE 64
#endif

#define FUZZ_ASSERT(cond)                                                                                              \
    do                                                                                                                 \
    {                                                                                                                  \
        if (!(cond))                                                                                                   \
        {                                                                                                              \
            fprintf(stderr, "%s:%d: mismatch: %s\n", __FILE__, __LINE__, #cond);                                       \
            abort();                                                                                                   \
        }                                                                                                              \
    } while (0)

#endif
