/* libFuzzer harness for ctl/queue.h against std::queue.
   The body below is instantiated twice via self-include: for the POD int
   and for the heap-allocated ip (int *) with copy/free, selected by the
   first input byte.
   SPDX-License-Identifier: MIT */
#ifndef FUZZ_BODY

#include <assert.h>
#include "fuzz.h"
#include <algorithm>
#include <queue>
#include <vector>

typedef int *ip;
static inline void ip_free(ip *p)
{
    free(*p);
}
static inline ip ip_mk(int v)
{
    ip q = (ip)malloc(sizeof(int));
    *q = v;
    return q;
}
static inline ip ip_copy(ip *p)
{
    return ip_mk(**p);
}
static inline int ip_val(ip *p)
{
    return **p;
}
static inline void ip_drop(ip *p)
{
    free(*p);
}
static inline int ip_less(ip *a, ip *b)
{
    return **a < **b;
}
static inline int ip_eq(ip *a, ip *b)
{
    return **a == **b;
}
static inline int int_mk(int v)
{
    return v;
}
static inline int int_val(int *p)
{
    return *p;
}
static inline void int_drop(int *p)
{
    (void)p;
}


#define POD
#define T int
#include <ctl/queue.h>

#define T ip
#include <ctl/queue.h>

#include <deque>
typedef std::queue<int> S;

#define FUZZ_BODY
#define FT int
#define FPOD 1
#include __FILE__
#undef FT
#undef FPOD
#define FT ip
#define FPOD 0
#include __FILE__
#undef FT
#undef FPOD

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    if (fuzz_u8(&in) & 1)
        run_ip(&in);
    else
        run_int(&in);
    return 0;
}

#else // FUZZ_BODY: instantiated per FT

#define FA JOIN(queue, FT)
#define M(n) JOIN(FA, n)
#define F(n) JOIN(FT, n)
#define VAL(p) F(val)(p)
#define MK(v) F(mk)(v)
#define MAXN ((size_t)FUZZ_MAX_SIZE)

// compares by draining copies of both
static void JOIN(FA, fz_check)(FA *c, const S &s)
{
    FUZZ_ASSERT(M(size)(c) == s.size());
    FUZZ_ASSERT(!!M(empty)(c) == s.empty());
    if (!s.empty())
    {
        FUZZ_ASSERT(VAL(M(front)(c)) == s.front());
        FUZZ_ASSERT(VAL(M(back)(c)) == s.back());
    }
    FA d = M(copy)(c);
    S t = s;
    FUZZ_ASSERT(M(equal)(&d, c));
    while (!t.empty())
    {
        FUZZ_ASSERT(!M(empty)(&d) && VAL(M(front)(&d)) == t.front());
        M(pop)(&d);
        t.pop();
    }
    FUZZ_ASSERT(M(empty)(&d));
    M(free)(&d);
}

static void JOIN(FA, fz_setcmp)(FA *c)
{
#if !FPOD
    c->compare = F(less);
    c->equal = F(eq);
#else
    (void)c;
#endif
}

static void JOIN(run, FT)(fuzz_in *in)
{
    FA a = M(init)();
    FA b = M(init)();
    JOIN(FA, fz_setcmp)(&a);
    JOIN(FA, fz_setcmp)(&b);
    S sa, sb;
    while (fuzz_more(in))
    {
        const unsigned op = fuzz_op(in, 7);
        int v = fuzz_int(in, 8);
        switch (op)
        {
        case 0:
        case 1:
            if (sa.size() < MAXN)
            {
                M(push)(&a, MK(v));
                sa.push(v);
            }
            break;
        case 2:
            if (sa.size() < MAXN)
            {
                FT t = MK(v); // ownership moves into the container
                M(emplace)(&a, &t);
                sa.push(v);
            }
            break;
        case 3:
            if (!sa.empty())
            {
                M(pop)(&a);
                sa.pop();
            }
            break;
        case 4:
            M(swap)(&a, &b);
            std::swap(sa, sb);
            break;
        case 5:
            FUZZ_ASSERT(!!M(equal)(&a, &b) == (sa == sb));
            FUZZ_ASSERT(M(max_size)() > MAXN);
            if (v & 1)
            {
                // b becomes a copy of a
                M(free)(&b);
                b = M(copy)(&a);
                sb = sa;
            }
            break;
        case 6:
            if (sb.size() < MAXN)
            {
                M(push)(&b, MK(v));
                sb.push(v);
            }
            break;
        }
        JOIN(FA, fz_check)(&a, sa);
        JOIN(FA, fz_check)(&b, sb);
    }
    M(free)(&a);
    M(free)(&b);
}

#undef FA
#undef M
#undef F
#undef VAL
#undef MK
#undef MAXN

#endif // FUZZ_BODY
