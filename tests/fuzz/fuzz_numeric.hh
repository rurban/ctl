/* Shared body of fuzz_numeric.cc: ctl/numeric.h vs <numeric>.
   Define CA, ET, MK(v), VAL(p), STLC, RUNNER, NUM_LIST (for list), and
   NUM_POD when NULL may select the default operators.
   Values are kept at |v| <= 1000 before every step, so no step can overflow
   (64 * 1000 * 1000 at most).
   SPDX-License-Identifier: MIT */

#ifndef FUZZ_NUMERIC_ONCE
#define FUZZ_NUMERIC_ONCE
#include <algorithm>
#include <iterator>
#include <numeric>
#include <vector>

static int nop_int(int k, int a, int b)
{
    return k == 0 ? a + b : k == 1 ? a - b : k == 2 ? std::max(a, b) : a * b;
}
static int ntr_int(int a)
{
    return 2 * a - 1;
}
template <class C> static typename C::iterator nstl_at(C &c, size_t k)
{
    return std::next(c.begin(), (long)k);
}
#endif

#define IT JOIN(CA, it)
#define AF(n) JOIN(CA, n)
#define IF(n) JOIN(IT, n)
#define HF(n) JOIN(CA, JOIN(fzn, n))

static ET HF(plus)(ET *a, ET *b)
{
    return MK(VAL(a) + VAL(b));
}
static ET HF(minus)(ET *a, ET *b)
{
    return MK(VAL(a) - VAL(b));
}
static ET HF(max)(ET *a, ET *b)
{
    return MK(std::max(VAL(a), VAL(b)));
}
static ET HF(mult)(ET *a, ET *b)
{
    return MK(VAL(a) * VAL(b));
}
static ET HF(tr)(ET *a)
{
    return MK(ntr_int(VAL(a)));
}

static IT HF(at)(CA *c, size_t k)
{
    IT it = AF(begin)(c);
    IF(advance)(&it, (long)k);
    return it;
}

static IT HF(rng)(CA *c, size_t a, size_t b)
{
    IT f = HF(at)(c, a);
    IT l = HF(at)(c, b);
    IF(range)(&f, &l);
    return f;
}

static void HF(check)(CA *c, STLC &s)
{
    FUZZ_ASSERT(AF(size)(c) == s.size());
    auto si = s.begin();
    foreach (CA, c, it)
    {
        FUZZ_ASSERT(VAL(it.ref) == *si);
        ++si;
    }
}

/* the result value: compare and release it */
static void HF(res)(CA *c, ET r, int e)
{
    FUZZ_ASSERT(VAL(&r) == e);
    if (c->free)
        c->free(&r);
}

static void RUNNER(fuzz_in *in)
{
    typedef ET (*binop_t)(ET *, ET *);
    const binop_t ops[4] = {HF(plus), HF(minus), HF(max), HF(mult)};
    CA c[2] = {AF(init)(), AF(init)()};
#ifdef SETUP
    SETUP(&c[0]);
    SETUP(&c[1]);
#endif
    STLC s[2];
    while (fuzz_more(in))
    {
        unsigned op = fuzz_op(in, 16);
        int w = fuzz_u8(in) & 1;
        CA *x = &c[w], *y = &c[!w];
        STLC &sx = s[w], &sy = s[!w];
        unsigned sub = fuzz_u8(in);
        size_t nx = sx.size();
        size_t a = fuzz_index(in, nx + 1), b = fuzz_index(in, nx + 1);
        if (a > b)
            std::swap(a, b);
        int v = fuzz_int(in, 8);
        bool whole = sub & 1;
        if (whole)
            a = 0, b = nx;
        auto f1 = nstl_at(sx, a), l1 = nstl_at(sx, b);
        IT r = HF(rng)(x, a, b);
        /* operator: 0..2 (+, -, max); for POD a NULL default + */
        int k = (int)((sub >> 1) % 3);
        binop_t bop = ops[k];
#ifdef NUM_POD
        if (sub & 0x80)
            bop = NULL, k = 0;
#endif
        auto sop = [k](int p, int q) { return nop_int(k, p, q); };
        ET init = MK(v);
        switch (op)
        {
        case 0: // push_back
            if (nx < FUZZ_MAX_SIZE)
            {
                AF(push_back)(x, MK(v * 100 + (int)sub));
                sx.push_back(v * 100 + (int)sub);
            }
            break;
        case 1:
            if (nx)
            {
                AF(pop_back)(x);
                sx.pop_back();
            }
            break;
        case 2: // iota
            if (whole)
                AF(iota)(x, init);
            else
                AF(iota_range)(&r, init);
            std::iota(f1, l1, v);
            break;
        case 3:
            HF(res)(x, whole ? AF(accumulate)(x, init, bop) : AF(accumulate_range)(&r, init, bop),
                    std::accumulate(f1, l1, v, sop));
            break;
        case 4: { // reduce: commutative ops only (+, max)
            binop_t rop = k == 1 ? ops[0] : bop;
            auto srop = [k](int p, int q) { return nop_int(k == 1 ? 0 : k, p, q); };
            HF(res)(x, whole ? AF(reduce)(x, init, rop) : AF(reduce_range)(&r, init, rop),
                    std::reduce(f1, l1, v, srop));
            break;
        }
        case 5: {
            binop_t rop = k == 1 ? ops[0] : bop;
            auto srop = [k](int p, int q) { return nop_int(k == 1 ? 0 : k, p, q); };
            HF(res)(x,
                    whole ? AF(transform_reduce)(x, init, rop, HF(tr))
                          : AF(transform_reduce_range)(&r, init, rop, HF(tr)),
                    std::transform_reduce(f1, l1, v, srop, ntr_int));
            break;
        }
        case 6: { // inner_product with y, up to the shorter range
            size_t ny = sy.size();
            size_t a2 = fuzz_index(in, ny + 1);
            binop_t mop = (sub & 0x40) ? ops[2] : ops[3];
            int mk = (sub & 0x40) ? 2 : 3;
#ifdef NUM_POD
            if ((sub & 0x20) && mk == 3)
                mop = NULL;
#endif
            ET res;
            size_t n;
            if (whole)
            {
                res = AF(inner_product)(x, y, init, bop, mop);
                n = std::min(nx, ny);
                a2 = 0;
            }
            else
            {
                IT r2 = HF(at)(y, a2);
                res = AF(inner_product_range)(&r, &r2, init, bop, mop);
                n = std::min(b - a, ny - a2);
            }
            HF(res)(x, res,
                    std::inner_product(f1, nstl_at(sx, a + n), nstl_at(sy, a2), v, sop,
                                       [mk](int p, int q) { return nop_int(mk, p, q); }));
            break;
        }
        case 7: {
            binop_t dop = bop;
            int dk = k;
#ifdef NUM_POD
            if (!bop)
                dk = 1; // default -
#endif
            if (whole)
                AF(adjacent_difference)(x, dop);
            else
                AF(adjacent_difference_range)(&r, dop);
            std::adjacent_difference(f1, l1, f1, [dk](int p, int q) { return nop_int(dk, p, q); });
            break;
        }
        case 8:
            if (whole)
                AF(partial_sum)(x, bop);
            else
                AF(partial_sum_range)(&r, bop);
            std::partial_sum(f1, l1, f1, sop);
            break;
        case 9:
            if (whole)
                AF(inclusive_scan)(x, bop);
            else
                AF(inclusive_scan_range)(&r, bop);
            std::inclusive_scan(f1, l1, f1, sop);
            break;
        case 10:
            if (whole)
                AF(exclusive_scan)(x, init, bop);
            else
                AF(exclusive_scan_range)(&r, init, bop);
            std::exclusive_scan(f1, l1, f1, v, sop);
            break;
        case 11:
            if (whole)
                AF(transform_inclusive_scan)(x, bop, HF(tr));
            else
                AF(transform_inclusive_scan_range)(&r, bop, HF(tr));
            std::transform_inclusive_scan(f1, l1, f1, sop, ntr_int);
            break;
        case 12:
            if (whole)
                AF(transform_exclusive_scan)(x, init, bop, HF(tr));
            else
                AF(transform_exclusive_scan_range)(&r, init, bop, HF(tr));
            std::transform_exclusive_scan(f1, l1, f1, v, sop, ntr_int);
            break;
        case 13: // copy
            AF(free)(y);
            *y = AF(copy)(x);
            sy = sx;
            break;
        default: // modify one element
            if (nx)
            {
                IT it = HF(at)(x, a == nx ? 0 : a);
                if (x->free)
                    x->free(it.ref);
                *it.ref = MK(v * (int)sub);
                *nstl_at(sx, a == nx ? 0 : a) = v * (int)sub;
            }
            break;
        }
        if (x->free)
            x->free(&init);
        HF(check)(&c[0], s[0]);
        HF(check)(&c[1], s[1]);
        /* keep |v| <= 1000 */
        for (int i = 0; i < 2; i++)
        {
            auto si = s[i].begin();
            foreach (CA, &c[i], it)
            {
                if (*si > 1000 || *si < -1000)
                {
                    *si %= 1000;
                    if (c[i].free)
                        c[i].free(it.ref);
                    *it.ref = MK(*si);
                }
                ++si;
            }
        }
    }
    AF(free)(&c[0]);
    AF(free)(&c[1]);
}

#undef IT
#undef AF
#undef IF
#undef HF
#undef CA
#undef ET
#undef MK
#undef VAL
#undef STLC
#undef RUNNER
#undef SETUP
#undef NUM_POD
