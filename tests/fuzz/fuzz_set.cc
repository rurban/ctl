/* libFuzzer harness for ctl/set.h against std::set.
   The input's first byte selects the element type (int, or a heap-owned
   int to exercise copy/free), 2-way or 3-way compare, and with or without
   an equal method. The rest is a sequence of method calls on two sets and
   their std::set models, compared after every step.
   This file includes itself once per element type (FUZZ_PASS).
   SPDX-License-Identifier: MIT */
#ifndef FUZZ_PASS

#include "fuzz.h"

#include <algorithm>
#include <iterator>
#include <set>
#include <vector>

#include <assert.h>

/* heap-owned int */
typedef struct
{
    int *v;
} fzint;

static inline fzint fzint_make(int x)
{
    fzint r;
    r.v = (int *)malloc(sizeof(int));
    *r.v = x;
    return r;
}
static inline void fzint_free(fzint *p)
{
    free(p->v);
    p->v = NULL;
}
static inline fzint fzint_copy(fzint *p)
{
    return fzint_make(*p->v);
}

#define USE_INTERNAL_VERIFY
#define INCLUDE_ALGORITHM
#define POD
#define T int
#include <ctl/set.h>

#define USE_INTERNAL_VERIFY
#define INCLUDE_ALGORITHM
#define T fzint
#include <ctl/set.h>

/* parameters of the callbacks, set by the ops */
static int g_pk, g_pv, g_uk, g_uv;
static unsigned g_gen;

static int pred_int(int x)
{
    switch (g_pk)
    {
    case 0:
        return x % 2 == 0;
    case 1:
        return x < 0;
    case 2:
        return x > g_pv;
    default:
        return x % 3 == 0;
    }
}
static int unop_int(int x)
{
    switch (g_uk)
    {
    case 0:
        return x + g_uv;
    case 1:
        return -x;
    case 2:
        return x / 2;
    default:
        return x % 5;
    }
}
static int binop_int(int a, int b)
{
    switch (g_uk)
    {
    case 0:
        return a + b;
    case 1:
        return a - b;
    case 2:
        return a > b ? a : b;
    default:
        return a * b % 17;
    }
}
static int gen_int(void)
{
    g_gen = g_gen * 1103515245u + 12345u;
    return (int)((g_gen >> 16) % 64) - 32;
}

typedef std::set<int> model;
typedef std::vector<int> vec;

static vec sub(const model &m, size_t i, size_t j)
{
    vec v(m.begin(), m.end());
    return vec(v.begin() + (long)i, v.begin() + (long)j);
}

#define FUZZ_PASS 1
#include "fuzz_set.cc"
#undef FUZZ_PASS
#define FUZZ_PASS 2
#include "fuzz_set.cc"
#undef FUZZ_PASS

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    unsigned mode = fuzz_u8(&in);
    if (mode & 4)
        set_fzint_fz_run(&in, mode);
    else
        set_int_fz_run(&in, mode);
    return 0;
}

#else /* FUZZ_PASS */

#if FUZZ_PASS == 1
#define CT set_int
#define TT int
#define MK(x) (x)
#define V(p) (*(p))
#define TFREE(p) ((void)0)
#else
#define CT set_fzint
#define TT fzint
#define MK(x) fzint_make(x)
#define V(p) (*(p)->v)
#define TFREE(p) fzint_free(p)
#endif
#define IT JOIN(CT, it)
#define FN(n) JOIN(CT, n)
#define FI(n) JOIN(IT, n)
#define P(n) JOIN(CT, JOIN(fz, n))

static int P(cmp2)(TT *a, TT *b)
{
    return V(a) < V(b);
}
static int P(cmp3)(TT *a, TT *b)
{
    return V(a) < V(b) ? -1 : V(a) > V(b);
}
static int P(eq)(TT *a, TT *b)
{
    return V(a) == V(b);
}
static int P(pred)(TT *p)
{
    return pred_int(V(p));
}
static TT P(unop)(TT *p)
{
    return MK(unop_int(V(p)));
}
static TT P(binop)(TT *a, TT *b)
{
    return MK(binop_int(V(a), V(b)));
}
static TT P(gen)(void)
{
    return MK(gen_int());
}

static void P(check)(CT *c, const model &m)
{
    FUZZ_ASSERT(FN(size)(c) == m.size());
    FUZZ_ASSERT(!FN(empty)(c) == !m.empty());
    FN(verify)(c);
    auto mi = m.begin();
    foreach (CT, c, it)
    {
        FUZZ_ASSERT(mi != m.end() && V(it.ref) == *mi);
        ++mi;
    }
    FUZZ_ASSERT(mi == m.end());
    if (!m.empty())
    {
        FUZZ_ASSERT(V(&FN(first)(c)->value) == *m.begin());
        FUZZ_ASSERT(V(&FN(last)(c)->value) == *m.rbegin());
    }
}

/* compares and frees a temporary result set */
static void P(check_free)(CT *c, const model &m)
{
    P(check)(c, m);
    FN(free)(c);
}

static IT P(it_at)(CT *c, size_t i)
{
    IT it = FN(begin)(c);
    for (size_t k = 0; k < i && !FI(done)(&it); k++)
        FI(next)(&it);
    return it;
}

/* [i, j) */
static IT P(range)(CT *c, size_t i, size_t j)
{
    IT first = P(it_at)(c, i);
    IT last = P(it_at)(c, j);
    FI(range)(&first, &last);
    return first;
}

/* sorted position of it in c, size for end */
static size_t P(idx)(CT *c, IT *it)
{
    size_t n = 0;
    IT b = FN(begin)(c);
    while (!FI(done)(&b) && b.node != it->node)
    {
        FI(next)(&b);
        n++;
    }
    return n;
}

static size_t P(midx)(const model &m, model::const_iterator it)
{
    return (size_t)std::distance(m.begin(), it);
}

static void P(run)(fuzz_in *in, unsigned mode)
{
    int (*cmp)(TT *, TT *) = mode & 1 ? P(cmp3) : P(cmp2);
    const bool two_way = !(mode & 1);
    CT c[2] = {FN(init)(cmp), FN(init)(cmp)};
    for (int k = 0; k < 2; k++)
#if FUZZ_PASS == 1
        if (mode & 2)
            c[k].equal = NULL; // the 2x compare paths
#else
        if (mode & 2)
            c[k].equal = P(eq);
#endif
    model m[2];

    while (fuzz_more(in))
    {
        unsigned w = fuzz_u8(in) & 1;
        CT *a = &c[w], *b = &c[w ^ 1];
        model &ma = m[w], &mb = m[w ^ 1];
        const size_t na = ma.size(), nb = mb.size();
        unsigned op = fuzz_op(in, 52);
        int x = fuzz_int(in, 40);
        size_t i = fuzz_index(in, na + 1);
        size_t j = i + fuzz_index(in, na - i + 1);
        size_t k = fuzz_index(in, nb + 1);
        size_t l = k + fuzz_index(in, nb - k + 1);
        g_pk = (int)fuzz_u8(in) % 4;
        if (getenv("FUZZ_TRACE"))
            fprintf(stderr, "op %u w %u x %d i %zu j %zu k %zu l %zu na %zu nb %zu\n", op, w, x, i, j, k, l, na, nb);
        g_pv = x;
        g_uk = g_pk;
        g_uv = (int)i - 3;
        switch (op)
        {
        case 0: // insert
        {
            if (na >= FUZZ_MAX_SIZE)
                break;
            FN(node) *node = FN(insert)(a, MK(x));
            FUZZ_ASSERT(V(&node->value) == x);
            ma.insert(x);
            break;
        }
        case 1: // insert_found
        {
            if (na >= FUZZ_MAX_SIZE)
                break;
            int found = -1;
            FN(node) *node = FN(insert_found)(a, MK(x), &found);
            FUZZ_ASSERT(V(&node->value) == x);
            FUZZ_ASSERT(found == !ma.insert(x).second);
            break;
        }
        case 2: // emplace
        {
            if (na >= FUZZ_MAX_SIZE)
                break;
            TT v = MK(x);
            IT it = FN(emplace)(a, &v);
            auto r = ma.insert(x);
            FUZZ_ASSERT(V(it.ref) == x && P(idx)(a, &it) == P(midx)(ma, r.first));
            break;
        }
        case 3: // emplace_hint at any position, right or wrong
        {
            if (na >= FUZZ_MAX_SIZE)
                break;
            TT v = MK(x);
            IT pos = P(it_at)(a, i);
            IT it = FN(emplace_hint)(&pos, &v);
            auto r = ma.insert(x);
            FUZZ_ASSERT(V(it.ref) == x && P(idx)(a, &it) == P(midx)(ma, r.first));
            break;
        }
        case 4: // erase
        {
            TT key = MK(x);
            FN(erase)(a, key);
            TFREE(&key);
            ma.erase(x);
            break;
        }
        case 5: // erase by a stored value
        {
            if (!na)
                break;
            IT it = P(it_at)(a, i % na);
            int v = V(it.ref);
            FN(erase)(a, *it.ref);
            ma.erase(v);
            break;
        }
        case 6: // erase_it
        {
            IT it = P(it_at)(a, i);
            FN(erase_it)(&it);
            if (i < na)
                ma.erase(std::next(ma.begin(), (long)i));
            break;
        }
        case 7: // erase_range
        {
            IT r = P(range)(a, i, j);
            FN(erase_range)(&r);
            ma.erase(std::next(ma.begin(), (long)i), std::next(ma.begin(), (long)j));
            break;
        }
        case 8: // extract
        {
            TT key = MK(x);
            bool found = false;
            TT v = FN(extract)(a, key, &found);
            TFREE(&key);
            FUZZ_ASSERT(found == (ma.erase(x) == 1));
            if (found)
            {
                FUZZ_ASSERT(V(&v) == x);
                TFREE(&v);
            }
            break;
        }
        case 9: // find, find_node
        {
            TT key = MK(x);
            IT it = FN(find)(a, key);
            FN(node) *node = FN(find_node)(a, key);
            TFREE(&key);
            auto r = ma.find(x);
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, r));
            FUZZ_ASSERT(it.node == node);
            if (node)
                FUZZ_ASSERT(V(it.ref) == x);
            break;
        }
        case 10: // count, contains (consume the key)
            FUZZ_ASSERT(FN(count)(a, MK(x)) == (int)ma.count(x));
            FUZZ_ASSERT(FN(contains)(a, MK(x)) == (ma.count(x) == 1));
            break;
        case 11: // clear, free
            if (x & 1)
                FN(clear)(a);
            else
                FN(free)(a);
            ma.clear();
            break;
        case 12: // swap
            FN(swap)(a, b);
            std::swap(ma, mb);
            break;
        case 13: // copy, assign by copy
        {
            CT cp = FN(copy)(a);
            FUZZ_ASSERT(FN(equal)(&cp, a));
            if (x & 1)
            {
                P(check_free)(&cp, ma);
                break;
            }
            FN(free)(b);
            *b = cp;
            mb = ma;
            break;
        }
        case 14: // equal
            FUZZ_ASSERT(FN(equal)(a, b) == (ma == mb));
            break;
        case 15: // union, join
        {
            CT u = x & 1 ? FN(union)(a, b) : FN(join)(a, b);
            model mu = ma;
            mu.insert(mb.begin(), mb.end());
            P(check_free)(&u, mu);
            break;
        }
        case 16: // intersection
        {
            CT u = FN(intersection)(a, b);
            model mu;
            std::set_intersection(ma.begin(), ma.end(), mb.begin(), mb.end(), std::inserter(mu, mu.end()));
            P(check_free)(&u, mu);
            break;
        }
        case 17: // difference
        {
            CT u = FN(difference)(a, b);
            model mu;
            std::set_difference(ma.begin(), ma.end(), mb.begin(), mb.end(), std::inserter(mu, mu.end()));
            P(check_free)(&u, mu);
            break;
        }
        case 18: // symmetric_difference
        {
            CT u = FN(symmetric_difference)(a, b);
            model mu;
            std::set_symmetric_difference(ma.begin(), ma.end(), mb.begin(), mb.end(), std::inserter(mu, mu.end()));
            P(check_free)(&u, mu);
            break;
        }
        case 19: // split into initialized, possibly non-empty sets
        {
            CT lo = FN(copy)(a), hi = FN(init)(cmp);
            FN(insert)(&hi, MK(x));
            TT key = MK(x);
            bool found = FN(split)(a, key, &lo, &hi);
            TFREE(&key);
            FUZZ_ASSERT(found == (ma.count(x) == 1));
            P(check_free)(&lo, model(ma.begin(), ma.lower_bound(x)));
            P(check_free)(&hi, model(ma.upper_bound(x), ma.end()));
            P(check)(a, ma);
            break;
        }
        case 20: // remove_if, erase_if
        {
            size_t n = x & 1 ? FN(remove_if)(a, P(pred)) : FN(erase_if)(a, P(pred));
            FUZZ_ASSERT(n == std::erase_if(ma, pred_int));
            break;
        }
        case 21: // insert_range from the other set
        {
            if (na + (l - k) > FUZZ_MAX_SIZE)
                break;
            IT r = P(range)(b, k, l);
            FN(insert_range)(a, &r);
            vec v = sub(mb, k, l);
            ma.insert(v.begin(), v.end());
            break;
        }
        case 22: // insert_generic, erase_generic
        {
            IT r = P(range)(b, k, l);
            vec v = sub(mb, k, l);
            if (x & 1)
            {
                FN(erase_generic)(a, &r);
                for (int e : v)
                    ma.erase(e);
                break;
            }
            if (na + v.size() > FUZZ_MAX_SIZE)
                break;
            FN(insert_generic)(a, &r);
            ma.insert(v.begin(), v.end());
            break;
        }
        case 23: // insert_range, insert_generic from itself: no change
        {
            IT r = P(range)(a, i, j);
            if (x & 1)
                FN(insert_range)(a, &r);
            else
                FN(insert_generic)(a, &r);
            break;
        }
        case 24: // union_range, intersection_range
        {
            IT r1 = P(range)(a, i, j);
            IT r2 = P(range)(b, k, l);
            vec v1 = sub(ma, i, j), v2 = sub(mb, k, l);
            model mu;
            CT u;
            if (x & 1)
            {
                u = FN(union_range)(&r1, &r2);
                std::set_union(v1.begin(), v1.end(), v2.begin(), v2.end(), std::inserter(mu, mu.end()));
            }
            else
            {
                u = FN(intersection_range)(&r1, &r2);
                std::set_intersection(v1.begin(), v1.end(), v2.begin(), v2.end(), std::inserter(mu, mu.end()));
            }
            P(check_free)(&u, mu);
            break;
        }
        case 25: // difference_range, symmetric_difference_range (2-way only)
        {
            if (!two_way)
                break;
            IT r1 = P(range)(a, i, j);
            IT r2 = P(range)(b, k, l);
            vec v1 = sub(ma, i, j), v2 = sub(mb, k, l);
            model mu;
            CT u;
            if (x & 1)
            {
                u = FN(difference_range)(&r1, &r2);
                std::set_difference(v1.begin(), v1.end(), v2.begin(), v2.end(), std::inserter(mu, mu.end()));
            }
            else
            {
                u = FN(symmetric_difference_range)(&r1, &r2);
                std::set_symmetric_difference(v1.begin(), v1.end(), v2.begin(), v2.end(),
                                              std::inserter(mu, mu.end()));
            }
            P(check_free)(&u, mu);
            break;
        }
        case 26: // find_range
        {
            IT r = P(range)(a, i, j);
            TT key = MK(x);
            bool found = FN(find_range)(&r, key);
            TFREE(&key);
            vec v = sub(ma, i, j);
            auto f = std::find(v.begin(), v.end(), x);
            FUZZ_ASSERT(found == (f != v.end()));
            if (found)
                FUZZ_ASSERT(V(r.ref) == x);
            else
                FUZZ_ASSERT(FI(done)(&r));
            break;
        }
        case 27: // find_first_of_range, find_first_of
        {
            IT r2 = P(range)(b, k, l);
            vec v2 = sub(mb, k, l);
            if (x & 1)
            {
                IT r1 = P(range)(a, i, j);
                bool found = FN(find_first_of_range)(&r1, &r2);
                vec v1 = sub(ma, i, j);
                auto f = std::find_first_of(v1.begin(), v1.end(), v2.begin(), v2.end());
                FUZZ_ASSERT(found == (f != v1.end()));
                if (found)
                    FUZZ_ASSERT(P(idx)(a, &r1) == i + (size_t)(f - v1.begin()));
            }
            else
            {
                IT it = FN(find_first_of)(a, &r2);
                vec v1(ma.begin(), ma.end());
                auto f = std::find_first_of(v1.begin(), v1.end(), v2.begin(), v2.end());
                FUZZ_ASSERT(P(idx)(a, &it) == (size_t)(f - v1.begin()));
            }
            break;
        }
        case 28: // generate, generate_range
        {
            unsigned seed = g_gen;
            model mn = ma;
            size_t n;
            if (x & 1)
            {
                FN(generate)(a, P(gen));
                mn.clear();
                n = na;
            }
            else
            {
                IT r = P(range)(a, i, j);
                FN(generate_range)(&r, P(gen));
                mn.erase(std::next(mn.begin(), (long)i), std::next(mn.begin(), (long)j));
                n = j - i;
            }
            g_gen = seed;
            for (size_t e = 0; e < n; e++)
                mn.insert(gen_int());
            ma = mn;
            break;
        }
        case 29: // generate_n, generate_n_range
        {
            size_t n = (size_t)(x & 7);
            if (na + n > FUZZ_MAX_SIZE)
                break;
            unsigned seed = g_gen;
            if (x & 8)
                FN(generate_n)(a, n, P(gen));
            else
            {
                IT r = P(range)(a, i, j);
                FN(generate_n_range)(&r, n, P(gen));
            }
            g_gen = seed;
            for (size_t e = 0; e < n; e++)
                ma.insert(gen_int());
            break;
        }
        case 30: // transform, transform_it
        {
            CT u;
            model mu;
            if (x & 1)
            {
                u = FN(transform)(a, P(unop));
                for (int e : ma)
                    mu.insert(unop_int(e));
            }
            else
            {
                IT pos = P(it_at)(b, k);
                u = FN(transform_it)(a, &pos, P(binop));
                auto pb = std::next(mb.begin(), (long)k);
                for (auto pa = ma.begin(); pa != ma.end() && pb != mb.end(); ++pa, ++pb)
                    mu.insert(binop_int(*pa, *pb));
            }
            P(check_free)(&u, mu);
            break;
        }
        case 31: // transform_range, transform_it_range into a third set
        {
            CT d = FN(init)(cmp);
            if (x & 2)
                FN(insert)(&d, MK(x));
            model md(d.size ? model{x} : model{});
            IT r1 = P(range)(a, i, j);
            IT dest = x & 4 ? FN(begin)(&d) : FN(end)(&d);
            vec v1 = sub(ma, i, j);
            if (x & 1)
            {
                FN(transform_range)(&r1, dest, P(unop));
                for (int e : v1)
                    md.insert(unop_int(e));
            }
            else
            {
                IT pos = P(it_at)(b, k);
                FN(transform_it_range)(&r1, &pos, dest, P(binop));
                auto pb = std::next(mb.begin(), (long)k);
                for (auto pa = v1.begin(); pa != v1.end() && pb != mb.end(); ++pa, ++pb)
                    md.insert(binop_int(*pa, *pb));
            }
            P(check_free)(&d, md);
            break;
        }
        case 32: // find_if, find_if_not, all_of, any_of, none_of, count_if
        {
            IT it = FN(find_if)(a, P(pred));
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, std::find_if(ma.begin(), ma.end(), pred_int)));
            it = FN(find_if_not)(a, P(pred));
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, std::find_if_not(ma.begin(), ma.end(), pred_int)));
            FUZZ_ASSERT(FN(all_of)(a, P(pred)) == std::all_of(ma.begin(), ma.end(), pred_int));
            FUZZ_ASSERT(FN(any_of)(a, P(pred)) == std::any_of(ma.begin(), ma.end(), pred_int));
            FUZZ_ASSERT(FN(none_of)(a, P(pred)) == std::none_of(ma.begin(), ma.end(), pred_int));
            FUZZ_ASSERT(FN(count_if)(a, P(pred)) == (size_t)std::count_if(ma.begin(), ma.end(), pred_int));
            break;
        }
        case 33: // the _range variants of 32, count_range
        {
            vec v = sub(ma, i, j);
            IT r = P(range)(a, i, j);
            IT it = FN(find_if_range)(&r, P(pred));
            size_t f = i + (size_t)(std::find_if(v.begin(), v.end(), pred_int) - v.begin());
            FUZZ_ASSERT(FI(done)(&it) ? f == j : P(idx)(a, &it) == f);
            r = P(range)(a, i, j);
            it = FN(find_if_not_range)(&r, P(pred));
            f = i + (size_t)(std::find_if_not(v.begin(), v.end(), pred_int) - v.begin());
            FUZZ_ASSERT(FI(done)(&it) ? f == j : P(idx)(a, &it) == f);
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(all_of_range)(&r, P(pred)) == std::all_of(v.begin(), v.end(), pred_int));
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(any_of_range)(&r, P(pred)) == std::any_of(v.begin(), v.end(), pred_int));
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(none_of_range)(&r, P(pred)) == std::none_of(v.begin(), v.end(), pred_int));
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(count_if_range)(&r, P(pred)) == (size_t)std::count_if(v.begin(), v.end(), pred_int));
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(count_range)(&r, MK(x)) == (size_t)std::count(v.begin(), v.end(), x));
            break;
        }
        case 34: // includes, includes_range (2-way only)
        {
            if (!two_way)
                break;
            if (x & 1)
            {
                FUZZ_ASSERT(FN(includes)(a, b) == std::includes(ma.begin(), ma.end(), mb.begin(), mb.end()));
                break;
            }
            IT r1 = P(range)(a, i, j);
            IT r2 = P(range)(b, k, l);
            vec v1 = sub(ma, i, j), v2 = sub(mb, k, l);
            FUZZ_ASSERT(FN(includes_range)(&r1, &r2) == std::includes(v1.begin(), v1.end(), v2.begin(), v2.end()));
            break;
        }
        case 35: // merge, merge_range
        {
            CT u;
            model mu;
            if (x & 1)
            {
                u = FN(merge)(a, b);
                mu = ma;
                mu.insert(mb.begin(), mb.end());
            }
            else
            {
                IT r1 = P(range)(a, i, j);
                IT r2 = P(range)(b, k, l);
                u = FN(merge_range)(&r1, &r2);
                vec v1 = sub(ma, i, j), v2 = sub(mb, k, l);
                mu.insert(v1.begin(), v1.end());
                mu.insert(v2.begin(), v2.end());
            }
            P(check_free)(&u, mu);
            break;
        }
        case 36: // copy_if, copy_if_range
        {
            CT u;
            model mu;
            if (x & 1)
            {
                u = FN(copy_if)(a, P(pred));
                std::copy_if(ma.begin(), ma.end(), std::inserter(mu, mu.end()), pred_int);
            }
            else
            {
                IT r = P(range)(a, i, j);
                u = FN(copy_if_range)(&r, P(pred));
                vec v = sub(ma, i, j);
                std::copy_if(v.begin(), v.end(), std::inserter(mu, mu.end()), pred_int);
            }
            P(check_free)(&u, mu);
            break;
        }
        case 37: // copy_range into a non-empty set
        {
            CT d = FN(init)(cmp);
            FN(insert)(&d, MK(x));
            model md{x};
            IT r = P(range)(a, i, j);
            FN(copy_range)(&r, &d);
            vec v = sub(ma, i, j);
            md.insert(v.begin(), v.end());
            P(check_free)(&d, md);
            break;
        }
        case 38: // mismatch
        {
            IT r1 = P(range)(a, i, j);
            IT r2 = P(range)(b, k, l);
            vec v1 = sub(ma, i, j), v2 = sub(mb, k, l);
            bool res = FN(mismatch)(&r1, &r2);
            auto p = std::mismatch(v1.begin(), v1.end(), v2.begin(), v2.end());
            FUZZ_ASSERT(res == (p.first != v1.end() || p.second != v2.end())); // differ in a value or length
            if (p.first != v1.end())
                FUZZ_ASSERT(P(idx)(a, &r1) == i + (size_t)(p.first - v1.begin()));
            break;
        }
        case 39: // lexicographical_compare (2-way only)
        {
            if (!two_way)
                break;
            IT r1 = P(range)(a, i, j);
            IT r2 = P(range)(b, k, l);
            vec v1 = sub(ma, i, j), v2 = sub(mb, k, l);
            FUZZ_ASSERT(FN(lexicographical_compare)(&r1, &r2) ==
                        std::lexicographical_compare(v1.begin(), v1.end(), v2.begin(), v2.end()));
            break;
        }
        case 40: // search, search_range: subsequence of b (or a) in a
        {
            CT *s = x & 2 ? a : b;
            model &ms = x & 2 ? ma : mb;
            size_t si = x & 2 ? fuzz_index(in, na + 1) : k;
            size_t sl = si + fuzz_index(in, ms.size() - si + 1);
            IT r2 = P(range)(s, si, sl);
            vec v2 = sub(ms, si, sl);
            if (x & 1)
            {
                IT it = FN(search)(a, &r2);
                vec v1(ma.begin(), ma.end());
                auto f = std::search(v1.begin(), v1.end(), v2.begin(), v2.end());
                FUZZ_ASSERT(P(idx)(a, &it) == (size_t)(f - v1.begin()));
            }
            else
            {
                IT r1 = P(range)(a, i, j);
                vec v1 = sub(ma, i, j);
                bool found = FN(search_range)(&r1, &r2);
                auto f = std::search(v1.begin(), v1.end(), v2.begin(), v2.end());
                FUZZ_ASSERT(found == (!v1.empty() && f != v1.end()));
                if (found)
                    FUZZ_ASSERT(P(idx)(a, &r1) == i + (size_t)(f - v1.begin()));
            }
            break;
        }
        case 41: // find_end, find_end_range
        {
            CT *s = x & 2 ? a : b;
            model &ms = x & 2 ? ma : mb;
            size_t si = x & 2 ? fuzz_index(in, na + 1) : k;
            size_t sl = si + fuzz_index(in, ms.size() - si + 1);
            IT r2 = P(range)(s, si, sl);
            vec v2 = sub(ms, si, sl);
            if (x & 1)
            {
                IT it = FN(find_end)(a, &r2);
                vec v1(ma.begin(), ma.end());
                auto f = std::find_end(v1.begin(), v1.end(), v2.begin(), v2.end());
                FUZZ_ASSERT(P(idx)(a, &it) == (size_t)(f - v1.begin()));
            }
            else
            {
                IT r1 = P(range)(a, i, j);
                vec v1 = sub(ma, i, j);
                IT it = FN(find_end_range)(&r1, &r2);
                auto f = std::find_end(v1.begin(), v1.end(), v2.begin(), v2.end());
                FUZZ_ASSERT(FI(done)(&it) ? f == v1.end() : P(idx)(a, &it) == i + (size_t)(f - v1.begin()));
            }
            break;
        }
        case 42: // search_n, search_n_range, adjacent_find, adjacent_find_range
        {
            size_t n = (size_t)(i & 3);
            if (x & 1)
            {
                IT it = FN(search_n)(a, n, MK(x));
                vec v1(ma.begin(), ma.end());
                auto f = std::search_n(v1.begin(), v1.end(), (long)n, x);
                FUZZ_ASSERT(P(idx)(a, &it) == (size_t)(f - v1.begin()));
                it = FN(adjacent_find)(a);
                FUZZ_ASSERT(FI(done)(&it));
            }
            else
            {
                IT r = P(range)(a, i, j);
                vec v1 = sub(ma, i, j);
                IT *it = FN(search_n_range)(&r, n, MK(x));
                auto f = std::search_n(v1.begin(), v1.end(), (long)n, x);
                FUZZ_ASSERT(FI(done)(it) ? f == v1.end() : P(idx)(a, it) == i + (size_t)(f - v1.begin()));
                r = P(range)(a, i, j);
                it = FN(adjacent_find_range)(&r);
                FUZZ_ASSERT(FI(done)(it));
            }
            break;
        }
        case 43: // equal_value
        {
            IT r = P(range)(a, i, j);
            vec v = sub(ma, i, j);
            bool all = !v.empty() && std::all_of(v.begin(), v.end(), [x](int e) { return e == x; });
            FUZZ_ASSERT(FN(equal_value)(&r, MK(x)) == all);
            break;
        }
        case 44: // lower_bound, upper_bound, equal_range
        {
            IT it = FN(lower_bound)(a, MK(x));
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, ma.lower_bound(x)));
            it = FN(upper_bound)(a, MK(x));
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, ma.upper_bound(x)));
            IT lo, hi;
            FN(equal_range)(a, MK(x), &lo, &hi);
            auto er = ma.equal_range(x);
            FUZZ_ASSERT(P(idx)(a, &lo) == P(midx)(ma, er.first) && P(idx)(a, &hi) == P(midx)(ma, er.second));
            break;
        }
        case 45: // lower_bound_range, upper_bound_range, binary_search(_range) (2-way only)
        {
            if (!two_way)
                break;
            vec v = sub(ma, i, j);
            IT r = P(range)(a, i, j);
            IT *it = FN(lower_bound_range)(&r, MK(x));
            size_t f = i + (size_t)(std::lower_bound(v.begin(), v.end(), x) - v.begin());
            FUZZ_ASSERT(FI(done)(it) ? f == j : P(idx)(a, it) == f);
            r = P(range)(a, i, j);
            it = FN(upper_bound_range)(&r, MK(x));
            f = i + (size_t)(std::upper_bound(v.begin(), v.end(), x) - v.begin());
            FUZZ_ASSERT(FI(done)(it) ? f == j : P(idx)(a, it) == f);
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(binary_search_range)(&r, MK(x)) == std::binary_search(v.begin(), v.end(), x));
            FUZZ_ASSERT(FN(binary_search)(a, MK(x)) == (ma.count(x) == 1));
            break;
        }
        case 46: // is_sorted, is_sorted_until
        {
            IT r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(is_sorted)(&r));
            IT first = P(it_at)(a, i), last = P(it_at)(a, j);
            FUZZ_ASSERT(FN(is_sorted_until)(&first, &last)->node == last.node);
            break;
        }
        case 47: // iterator advance (both directions), distance, index
        {
            IT it = P(it_at)(a, i);
            long d = (long)(j - i);
            if (x & 1 && i > 0)
                d = -(long)fuzz_index(in, i + 1);
            IT *res = FI(advance)(&it, d);
            FUZZ_ASSERT(res != NULL);
            FUZZ_ASSERT(P(idx)(a, &it) == (size_t)((long)i + d));
            if ((long)i + d < (long)na)
                FUZZ_ASSERT(V(it.ref) == *std::next(ma.begin(), (long)i + d));
            IT p = P(it_at)(a, i), q = P(it_at)(a, j);
            FUZZ_ASSERT(FI(distance)(&p, &q) == (long)(j - i));
            FUZZ_ASSERT(FI(distance)(&q, &p) == -(long)(j - i));
            FUZZ_ASSERT(FI(index)(&q) == j);
            break;
        }
        case 48: // advance before the begin fails
        {
            IT it = P(it_at)(a, i);
            FUZZ_ASSERT(FI(advance)(&it, -(long)i - 1) == NULL);
            break;
        }
        case 49: // range helpers: distance_range, advance_end, set_done, set_pos, set_end
        {
            IT r = P(range)(a, i, j);
            FUZZ_ASSERT(FI(distance_range)(&r) == j - i);
            IT s = P(it_at)(a, i);
            FI(advance_end)(&s, (long)(j - i));
            FUZZ_ASSERT(FI(distance_range)(&s) == j - i);
            IT e = P(it_at)(a, j);
            IT t = FN(begin)(a);
            FI(set_pos)(&t, &s);
            FI(set_end)(&t, &e);
            FUZZ_ASSERT(FI(distance_range)(&t) == j - i);
            FI(set_done)(&t);
            FUZZ_ASSERT(FI(done)(&t));
            break;
        }
        case 50: // foreach_range, foreach_n
        {
            IT first = P(it_at)(a, i), last = P(it_at)(a, j);
            auto mi = std::next(ma.begin(), (long)i);
            foreach_range(CT, it, &first, &last)
            {
                FUZZ_ASSERT(V(it.ref) == *mi);
                ++mi;
            }
            FUZZ_ASSERT(mi == std::next(ma.begin(), (long)j));
            size_t n = 0;
            foreach_n(CT, a, it2, (long)j)
            {
                FUZZ_ASSERT(V(it2.ref) == *std::next(ma.begin(), (long)n));
                n++;
            }
            FUZZ_ASSERT(n == j);
            break;
        }
        case 51: // init_from, max_size, end
        {
            CT e = FN(init_from)(a);
            FUZZ_ASSERT(FN(equal)(&e, b) == mb.empty());
            if (na < FUZZ_MAX_SIZE)
                FN(insert)(&e, MK(x));
            FN(free)(&e);
            FUZZ_ASSERT(FN(max_size)() > FUZZ_MAX_SIZE);
            IT end = FN(end)(a);
            FUZZ_ASSERT(FI(done)(&end));
            break;
        }
        }
        P(check)(a, ma);
        P(check)(b, mb);
    }
    FN(free)(&c[0]);
    FN(free)(&c[1]);
}

#undef CT
#undef TT
#undef MK
#undef V
#undef TFREE
#undef IT
#undef FN
#undef FI
#undef P

#endif /* FUZZ_PASS */
