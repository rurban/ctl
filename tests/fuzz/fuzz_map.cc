/* libFuzzer harness for ctl/map.h against std::map.
   The input's first byte selects the pair type (int/int, or heap-owned key
   and value to exercise copy/free), 2-way or 3-way key compare, and with or
   without an equal method. The rest is a sequence of method calls on two
   maps and their std::map models, compared after every step.
   This file includes itself once per pair type (FUZZ_PASS).
   SPDX-License-Identifier: MIT */
#ifndef FUZZ_PASS

#include "fuzz.h"

#include <algorithm>
#include <iterator>
#include <map>
#include <vector>

#include <assert.h>

/* plain pair */
typedef struct
{
    int k;
    int v;
} fzkv;

/* heap-owned key and value */
typedef struct
{
    int *k;
    int *v;
} fzhkv;

static inline int *fz_int(int x)
{
    int *p = (int *)malloc(sizeof(int));
    *p = x;
    return p;
}
static inline fzhkv fzhkv_make(int k, int v)
{
    fzhkv r = {fz_int(k), fz_int(v)};
    return r;
}
static inline void fzhkv_free(fzhkv *p)
{
    free(p->k);
    free(p->v);
    p->k = p->v = NULL;
}
static inline fzhkv fzhkv_copy(fzhkv *p)
{
    return fzhkv_make(*p->k, *p->v);
}

#define USE_INTERNAL_VERIFY
#define INCLUDE_ALGORITHM
#define POD
#define NOT_INTEGRAL
#define T fzkv
#include <ctl/map.h>

#define USE_INTERNAL_VERIFY
#define INCLUDE_ALGORITHM
#define T fzhkv
#include <ctl/map.h>

static int g_pk, g_pv, g_gen;

static int pred_kv(int k, int v)
{
    switch (g_pk)
    {
    case 0:
        return k % 2 == 0;
    case 1:
        return v < 0;
    case 2:
        return k > g_pv;
    default:
        return (k + v) % 3 == 0;
    }
}
static int pred_pair(const std::pair<const int, int> &p)
{
    return pred_kv(p.first, p.second);
}

typedef std::map<int, int> model;
typedef std::vector<std::pair<int, int>> vec;

static vec sub(const model &m, size_t i, size_t j)
{
    vec v(m.begin(), m.end());
    return vec(v.begin() + (long)i, v.begin() + (long)j);
}

#define FUZZ_PASS 1
#include "fuzz_map.cc"
#undef FUZZ_PASS
#define FUZZ_PASS 2
#include "fuzz_map.cc"
#undef FUZZ_PASS

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    unsigned mode = fuzz_u8(&in);
    if (mode & 4)
        map_fzhkv_fz_run(&in, mode);
    else
        map_fzkv_fz_run(&in, mode);
    return 0;
}

#else /* FUZZ_PASS */

#if FUZZ_PASS == 1
#define CT map_fzkv
#define TT fzkv
#define MK(k, v) (fzkv{k, v})
#define K(p) ((p)->k)
#define VV(p) ((p)->v)
#define TFREE(p) ((void)0)
#else
#define CT map_fzhkv
#define TT fzhkv
#define MK(k, v) fzhkv_make(k, v)
#define K(p) (*(p)->k)
#define VV(p) (*(p)->v)
#define TFREE(p) fzhkv_free(p)
#endif
#define IT JOIN(CT, it)
#define FN(n) JOIN(CT, n)
#define FI(n) JOIN(IT, n)
#define P(n) JOIN(CT, JOIN(fz, n))

static int P(cmp2)(TT *a, TT *b)
{
    return K(a) < K(b);
}
static int P(cmp3)(TT *a, TT *b)
{
    return K(a) < K(b) ? -1 : K(a) > K(b);
}
static int P(eq)(TT *a, TT *b)
{
    return K(a) == K(b);
}
static int P(pred)(TT *p)
{
    return pred_kv(K(p), VV(p));
}
static TT P(unop)(TT *p)
{
    return MK(K(p) / 2, VV(p) + 1);
}
static TT P(binop)(TT *a, TT *b)
{
    return MK(K(a) + K(b), VV(a) - VV(b));
}
static TT P(gen)(void)
{
    g_gen++;
    return MK(g_gen % 37 - 18, g_gen);
}

static void P(check)(CT *c, const model &m)
{
    FUZZ_ASSERT(FN(size)(c) == m.size());
    FUZZ_ASSERT(!FN(empty)(c) == !m.empty());
    FN(verify)(c);
    auto mi = m.begin();
    foreach (CT, c, it)
    {
        FUZZ_ASSERT(mi != m.end() && K(it.ref) == mi->first && VV(it.ref) == mi->second);
        ++mi;
    }
    FUZZ_ASSERT(mi == m.end());
}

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

static IT P(range)(CT *c, size_t i, size_t j)
{
    IT first = P(it_at)(c, i);
    IT last = P(it_at)(c, j);
    FI(range)(&first, &last);
    return first;
}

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
        c[k].equal = mode & 2 ? P(eq) : NULL;
    model m[2];

    while (fuzz_more(in))
    {
        unsigned w = fuzz_u8(in) & 1;
        CT *a = &c[w], *b = &c[w ^ 1];
        model &ma = m[w], &mb = m[w ^ 1];
        const size_t na = ma.size(), nb = mb.size();
        unsigned op = fuzz_op(in, 30);
        int x = fuzz_int(in, 40);
        int y = fuzz_int(in, 100);
        size_t i = fuzz_index(in, na + 1);
        size_t j = i + fuzz_index(in, na - i + 1);
        size_t k = fuzz_index(in, nb + 1);
        size_t l = k + fuzz_index(in, nb - k + 1);
        g_pk = (int)fuzz_u8(in) % 4;
        if (getenv("FUZZ_TRACE"))
            fprintf(stderr, "op %u w %u x %d i %zu j %zu k %zu l %zu na %zu nb %zu\n", op, w, x, i, j, k, l, na, nb);
        g_pv = x;
        switch (op)
        {
        case 0: // insert keeps an existing pair
        {
            if (na >= FUZZ_MAX_SIZE)
                break;
            FN(node) *node = FN(insert)(a, MK(x, y));
            auto r = ma.insert({x, y});
            FUZZ_ASSERT(K(&node->value) == x && VV(&node->value) == r.first->second);
            break;
        }
        case 1: // insert_found
        {
            if (na >= FUZZ_MAX_SIZE)
                break;
            int found = -1;
            FN(node) *node = FN(insert_found)(a, MK(x, y), &found);
            auto r = ma.insert({x, y});
            FUZZ_ASSERT(found == !r.second);
            FUZZ_ASSERT(K(&node->value) == x && VV(&node->value) == r.first->second);
            break;
        }
        case 2: // insert_or_assign, insert_or_assign_found
        {
            if (na >= FUZZ_MAX_SIZE)
                break;
            IT it;
            auto r = ma.insert_or_assign(x, y);
            if (y & 1)
                it = FN(insert_or_assign)(a, MK(x, y));
            else
            {
                int found = -1;
                it = FN(insert_or_assign_found)(a, MK(x, y), &found);
                FUZZ_ASSERT(found == !r.second);
            }
            FUZZ_ASSERT(K(it.ref) == x && VV(it.ref) == y);
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, r.first));
            break;
        }
        case 3: // emplace, emplace_hint
        {
            if (na >= FUZZ_MAX_SIZE)
                break;
            TT v = MK(x, y);
            IT it;
            if (y & 1)
                it = FN(emplace)(a, &v);
            else
            {
                IT pos = P(it_at)(a, i);
                it = FN(emplace_hint)(&pos, &v);
            }
            auto r = ma.insert({x, y});
            FUZZ_ASSERT(K(it.ref) == x && VV(it.ref) == r.first->second);
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, r.first));
            break;
        }
        case 4: // at
        {
            if (!ma.count(x))
                break;
            TT key = MK(x, y);
            TT *p = FN(at)(a, key);
            TFREE(&key);
            FUZZ_ASSERT(K(p) == x && VV(p) == ma.at(x));
            VV(p) = y; // assign through the reference
            ma[x] = y;
            break;
        }
        case 5: // erase
        {
            TT key = MK(x, y);
            FN(erase)(a, key);
            TFREE(&key);
            ma.erase(x);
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
            TT key = MK(x, y);
            bool found = false;
            TT v = FN(extract)(a, key, &found);
            TFREE(&key);
            auto f = ma.find(x);
            FUZZ_ASSERT(found == (f != ma.end()));
            if (found)
            {
                FUZZ_ASSERT(K(&v) == x && VV(&v) == f->second);
                ma.erase(f);
                TFREE(&v);
            }
            break;
        }
        case 9: // find, find_node, find_range, count, contains
        {
            TT key = MK(x, y);
            IT it = FN(find)(a, key);
            FN(node) *node = FN(find_node)(a, key);
            IT r = P(range)(a, i, j);
            bool in_range = FN(find_range)(&r, key);
            TFREE(&key);
            auto f = ma.find(x);
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, f) && it.node == node);
            size_t fi = P(midx)(ma, f);
            FUZZ_ASSERT(in_range == (f != ma.end() && fi >= i && fi < j));
            if (in_range)
                FUZZ_ASSERT(r.node == node);
            FUZZ_ASSERT(FN(count)(a, MK(x, y)) == (int)ma.count(x));
            FUZZ_ASSERT(FN(contains)(a, MK(x, y)) == (ma.count(x) == 1));
            break;
        }
        case 10: // clear, free
            if (x & 1)
                FN(clear)(a);
            else
                FN(free)(a);
            ma.clear();
            break;
        case 11: // swap
            FN(swap)(a, b);
            std::swap(ma, mb);
            break;
        case 12: // copy, equal (by keys)
        {
            CT cp = FN(copy)(a);
            FUZZ_ASSERT(FN(equal)(&cp, a));
            bool keys_eq = ma.size() == mb.size() &&
                           std::equal(ma.begin(), ma.end(), mb.begin(),
                                      [](const auto &p, const auto &q) { return p.first == q.first; });
            FUZZ_ASSERT(FN(equal)(a, b) == keys_eq);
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
        case 13: // union, join, merge: the pair of a wins
        {
            CT u = x % 3 == 0 ? FN(union)(a, b) : x % 3 == 1 ? FN(join)(a, b) : FN(merge)(a, b);
            model mu = ma;
            mu.insert(mb.begin(), mb.end());
            P(check_free)(&u, mu);
            break;
        }
        case 14: // intersection, difference, symmetric_difference
        {
            model mu;
            CT u;
            if (x % 3 == 0)
            {
                u = FN(intersection)(a, b);
                for (auto &p : ma)
                    if (mb.count(p.first))
                        mu.insert(p);
            }
            else if (x % 3 == 1)
            {
                u = FN(difference)(a, b);
                for (auto &p : ma)
                    if (!mb.count(p.first))
                        mu.insert(p);
            }
            else
            {
                u = FN(symmetric_difference)(a, b);
                for (auto &p : ma)
                    if (!mb.count(p.first))
                        mu.insert(p);
                for (auto &p : mb)
                    if (!ma.count(p.first))
                        mu.insert(p);
            }
            P(check_free)(&u, mu);
            break;
        }
        case 15: // union_range, intersection_range, merge_range
        {
            IT r1 = P(range)(a, i, j);
            IT r2 = P(range)(b, k, l);
            vec v1 = sub(ma, i, j), v2 = sub(mb, k, l);
            model mu, m2(v2.begin(), v2.end());
            CT u;
            if (x % 3 == 0)
            {
                u = FN(union_range)(&r1, &r2);
                mu.insert(v1.begin(), v1.end());
                mu.insert(v2.begin(), v2.end());
            }
            else if (x % 3 == 1)
            {
                u = FN(merge_range)(&r1, &r2);
                mu.insert(v1.begin(), v1.end());
                mu.insert(v2.begin(), v2.end());
            }
            else
            {
                u = FN(intersection_range)(&r1, &r2);
                for (auto &p : v1)
                    if (m2.count(p.first))
                        mu.insert(p);
            }
            P(check_free)(&u, mu);
            break;
        }
        case 16: // difference_range, symmetric_difference_range, includes (2-way only)
        {
            if (!two_way)
                break;
            IT r1 = P(range)(a, i, j);
            IT r2 = P(range)(b, k, l);
            vec v1 = sub(ma, i, j), v2 = sub(mb, k, l);
            model m1(v1.begin(), v1.end()), m2(v2.begin(), v2.end()), mu;
            if (x % 3 == 2)
            {
                bool inc = std::all_of(m2.begin(), m2.end(), [&](const auto &p) { return m1.count(p.first); });
                FUZZ_ASSERT(FN(includes_range)(&r1, &r2) == inc);
                bool inc2 = std::all_of(mb.begin(), mb.end(), [&](const auto &p) { return ma.count(p.first); });
                FUZZ_ASSERT(FN(includes)(a, b) == inc2);
                break;
            }
            CT u;
            if (x % 3 == 0)
            {
                u = FN(difference_range)(&r1, &r2);
                for (auto &p : m1)
                    if (!m2.count(p.first))
                        mu.insert(p);
            }
            else
            {
                u = FN(symmetric_difference_range)(&r1, &r2);
                for (auto &p : m1)
                    if (!m2.count(p.first))
                        mu.insert(p);
                for (auto &p : m2)
                    if (!m1.count(p.first))
                        mu.insert(p);
            }
            P(check_free)(&u, mu);
            break;
        }
        case 17: // split
        {
            CT lo = FN(copy)(a), hi = FN(init)(cmp);
            TT key = MK(x, y);
            bool found = FN(split)(a, key, &lo, &hi);
            TFREE(&key);
            FUZZ_ASSERT(found == (ma.count(x) == 1));
            P(check_free)(&lo, model(ma.begin(), ma.lower_bound(x)));
            P(check_free)(&hi, model(ma.upper_bound(x), ma.end()));
            break;
        }
        case 18: // remove_if, erase_if
        {
            size_t n = x & 1 ? FN(remove_if)(a, P(pred)) : FN(erase_if)(a, P(pred));
            FUZZ_ASSERT(n == std::erase_if(ma, pred_pair));
            break;
        }
        case 19: // insert_range, insert_generic, erase_generic
        {
            IT r = P(range)(b, k, l);
            vec v = sub(mb, k, l);
            if (x % 3 == 2)
            {
                FN(erase_generic)(a, &r);
                for (auto &p : v)
                    ma.erase(p.first);
                break;
            }
            if (na + v.size() > FUZZ_MAX_SIZE)
                break;
            if (x % 3 == 0)
                FN(insert_range)(a, &r);
            else
                FN(insert_generic)(a, &r);
            ma.insert(v.begin(), v.end());
            break;
        }
        case 20: // lower_bound, upper_bound, equal_range
        {
            IT it = FN(lower_bound)(a, MK(x, y));
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, ma.lower_bound(x)));
            it = FN(upper_bound)(a, MK(x, y));
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, ma.upper_bound(x)));
            IT lo, hi;
            FN(equal_range)(a, MK(x, y), &lo, &hi);
            auto er = ma.equal_range(x);
            FUZZ_ASSERT(P(idx)(a, &lo) == P(midx)(ma, er.first) && P(idx)(a, &hi) == P(midx)(ma, er.second));
            break;
        }
        case 21: // lower_bound_range, upper_bound_range, binary_search(_range) (2-way only)
        {
            if (!two_way)
                break;
            vec v = sub(ma, i, j);
            auto lt = [](const std::pair<int, int> &p, int key) { return p.first < key; };
            auto gt = [](int key, const std::pair<int, int> &p) { return key < p.first; };
            IT r = P(range)(a, i, j);
            IT *it = FN(lower_bound_range)(&r, MK(x, y));
            size_t f = i + (size_t)(std::lower_bound(v.begin(), v.end(), x, lt) - v.begin());
            FUZZ_ASSERT(FI(done)(it) ? f == j : P(idx)(a, it) == f);
            r = P(range)(a, i, j);
            it = FN(upper_bound_range)(&r, MK(x, y));
            f = i + (size_t)(std::upper_bound(v.begin(), v.end(), x, gt) - v.begin());
            FUZZ_ASSERT(FI(done)(it) ? f == j : P(idx)(a, it) == f);
            r = P(range)(a, i, j);
            bool in = std::any_of(v.begin(), v.end(), [x](const auto &p) { return p.first == x; });
            FUZZ_ASSERT(FN(binary_search_range)(&r, MK(x, y)) == in);
            FUZZ_ASSERT(FN(binary_search)(a, MK(x, y)) == (ma.count(x) == 1));
            break;
        }
        case 22: // find_if, find_if_not, all_of, any_of, none_of, count_if, copy_if
        {
            IT it = FN(find_if)(a, P(pred));
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, std::find_if(ma.begin(), ma.end(), pred_pair)));
            it = FN(find_if_not)(a, P(pred));
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, std::find_if_not(ma.begin(), ma.end(), pred_pair)));
            FUZZ_ASSERT(FN(all_of)(a, P(pred)) == std::all_of(ma.begin(), ma.end(), pred_pair));
            FUZZ_ASSERT(FN(any_of)(a, P(pred)) == std::any_of(ma.begin(), ma.end(), pred_pair));
            FUZZ_ASSERT(FN(none_of)(a, P(pred)) == std::none_of(ma.begin(), ma.end(), pred_pair));
            FUZZ_ASSERT(FN(count_if)(a, P(pred)) == (size_t)std::count_if(ma.begin(), ma.end(), pred_pair));
            CT u = FN(copy_if)(a, P(pred));
            model mu;
            std::copy_if(ma.begin(), ma.end(), std::inserter(mu, mu.end()), pred_pair);
            P(check_free)(&u, mu);
            break;
        }
        case 23: // the _range variants, count_range, copy_if_range, equal_value
        {
            vec v = sub(ma, i, j);
            auto pv = [](const std::pair<int, int> &p) { return pred_kv(p.first, p.second); };
            IT r = P(range)(a, i, j);
            IT it = FN(find_if_range)(&r, P(pred));
            size_t f = i + (size_t)(std::find_if(v.begin(), v.end(), pv) - v.begin());
            FUZZ_ASSERT(FI(done)(&it) ? f == j : P(idx)(a, &it) == f);
            r = P(range)(a, i, j);
            it = FN(find_if_not_range)(&r, P(pred));
            f = i + (size_t)(std::find_if_not(v.begin(), v.end(), pv) - v.begin());
            FUZZ_ASSERT(FI(done)(&it) ? f == j : P(idx)(a, &it) == f);
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(all_of_range)(&r, P(pred)) == std::all_of(v.begin(), v.end(), pv));
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(any_of_range)(&r, P(pred)) == std::any_of(v.begin(), v.end(), pv));
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(none_of_range)(&r, P(pred)) == std::none_of(v.begin(), v.end(), pv));
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(count_if_range)(&r, P(pred)) == (size_t)std::count_if(v.begin(), v.end(), pv));
            size_t nk = (size_t)std::count_if(v.begin(), v.end(), [x](const auto &p) { return p.first == x; });
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(count_range)(&r, MK(x, y)) == nk);
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(equal_value)(&r, MK(x, y)) == (v.size() == 1 && nk == 1));
            r = P(range)(a, i, j);
            CT u = FN(copy_if_range)(&r, P(pred));
            model mu;
            std::copy_if(v.begin(), v.end(), std::inserter(mu, mu.end()), pv);
            P(check_free)(&u, mu);
            break;
        }
        case 24: // generate, generate_n, generate_range, generate_n_range
        {
            int seed = g_gen;
            size_t n = (size_t)(y & 7);
            model mn = ma;
            switch (x & 3)
            {
            case 0:
                FN(generate)(a, P(gen));
                mn.clear();
                n = na;
                break;
            case 1:
            {
                IT r = P(range)(a, i, j);
                FN(generate_range)(&r, P(gen));
                mn.erase(std::next(mn.begin(), (long)i), std::next(mn.begin(), (long)j));
                n = j - i;
                break;
            }
            case 2:
                if (na + n > FUZZ_MAX_SIZE)
                    n = 0;
                FN(generate_n)(a, n, P(gen));
                break;
            default:
            {
                if (na + n > FUZZ_MAX_SIZE)
                    n = 0;
                IT r = P(range)(a, i, j);
                FN(generate_n_range)(&r, n, P(gen));
                break;
            }
            }
            for (size_t e = 0; e < n; e++)
            {
                seed++;
                mn.insert({seed % 37 - 18, seed});
            }
            ma = mn;
            break;
        }
        case 25: // transform, transform_it, transform_range, transform_it_range
        {
            model mu;
            CT u;
            if (x & 1)
            {
                u = FN(transform)(a, P(unop));
                for (auto &p : ma)
                    mu.insert({p.first / 2, p.second + 1});
            }
            else if (x & 2)
            {
                IT pos = P(it_at)(b, k);
                u = FN(transform_it)(a, &pos, P(binop));
                auto pb = std::next(mb.begin(), (long)k);
                for (auto pa = ma.begin(); pa != ma.end() && pb != mb.end(); ++pa, ++pb)
                    mu.insert({pa->first + pb->first, pa->second - pb->second});
            }
            else
            {
                u = FN(init)(cmp);
                IT r1 = P(range)(a, i, j);
                vec v1 = sub(ma, i, j);
                if (x & 4)
                {
                    FN(transform_range)(&r1, FN(end)(&u), P(unop));
                    for (auto &p : v1)
                        mu.insert({p.first / 2, p.second + 1});
                }
                else
                {
                    IT pos = P(it_at)(b, k);
                    FN(transform_it_range)(&r1, &pos, FN(end)(&u), P(binop));
                    auto pb = std::next(mb.begin(), (long)k);
                    for (auto pa = v1.begin(); pa != v1.end() && pb != mb.end(); ++pa, ++pb)
                        mu.insert({pa->first + pb->first, pa->second - pb->second});
                }
            }
            P(check_free)(&u, mu);
            break;
        }
        case 26: // iterators: advance, distance, index, first, last
        {
            IT it = P(it_at)(a, i);
            long d = (long)(j - i);
            if (x & 1)
                d = -(long)fuzz_index(in, i + 1);
            FUZZ_ASSERT(FI(advance)(&it, d) != NULL);
            FUZZ_ASSERT(P(idx)(a, &it) == (size_t)((long)i + d));
            IT p = P(it_at)(a, i), q = P(it_at)(a, j);
            FUZZ_ASSERT(FI(distance)(&p, &q) == (long)(j - i) && FI(distance)(&q, &p) == -(long)(j - i));
            FUZZ_ASSERT(FI(index)(&q) == j);
            IT r = P(range)(a, i, j);
            FUZZ_ASSERT(FI(distance_range)(&r) == j - i);
            if (na)
            {
                FUZZ_ASSERT(K(&FN(first)(a)->value) == ma.begin()->first);
                FUZZ_ASSERT(K(&FN(last)(a)->value) == ma.rbegin()->first);
            }
            break;
        }
        case 27: // mismatch, lexicographical_compare (2-way), search, find_end, adjacent_find
        {
            IT r1 = P(range)(a, i, j);
            IT r2 = P(range)(b, k, l);
            vec v1 = sub(ma, i, j), v2 = sub(mb, k, l);
            auto keq = [](const auto &p, const auto &q) { return p.first == q.first; };
            if (x % 4 == 0 && two_way)
            {
                auto klt = [](const auto &p, const auto &q) { return p.first < q.first; };
                FUZZ_ASSERT(FN(lexicographical_compare)(&r1, &r2) ==
                            std::lexicographical_compare(v1.begin(), v1.end(), v2.begin(), v2.end(), klt));
            }
            else if (x % 4 == 1)
            {
                bool found = FN(search_range)(&r1, &r2);
                auto f = std::search(v1.begin(), v1.end(), v2.begin(), v2.end(), keq);
                FUZZ_ASSERT(found == (!v1.empty() && f != v1.end()));
                if (found)
                    FUZZ_ASSERT(P(idx)(a, &r1) == i + (size_t)(f - v1.begin()));
            }
            else if (x % 4 == 2)
            {
                IT it = FN(find_end_range)(&r1, &r2);
                auto f = std::find_end(v1.begin(), v1.end(), v2.begin(), v2.end(), keq);
                FUZZ_ASSERT(FI(done)(&it) ? f == v1.end() : P(idx)(a, &it) == i + (size_t)(f - v1.begin()));
                it = FN(adjacent_find)(a);
                FUZZ_ASSERT(FI(done)(&it));
            }
            else
            {
                bool res = FN(mismatch)(&r1, &r2);
                auto p = std::mismatch(v1.begin(), v1.end(), v2.begin(), v2.end(), keq);
                FUZZ_ASSERT(res == (p.first != v1.end() || p.second != v2.end())); // differ in a value or length
                if (p.first != v1.end())
                    FUZZ_ASSERT(P(idx)(a, &r1) == i + (size_t)(p.first - v1.begin()));
            }
            break;
        }
        case 28: // find_first_of, search_n
        {
            IT r2 = P(range)(b, k, l);
            vec v2 = sub(mb, k, l);
            model m2(v2.begin(), v2.end());
            IT it = FN(find_first_of)(a, &r2);
            auto f = std::find_if(ma.begin(), ma.end(), [&](const auto &p) { return m2.count(p.first); });
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, f));
            size_t n = (size_t)(y & 3);
            it = FN(search_n)(a, n, MK(x, y));
            size_t e = !n ? 0 : n == 1 && ma.count(x) ? P(midx)(ma, ma.find(x)) : na;
            FUZZ_ASSERT(P(idx)(a, &it) == e);
            break;
        }
        case 29: // init_from, max_size, is_sorted
        {
            CT e = FN(init_from)(a);
            FUZZ_ASSERT(FN(equal)(&e, b) == mb.empty());
            FN(insert)(&e, MK(x, y));
            FN(free)(&e);
            FUZZ_ASSERT(FN(max_size)() > FUZZ_MAX_SIZE);
            IT r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(is_sorted)(&r));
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
#undef K
#undef VV
#undef TFREE
#undef IT
#undef FN
#undef FI
#undef P

#endif /* FUZZ_PASS */
