/* libFuzzer harness for ctl/btree_set.h against std::set.
   The input's first byte selects the element type (int with the default
   node size, or a heap-owned int with the smallest node size 3 to stress
   splits and merges), 2-way or 3-way compare, and with or without an equal
   method. The rest is a sequence of method calls on two sets and their
   std::set models, compared after every step, plus a B-tree invariant walk.
   This file includes itself once per element type (FUZZ_PASS).
   SPDX-License-Identifier: MIT */
#ifndef FUZZ_PASS

#include "fuzz.h"

#include <algorithm>
#include <iterator>
#include <set>
#include <vector>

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

#define INCLUDE_ALGORITHM
#define POD
#define T int
#include <ctl/btree_set.h>

#define INCLUDE_ALGORITHM
#define BTSET_MAX_KEYS 3
#define T fzint
#include <ctl/btree_set.h>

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
#include "fuzz_btree_set.cc"
#undef FUZZ_PASS
#define FUZZ_PASS 2
#include "fuzz_btree_set.cc"
#undef FUZZ_PASS

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    unsigned mode = fuzz_u8(&in);
    if (mode & 4)
        btset_fzint_fz_run(&in, mode);
    else
        btset_int_fz_run(&in, mode);
    return 0;
}

#else /* FUZZ_PASS */

#if FUZZ_PASS == 1
#define CT btset_int
#define TT int
#define MK(x) (x)
#define V(p) (*(p))
#define TFREE(p) ((void)0)
#define MAXK 7
#else
#define CT btset_fzint
#define TT fzint
#define MK(x) fzint_make(x)
#define V(p) (*(p)->v)
#define TFREE(p) fzint_free(p)
#define MAXK 3
#endif
#define IT JOIN(CT, it)
#define BN JOIN(CT, node)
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

/* B-tree invariants: key counts, parent links, equal leaf depth; appends
   the in-order keys to out */
static void P(walk)(BN *n, BN *parent, int depth, int *leaf_depth, vec &out)
{
    FUZZ_ASSERT(n->parent == parent);
    FUZZ_ASSERT(n->count >= (parent ? MAXK / 2 : 1) && n->count <= MAXK);
    for (size_t s = 0; s <= n->count; s++)
    {
        if (!n->leaf)
            P(walk)(n->children[s], n, depth + 1, leaf_depth, out);
        if (s < n->count)
            out.push_back(V(&n->keys[s]));
    }
    if (n->leaf)
    {
        if (*leaf_depth < 0)
            *leaf_depth = depth;
        FUZZ_ASSERT(*leaf_depth == depth);
    }
}

static void P(check)(CT *c, const model &m)
{
    FUZZ_ASSERT(FN(size)(c) == m.size());
    FUZZ_ASSERT(!FN(empty)(c) == !m.empty());
    vec keys;
    int leaf_depth = -1;
    if (c->root)
        P(walk)(c->root, NULL, 0, &leaf_depth, keys);
    FUZZ_ASSERT(keys == vec(m.begin(), m.end()));
    auto mi = m.begin();
    foreach (CT, c, it)
    {
        FUZZ_ASSERT(mi != m.end() && V(it.ref) == *mi);
        ++mi;
    }
    FUZZ_ASSERT(mi == m.end());
    if (m.empty())
        FUZZ_ASSERT(!FN(front)(c) && !FN(back)(c));
    else
        FUZZ_ASSERT(V(FN(front)(c)) == *m.begin() && V(FN(back)(c)) == *m.rbegin());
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

/* sorted position of it in c, size for end */
static size_t P(idx)(CT *c, IT *it)
{
    size_t n = 0;
    IT b = FN(begin)(c);
    while (b.node && b.ref != it->ref)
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
        unsigned op = fuzz_op(in, 40);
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
            TT *p = FN(insert)(a, MK(x));
            FUZZ_ASSERT(p && V(p) == x);
            ma.insert(x);
            break;
        }
        case 1: // emplace, emplace_hint
        {
            if (na >= FUZZ_MAX_SIZE)
                break;
            TT v = MK(x);
            IT it;
            if (x & 1)
                it = FN(emplace)(a, &v);
            else
            {
                IT pos = P(it_at)(a, i);
                it = FN(emplace_hint)(&pos, &v);
            }
            auto r = ma.insert(x);
            FUZZ_ASSERT(V(it.ref) == x && P(idx)(a, &it) == P(midx)(ma, r.first));
            break;
        }
        case 2: // erase
        {
            TT key = MK(x);
            bool erased = FN(erase)(a, key);
            TFREE(&key);
            FUZZ_ASSERT(erased == (ma.erase(x) == 1));
            break;
        }
        case 3: // erase by a stored value
        {
            if (!na)
                break;
            IT it = P(it_at)(a, i % na);
            int v = V(it.ref);
            FUZZ_ASSERT(FN(erase)(a, *it.ref));
            ma.erase(v);
            break;
        }
        case 4: // erase_if
            FUZZ_ASSERT(FN(erase_if)(a, P(pred)) == std::erase_if(ma, pred_int));
            break;
        case 5: // extract, also by a stored value
        {
            bool found = false;
            TT v;
            if (x & 1 && na)
            {
                IT it = P(it_at)(a, i % na);
                x = V(it.ref);
                v = FN(extract)(a, *it.ref, x & 2 ? NULL : &found);
                found = true;
            }
            else
            {
                TT key = MK(x);
                v = FN(extract)(a, key, &found);
                TFREE(&key);
            }
            FUZZ_ASSERT(found == (ma.erase(x) == 1));
            if (found)
            {
                FUZZ_ASSERT(V(&v) == x);
                TFREE(&v);
            }
            break;
        }
        case 6: // find, find_value, contains, count
        {
            TT key = MK(x);
            IT it = FN(find)(a, key);
            TT *p = FN(find_value)(a, key);
            FUZZ_ASSERT(FN(contains)(a, key) == (ma.count(x) == 1));
            FUZZ_ASSERT(FN(count)(a, key) == ma.count(x));
            TFREE(&key);
            auto f = ma.find(x);
            FUZZ_ASSERT(P(idx)(a, &it) == P(midx)(ma, f) && it.ref == p);
            if (p)
                FUZZ_ASSERT(V(p) == x);
            break;
        }
        case 7: // at
        {
            size_t n = fuzz_index(in, na + 2);
            TT *p = FN(at)(a, n);
            FUZZ_ASSERT(n < na ? p && V(p) == *std::next(ma.begin(), (long)n) : !p);
            break;
        }
        case 8: // lower_bound, upper_bound, equal_range
        {
            TT key = MK(x);
            IT lo = FN(lower_bound)(a, key);
            IT hi = FN(upper_bound)(a, key);
            IT elo, ehi;
            FN(equal_range)(a, key, &elo, &ehi);
            TFREE(&key);
            FUZZ_ASSERT(P(idx)(a, &lo) == P(midx)(ma, ma.lower_bound(x)));
            FUZZ_ASSERT(P(idx)(a, &hi) == P(midx)(ma, ma.upper_bound(x)));
            auto er = ma.equal_range(x);
            FUZZ_ASSERT(P(idx)(a, &elo) == P(midx)(ma, er.first) && P(idx)(a, &ehi) == P(midx)(ma, er.second));
            break;
        }
        case 9: // clear, free
            if (x & 1)
                FN(clear)(a);
            else
                FN(free)(a);
            ma.clear();
            break;
        case 10: // swap
            FN(swap)(a, b);
            std::swap(ma, mb);
            break;
        case 11: // copy, equal, assign by copy
        {
            CT cp = FN(copy)(a);
            FUZZ_ASSERT(FN(equal)(&cp, a));
            FUZZ_ASSERT(FN(equal)(a, b) == (ma == mb));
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
        case 12: // merge, merge_range, also with itself
        {
            CT u;
            model mu;
            if (x & 1)
            {
                u = FN(merge)(a, x & 2 ? a : b);
                mu = ma;
                if (!(x & 2))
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
        case 13: // insert_range from the other set, or from itself (no-op)
        {
            if (x & 1)
            {
                IT r = P(range)(a, i, j);
                FN(insert_range)(a, &r);
                break;
            }
            if (na + (l - k) > FUZZ_MAX_SIZE)
                break;
            IT r = P(range)(b, k, l);
            FN(insert_range)(a, &r);
            vec v = sub(mb, k, l);
            ma.insert(v.begin(), v.end());
            break;
        }
        case 14: // next/prev walks, prev from end
        {
            IT it = FN(end)(a);
            for (auto mi = ma.rbegin(); mi != ma.rend(); ++mi)
            {
                FI(prev)(&it);
                FUZZ_ASSERT(it.ref && V(it.ref) == *mi);
            }
            FI(prev)(&it); // before the first: end
            FUZZ_ASSERT(FI(done)(&it));
            it = P(it_at)(a, i);
            if (i < na)
            {
                FI(prev)(&it);
                FUZZ_ASSERT(i ? V(it.ref) == *std::next(ma.begin(), (long)i - 1) : !it.ref);
            }
            break;
        }
        case 15: // advance, distance, index
        {
            IT it = P(it_at)(a, i);
            long d = x & 1 ? -(long)fuzz_index(in, i + 1) : (long)(j - i);
            FI(advance)(&it, d);
            FUZZ_ASSERT(P(idx)(a, &it) == (size_t)((long)i + d));
            it = P(it_at)(a, i);
            FI(advance)(&it, x & 1 ? -(long)i - 1 : (long)(na - i) + 1); // out of range: end
            FUZZ_ASSERT(FI(done)(&it));
            IT p = P(it_at)(a, i), q = P(it_at)(a, j);
            FUZZ_ASSERT(FI(distance)(&p, &q) == (long)(j - i));
            FUZZ_ASSERT(FI(distance)(&q, &p) == -(long)(j - i));
            FUZZ_ASSERT(FI(index)(&q) == j);
            break;
        }
        case 16: // range helpers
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
            size_t n = 0;
            auto mi = std::next(ma.begin(), (long)i);
            foreach_range_(CT, it, &t)
            {
                FUZZ_ASSERT(V(it.ref) == *mi);
                ++mi;
                n++;
            }
            FUZZ_ASSERT(n == j - i);
            FI(set_done)(&t);
            FUZZ_ASSERT(FI(done)(&t));
            break;
        }
        case 17: // less, equivalent
        {
            if (!na)
                break;
            TT key = MK(x);
            TT *p = FN(at)(a, i % na);
            FUZZ_ASSERT(FN(less)(a, &key, p) == (x < V(p)));
            FUZZ_ASSERT(FN(equivalent)(a, &key, p) == (x == V(p)));
            TFREE(&key);
            break;
        }
        case 18: // find_if, find_if_not, all_of, any_of, none_of, count_if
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
        case 19: // the _range variants, count_range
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
        case 20: // copy_if, copy_if_range, copy_range
        {
            CT u;
            model mu;
            vec v = sub(ma, i, j);
            if (x % 3 == 0)
            {
                u = FN(copy_if)(a, P(pred));
                std::copy_if(ma.begin(), ma.end(), std::inserter(mu, mu.end()), pred_int);
            }
            else if (x % 3 == 1)
            {
                IT r = P(range)(a, i, j);
                u = FN(copy_if_range)(&r, P(pred));
                std::copy_if(v.begin(), v.end(), std::inserter(mu, mu.end()), pred_int);
            }
            else
            {
                u = FN(init)(cmp);
                FN(insert)(&u, MK(x));
                mu.insert(x);
                IT r = P(range)(a, i, j);
                FN(copy_range)(&r, &u);
                mu.insert(v.begin(), v.end());
            }
            P(check_free)(&u, mu);
            break;
        }
        case 21: // includes, includes_range (2-way only)
        {
            if (!two_way)
                break;
            FUZZ_ASSERT(FN(includes)(a, b) == std::includes(ma.begin(), ma.end(), mb.begin(), mb.end()));
            IT r1 = P(range)(a, i, j);
            IT r2 = P(range)(b, k, l);
            vec v1 = sub(ma, i, j), v2 = sub(mb, k, l);
            FUZZ_ASSERT(FN(includes_range)(&r1, &r2) == std::includes(v1.begin(), v1.end(), v2.begin(), v2.end()));
            break;
        }
        case 22: // difference_range, symmetric_difference_range (2-way only)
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
        case 23: // mismatch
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
        case 24: // lexicographical_compare (2-way only)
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
        case 25: // search, search_range, find_end, find_end_range
        {
            CT *s = x & 2 ? a : b;
            model &ms = x & 2 ? ma : mb;
            size_t si = x & 2 ? fuzz_index(in, na + 1) : k;
            size_t sl = si + fuzz_index(in, ms.size() - si + 1);
            IT r2 = P(range)(s, si, sl);
            vec v2 = sub(ms, si, sl);
            vec v1 = sub(ma, i, j), va(ma.begin(), ma.end());
            switch (x & 5)
            {
            case 0:
            {
                IT it = FN(search)(a, &r2);
                auto f = std::search(va.begin(), va.end(), v2.begin(), v2.end());
                FUZZ_ASSERT(P(idx)(a, &it) == (size_t)(f - va.begin()));
                break;
            }
            case 1:
            {
                IT r1 = P(range)(a, i, j);
                bool found = FN(search_range)(&r1, &r2);
                auto f = std::search(v1.begin(), v1.end(), v2.begin(), v2.end());
                FUZZ_ASSERT(found == (!v1.empty() && f != v1.end()));
                if (found)
                    FUZZ_ASSERT(P(idx)(a, &r1) == i + (size_t)(f - v1.begin()));
                break;
            }
            case 4:
            {
                IT it = FN(find_end)(a, &r2);
                auto f = std::find_end(va.begin(), va.end(), v2.begin(), v2.end());
                FUZZ_ASSERT(P(idx)(a, &it) == (size_t)(f - va.begin()));
                break;
            }
            default:
            {
                IT r1 = P(range)(a, i, j);
                IT it = FN(find_end_range)(&r1, &r2);
                auto f = std::find_end(v1.begin(), v1.end(), v2.begin(), v2.end());
                FUZZ_ASSERT(FI(done)(&it) ? f == v1.end() : P(idx)(a, &it) == i + (size_t)(f - v1.begin()));
                break;
            }
            }
            break;
        }
        case 26: // search_n, search_n_range, adjacent_find, adjacent_find_range, equal_value
        {
            size_t n = (size_t)(i & 3);
            vec v1 = sub(ma, i, j), va(ma.begin(), ma.end());
            IT it = FN(search_n)(a, n, MK(x));
            auto f = std::search_n(va.begin(), va.end(), (long)n, x);
            FUZZ_ASSERT(P(idx)(a, &it) == (size_t)(f - va.begin()));
            IT r = P(range)(a, i, j);
            IT *pr = FN(search_n_range)(&r, n, MK(x));
            f = std::search_n(v1.begin(), v1.end(), (long)n, x);
            FUZZ_ASSERT(FI(done)(pr) ? f == v1.end() : P(idx)(a, pr) == i + (size_t)(f - v1.begin()));
            it = FN(adjacent_find)(a);
            FUZZ_ASSERT(FI(done)(&it));
            r = P(range)(a, i, j);
            FUZZ_ASSERT(FI(done)(FN(adjacent_find_range)(&r)));
            r = P(range)(a, i, j);
            bool all = !v1.empty() && std::all_of(v1.begin(), v1.end(), [x](int e) { return e == x; });
            FUZZ_ASSERT(FN(equal_value)(&r, MK(x)) == all);
            break;
        }
        case 27: // lower_bound_range, upper_bound_range, binary_search(_range) (2-way only)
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
        case 28: // find_range, find_first_of, find_first_of_range
        {
            vec v1 = sub(ma, i, j), v2 = sub(mb, k, l), va(ma.begin(), ma.end());
            IT r = P(range)(a, i, j);
            TT key = MK(x);
            bool found = FN(find_range)(&r, key);
            TFREE(&key);
            auto f = std::find(v1.begin(), v1.end(), x);
            FUZZ_ASSERT(found == (f != v1.end()));
            if (found)
                FUZZ_ASSERT(V(r.ref) == x);
            IT r2 = P(range)(b, k, l);
            IT it = FN(find_first_of)(a, &r2);
            f = std::find_first_of(va.begin(), va.end(), v2.begin(), v2.end());
            FUZZ_ASSERT(P(idx)(a, &it) == (size_t)(f - va.begin()));
            IT r1 = P(range)(a, i, j);
            r2 = P(range)(b, k, l);
            found = FN(find_first_of_range)(&r1, &r2);
            f = std::find_first_of(v1.begin(), v1.end(), v2.begin(), v2.end());
            FUZZ_ASSERT(found == (f != v1.end()));
            if (found)
                FUZZ_ASSERT(P(idx)(a, &r1) == i + (size_t)(f - v1.begin()));
            break;
        }
        case 29: // transform, transform_it: new sorted sets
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
        case 30: // transform_range, transform_it_range into a third set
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
        case 31: // generate, generate_range: replace by generated values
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
        case 32: // generate_n, generate_n_range: insert n generated values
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
        case 33: // is_sorted, is_sorted_until
        {
            if (!two_way) // generic algorithm.h version: 2-way compare only
                break;
            IT r = P(range)(a, i, j);
            FUZZ_ASSERT(FN(is_sorted)(&r));
            IT first = P(it_at)(a, i), last = P(it_at)(a, j);
            FUZZ_ASSERT(FN(is_sorted_until)(&first, &last)->ref == last.ref);
            break;
        }
        case 34: // init_from, max_size, end, iter_swap of a value with itself
        {
            CT e = FN(init_from)(a);
            FUZZ_ASSERT(FN(equal)(&e, b) == mb.empty());
            FN(insert)(&e, MK(x));
            FN(free)(&e);
            FUZZ_ASSERT(FN(max_size)() > FUZZ_MAX_SIZE);
            IT end = FN(end)(a);
            FUZZ_ASSERT(FI(done)(&end) && P(idx)(a, &end) == na);
            break;
        }
        default: // more inserts, to grow deeper trees
        {
            if (na >= FUZZ_MAX_SIZE)
                break;
            FN(insert)(a, MK(x));
            ma.insert(x);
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
#undef MAXK
#undef IT
#undef BN
#undef FN
#undef FI
#undef P

#endif /* FUZZ_PASS */
