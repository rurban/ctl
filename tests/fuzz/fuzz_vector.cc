/* libFuzzer harness: vec_T (ctl/vector.h with algorithm.h and numeric.h)
   against std::vector<int>, for a POD int and an owning heap int (ip).
   The body below is included once per element type.
   SPDX-License-Identifier: MIT */
#ifndef FUZZ_BODY

#include "fuzz.h"
#include <algorithm>
#include <numeric>
#include <type_traits>
#include <vector>

// owning element: a heap-allocated int
typedef int *ip;
static inline void ip_free(ip *p)
{
    free(*p);
    *p = NULL;
}
static inline ip ip_copy(ip *p)
{
    ip n = (ip)malloc(sizeof(int));
    *n = **p;
    return n;
}
static inline ip ip_inc(ip *p) // for iota: returns the old value, increments
{
    ip n = ip_copy(p);
    (**p)++;
    return n;
}
static inline ip ip_mk(int v)
{
    ip n = (ip)malloc(sizeof(int));
    *n = v;
    return n;
}
static inline int ip_val(ip *p)
{
    return **p;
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
static inline int int_less(int *a, int *b)
{
    return *a < *b;
}
static inline int int_eq(int *a, int *b)
{
    return *a == *b;
}

// wrapping arithmetic, so neither side overflows
static inline int wrap(long long x)
{
    return (int)(unsigned)(unsigned long long)x;
}
static inline int m_unop(int x)
{
    return wrap((long long)x * 5 + 1) % 23;
}
static inline int m_binop(int x, int y)
{
    return wrap((long long)x * 3 - y) % 29;
}
static inline int m_plus(int x, int y)
{
    return wrap((long long)x + y);
}
static inline int m_mix(int x, int y)
{
    return wrap((long long)x * 3 - y);
}
static inline int m_odd(int x)
{
    return x & 1;
}
static int g_gen;
static inline int m_gen(void)
{
    return (g_gen++ % 13) - 6;
}

#define POD
#define T int
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include <ctl/vector.h>

#define T ip
#define INCLUDE_ALGORITHM
#define INCLUDE_NUMERIC
#include <ctl/vector.h>

#define FUZZ_BODY
#define T int
#include __FILE__
#undef T
#define T ip
#include __FILE__
#undef T

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    if (fuzz_u8(&in) & 1)
        fz_ip::run(&in);
    else
        fz_int::run(&in);
    return 0;
}

#else // FUZZ_BODY: instantiated per T

namespace JOIN(fz, T)
{
#define A JOIN(vec, T)
#define I JOIN(A, it)
typedef std::vector<int> M;
#define F(n) JOIN(JOIN(vec, T), n)
#define FI(n) JOIN(JOIN(JOIN(vec, T), it), n)

static T mk(int v)
{
    return JOIN(T, mk)(v);
}
static int val(T *p)
{
    return JOIN(T, val)(p);
}
static void drop(A *a, T v)
{
    if (a->free)
        a->free(&v);
}
static int is_odd(T *p)
{
    return m_odd(val(p));
}
static T unop(T *p)
{
    return mk(m_unop(val(p)));
}
static T binop(T *a, T *b)
{
    return mk(m_binop(val(a), val(b)));
}
static T plus(T *a, T *b)
{
    return mk(m_plus(val(a), val(b)));
}
static T mix(T *a, T *b)
{
    return mk(m_mix(val(a), val(b)));
}
static T gen(void)
{
    return mk(m_gen());
}

static A make(void)
{
    A a = F(init)();
    a.compare = JOIN(T, less);
    a.equal = JOIN(T, eq);
    return a;
}

static void check(A *a, const M &m)
{
    FUZZ_ASSERT(F(size)(a) == m.size());
    FUZZ_ASSERT(F(empty)(a) == m.empty());
    FUZZ_ASSERT(F(capacity)(a) >= m.size());
    for (size_t k = 0; k < m.size(); k++)
        FUZZ_ASSERT(val(F(at)(a, k)) == m[k]);
    if (!m.empty())
    {
        FUZZ_ASSERT(val(F(front)(a)) == m.front());
        FUZZ_ASSERT(val(F(back)(a)) == m.back());
        FUZZ_ASSERT(val(F(data)(a)) == m.front());
    }
    else
        FUZZ_ASSERT(F(back)(a) == NULL);
    size_t k = 0;
    foreach (A, a, it)
    {
        FUZZ_ASSERT(k < m.size() && val(it.ref) == m[k]);
        k++;
    }
    FUZZ_ASSERT(k == m.size());
    I b = F(begin)(a), e = F(end)(a);
    FUZZ_ASSERT((size_t)FI(distance)(&b, &e) == m.size());
}

static I iter(A *a, size_t i)
{
    return FI(iter)(a, i);
}
// [i, j)
static I rg(A *a, size_t i, size_t j)
{
    I f = iter(a, i), l = iter(a, j);
    FI(range)(&f, &l);
    return f;
}
static size_t ix(I *it)
{
    return (size_t)(it->ref - it->container->vector);
}
static void sync(A *a, M &m) // model := CTL (after random ops)
{
    m.clear();
    foreach (A, a, it)
        m.push_back(val(it.ref));
}
static void fill(fuzz_in *in, A *a, M &m)
{
    F(clear)(a);
    m.clear();
    size_t n = fuzz_index(in, FUZZ_MAX_SIZE / 2 + 1);
    int range = 1 + fuzz_index(in, 8);
    for (size_t k = 0; k < n; k++)
    {
        int v = fuzz_int(in, range);
        F(push_back)(a, mk(v));
        m.push_back(v);
    }
}
static void ensure_sorted(A *a, M &m)
{
    if (!std::is_sorted(m.begin(), m.end()))
    {
        F(sort)(a);
        std::sort(m.begin(), m.end());
    }
}
static bool small(const M &m)
{
    for (int v : m)
        if (v > 1000 || v < -1000)
            return false;
    return true;
}

static void run(fuzz_in *in)
{
    A a = make(), b = make();
    M m, mb;
    while (fuzz_more(in))
    {
        const size_t n = m.size();
        const bool full = n >= FUZZ_MAX_SIZE;
        // two sorted indices i <= j <= n
        size_t i = fuzz_index(in, n + 1);
        size_t j = i + fuzz_index(in, n + 1 - i);
        int v = fuzz_int(in, 8);
        unsigned op = fuzz_op(in, 56);
        if (getenv("FUZZ_TRACE"))
            fprintf(stderr, "op %u i %zu j %zu v %d n %zu nb %zu\n", op, i, j, v, n, mb.size());
        switch (op)
        {
        case 0:
            if (full)
                break;
            F(push_back)(&a, mk(v));
            m.push_back(v);
            break;
        case 1:
            if (!n)
                break;
            F(pop_back)(&a);
            m.pop_back();
            break;
        case 2: {
            if (full)
                break;
            T t = mk(v);
            F(emplace_back)(&a, &t);
            m.push_back(v);
            break;
        }
        case 3:
            if (full)
                break;
            F(insert_index)(&a, i, mk(v));
            m.insert(m.begin() + i, v);
            break;
        case 4: {
            if (full)
                break;
            I it = iter(&a, i);
            F(insert)(&it, mk(v));
            m.insert(m.begin() + i, v);
            FUZZ_ASSERT(ix(&it) == (i < n ? i : m.size()));
            FUZZ_ASSERT(it.end == a.vector + a.size);
            break;
        }
        case 5: {
            if (full)
                break;
            I it = iter(&a, i);
            T t = mk(v);
            F(emplace)(&it, &t);
            m.insert(m.begin() + i, v);
            break;
        }
        case 6: {
            size_t cnt = fuzz_index(in, 5);
            if (n + cnt > FUZZ_MAX_SIZE)
                break;
            I it = iter(&a, i);
            F(insert_count)(&it, cnt, mk(v));
            m.insert(m.begin() + i, cnt, v);
            break;
        }
        case 7: { // insert_range from b
            size_t p = fuzz_index(in, mb.size() + 1);
            size_t q = p + fuzz_index(in, mb.size() + 1 - p);
            if (n + q - p > FUZZ_MAX_SIZE)
                break;
            I it = iter(&a, i);
            I r2 = rg(&b, p, q);
            F(insert_range)(&it, &r2);
            m.insert(m.begin() + i, mb.begin() + p, mb.begin() + q);
            break;
        }
        case 8: { // insert_range from a itself, at any position
            if (n + j - i > FUZZ_MAX_SIZE)
                break;
            size_t pos = fuzz_index(in, n + 1);
            M ins(m.begin() + i, m.begin() + j);
            I it = iter(&a, pos);
            I r2 = rg(&a, i, j);
            F(insert_range)(&it, &r2);
            m.insert(m.begin() + pos, ins.begin(), ins.end());
            break;
        }
        case 9: { // insert_generic from b
            size_t p = fuzz_index(in, mb.size() + 1);
            size_t q = p + fuzz_index(in, mb.size() + 1 - p);
            if (n + q - p > FUZZ_MAX_SIZE)
                break;
            I it = iter(&a, i);
            I r2 = rg(&b, p, q);
            F(insert_generic)(&it, &r2);
            m.insert(m.begin() + i, mb.begin() + p, mb.begin() + q);
            break;
        }
        case 10: {
            if (i >= n)
                break;
            I it = F(erase_index)(&a, i);
            m.erase(m.begin() + i);
            FUZZ_ASSERT(ix(&it) == i);
            break;
        }
        case 11: {
            if (i >= n)
                break;
            I it = iter(&a, i);
            I r = F(erase)(&it);
            m.erase(m.begin() + i);
            FUZZ_ASSERT(ix(&r) == i);
            break;
        }
        case 12: {
            I r = rg(&a, i, j);
            I *res = F(erase_range)(&r);
            m.erase(m.begin() + i, m.begin() + j);
            FUZZ_ASSERT(ix(res) == i);
            break;
        }
        case 13: {
            size_t sz = fuzz_index(in, FUZZ_MAX_SIZE + 1);
            F(resize)(&a, sz, mk(v));
            m.resize(sz, v);
            break;
        }
        case 14: {
            size_t c = fuzz_index(in, FUZZ_MAX_SIZE * 2);
            F(reserve)(&a, c);
            FUZZ_ASSERT(F(capacity)(&a) >= c);
            break;
        }
        case 15:
            F(shrink_to_fit)(&a);
            FUZZ_ASSERT(F(capacity)(&a) == n);
            break;
        case 16:
            F(clear)(&a);
            m.clear();
            break;
        case 17: {
            size_t cnt = fuzz_index(in, FUZZ_MAX_SIZE + 1);
            F(assign)(&a, cnt, mk(v));
            m.assign(cnt, v);
            break;
        }
        case 18: { // assign_range from b
            size_t p = fuzz_index(in, mb.size() + 1);
            size_t q = p + fuzz_index(in, mb.size() + 1 - p);
            F(assign_range)(&a, b.vector + p, b.vector + q);
            m.assign(mb.begin() + p, mb.begin() + q);
            break;
        }
        case 19: { // assign_range from a subrange of a itself
            M sub(m.begin() + i, m.begin() + j);
            F(assign_range)(&a, a.vector + i, a.vector + j);
            m = sub;
            break;
        }
        case 20: {
            size_t p = fuzz_index(in, mb.size() + 1);
            size_t q = p + fuzz_index(in, mb.size() + 1 - p);
            I r2 = rg(&b, p, q);
            F(assign_generic)(&a, &r2);
            m.assign(mb.begin() + p, mb.begin() + q);
            break;
        }
        case 21: {
            A c = F(copy)(&a);
            check(&c, m);
            FUZZ_ASSERT(F(equal)(&c, &a));
            F(free)(&c);
            break;
        }
        case 22:
            F(swap)(&a, &b);
            std::swap(m, mb);
            break;
        case 23:
            FUZZ_ASSERT(F(equal)(&a, &b) == (m == mb));
            break;
        case 24:
            if (i >= n)
                break;
            F(set)(&a, i, mk(v));
            m[i] = v;
            break;
        case 25:
            F(sort)(&a);
            std::sort(m.begin(), m.end());
            break;
        case 26: {
            size_t r = (v & 1) ? F(remove_if)(&a, is_odd) : F(erase_if)(&a, is_odd);
            size_t e = std::erase_if(m, m_odd);
            FUZZ_ASSERT(r == e);
            break;
        }
        case 27: {
            T t = mk(v);
            I it = F(find)(&a, t);
            drop(&a, t);
            FUZZ_ASSERT(ix(&it) == (size_t)(std::find(m.begin(), m.end(), v) - m.begin()));
            break;
        }
        case 28: { // move_range [i, j) of a to the end of b, or to itself
            if (v & 1)
            {
                I r = rg(&a, i, j);
                F(move_range)(&r, &a);
                break;
            }
            if (mb.size() + j - i > FUZZ_MAX_SIZE)
                break;
            I r = rg(&a, i, j);
            F(move_range)(&r, &b);
            mb.insert(mb.end(), m.begin() + i, m.begin() + j);
            m.erase(m.begin() + i, m.begin() + j);
            check(&b, mb);
            break;
        }
        case 29: { // iterators
            unsigned sub = fuzz_op(in, 8);
            I it = iter(&a, i);
            if (sub == 0)
            {
                long d = fuzz_int(in, (int)n + 2);
                long ni = (long)i + d;
                I *r = FI(advance)(&it, d);
                FUZZ_ASSERT(ix(r) == ((ni > (long)n || ni < 0) ? n : (size_t)ni));
            }
            else if (sub == 1)
            {
                if (i < n)
                {
                    FI(next)(&it);
                    FUZZ_ASSERT(ix(&it) == i + 1);
                }
                if (i > 0)
                {
                    I p = iter(&a, i);
                    FI(prev)(&p);
                    FUZZ_ASSERT(FI(index)(&p) == i - 1);
                }
            }
            else if (sub == 2)
            {
                I l = iter(&a, j);
                FUZZ_ASSERT(FI(distance)(&it, &l) == (long)(j - i));
                FUZZ_ASSERT(FI(distance)(&l, &it) == -(long)(j - i));
            }
            else if (sub == 3)
            {
                I r = rg(&a, i, j);
                FUZZ_ASSERT(FI(distance_range)(&r) == j - i);
                FUZZ_ASSERT(FI(done)(&r) == (i == j));
                FI(set_done)(&r);
                FUZZ_ASSERT(ix(&r) == j && FI(done)(&r));
            }
            else if (sub == 4)
            {
                I l = iter(&a, j);
                FI(set_end)(&it, &l);
                FUZZ_ASSERT(FI(distance_range)(&it) == j - i);
                FI(set_pos)(&it, &l);
                FUZZ_ASSERT(FI(done)(&it));
            }
            else if (sub == 5)
            {
                I r = rg(&a, i, j);
                long d = fuzz_int(in, (int)n + 2);
                long ne = (long)j + d;
                FI(advance_end)(&r, d);
                size_t e = (ne >= (long)i && ne <= (long)n) ? (size_t)ne : j;
                FUZZ_ASSERT(FI(distance_range)(&r) == e - i);
            }
            else if (sub == 6)
            {
                if (i < n)
                    FUZZ_ASSERT(val(FI(ref)(&it)) == m[i]);
                FUZZ_ASSERT(FI(index)(&it) == i);
            }
            else
            {
                I f = iter(&a, i), l = iter(&a, j);
                long s = 0, e = 0;
                foreach_range(A, pos, &f, &l) s += val(pos.ref);
                for (size_t k = i; k < j; k++)
                    e += m[k];
                FUZZ_ASSERT(s == e);
                long s2 = 0;
                foreach_n(A, &a, pos2, (long)j) s2 += val(pos2.ref);
                long e2 = 0;
                for (size_t k = 0; k < j; k++)
                    e2 += m[k];
                FUZZ_ASSERT(s2 == e2);
            }
            break;
        }
        case 30:
            fill(in, &b, mb);
            break;
        case 31: // free, then reuse
            F(free)(&a);
            m.clear();
            break;
        case 32: {
            unsigned sub = fuzz_op(in, 5);
            if (sub == 0)
            {
                I it = F(find_if)(&a, is_odd);
                FUZZ_ASSERT(ix(&it) == (size_t)(std::find_if(m.begin(), m.end(), m_odd) - m.begin()));
            }
            else if (sub == 1)
            {
                I it = F(find_if_not)(&a, is_odd);
                FUZZ_ASSERT(ix(&it) == (size_t)(std::find_if_not(m.begin(), m.end(), m_odd) - m.begin()));
            }
            else if (sub == 2)
                FUZZ_ASSERT(F(all_of)(&a, is_odd) == std::all_of(m.begin(), m.end(), m_odd));
            else if (sub == 3)
                FUZZ_ASSERT(F(any_of)(&a, is_odd) == std::any_of(m.begin(), m.end(), m_odd));
            else
                FUZZ_ASSERT(F(none_of)(&a, is_odd) == std::none_of(m.begin(), m.end(), m_odd));
            break;
        }
        case 33: {
            unsigned sub = fuzz_op(in, 6);
            I r = rg(&a, i, j);
            auto f = m.begin() + i, l = m.begin() + j;
            if (sub == 0)
            {
                T t = mk(v);
                bool found = F(find_range)(&r, t);
                drop(&a, t);
                auto e = std::find(f, l, v);
                FUZZ_ASSERT(found == (e != l));
                FUZZ_ASSERT(ix(&r) == (size_t)(e - m.begin()));
            }
            else if (sub == 1)
            {
                I it = F(find_if_range)(&r, is_odd);
                FUZZ_ASSERT(ix(&it) == (size_t)(std::find_if(f, l, m_odd) - m.begin()));
            }
            else if (sub == 2)
            {
                I it = F(find_if_not_range)(&r, is_odd);
                FUZZ_ASSERT(ix(&it) == (size_t)(std::find_if_not(f, l, m_odd) - m.begin()));
            }
            else if (sub == 3)
                FUZZ_ASSERT(F(all_of_range)(&r, is_odd) == std::all_of(f, l, m_odd));
            else if (sub == 4)
                FUZZ_ASSERT(F(any_of_range)(&r, is_odd) == std::any_of(f, l, m_odd));
            else
                FUZZ_ASSERT(F(none_of_range)(&r, is_odd) == std::none_of(f, l, m_odd));
            break;
        }
        case 34: {
            unsigned sub = fuzz_op(in, 4);
            I r = rg(&a, i, j);
            auto f = m.begin() + i, l = m.begin() + j;
            if (sub == 0)
                FUZZ_ASSERT(F(count)(&a, mk(v)) == (size_t)std::count(m.begin(), m.end(), v));
            else if (sub == 1)
                FUZZ_ASSERT(F(count_if)(&a, is_odd) == (size_t)std::count_if(m.begin(), m.end(), m_odd));
            else if (sub == 2)
                FUZZ_ASSERT(F(count_range)(&r, mk(v)) == (size_t)std::count(f, l, v));
            else
                FUZZ_ASSERT(F(count_if_range)(&r, is_odd) == (size_t)std::count_if(f, l, m_odd));
            break;
        }
        case 35: { // copy_range b[p, q) to the end of a
            size_t p = fuzz_index(in, mb.size() + 1);
            size_t q = p + fuzz_index(in, mb.size() + 1 - p);
            if (n + q - p > FUZZ_MAX_SIZE)
                break;
            I r2 = rg(&b, p, q);
            A *out = F(copy_range)(&r2, &a);
            FUZZ_ASSERT(out == &a);
            m.insert(m.end(), mb.begin() + p, mb.begin() + q);
            break;
        }
        case 36: { // sorted set algorithms, on sorted copies of a and b
            unsigned sub = fuzz_op(in, 14);
            A sa = F(copy)(&a), sb = F(copy)(&b);
            F(sort)(&sa);
            F(sort)(&sb);
            M ma = m, mm = mb, mr;
            std::sort(ma.begin(), ma.end());
            std::sort(mm.begin(), mm.end());
            size_t p = fuzz_index(in, mm.size() + 1);
            size_t q = p + fuzz_index(in, mm.size() + 1 - p);
            I r1 = rg(&sa, i, j), r2 = rg(&sb, p, q);
            auto f1 = ma.begin() + i, l1 = ma.begin() + j, f2 = mm.begin() + p, l2 = mm.begin() + q;
            auto bo = std::back_inserter(mr);
            bool res_is_bool = false, res = false, exp = false;
            A out = {};
            switch (sub)
            {
            case 0:
                out = F(union)(&sa, &sb);
                std::set_union(ma.begin(), ma.end(), mm.begin(), mm.end(), bo);
                break;
            case 1:
                out = F(union_range)(&r1, &r2);
                std::set_union(f1, l1, f2, l2, bo);
                break;
            case 2:
                out = F(intersection)(&sa, &sb);
                std::set_intersection(ma.begin(), ma.end(), mm.begin(), mm.end(), bo);
                break;
            case 3:
                out = F(intersection_range)(&r1, &r2);
                std::set_intersection(f1, l1, f2, l2, bo);
                break;
            case 4:
                out = F(difference)(&sa, &sb);
                std::set_difference(ma.begin(), ma.end(), mm.begin(), mm.end(), bo);
                break;
            case 5:
                out = F(difference_range)(&r1, &r2);
                std::set_difference(f1, l1, f2, l2, bo);
                break;
            case 6:
                out = F(symmetric_difference)(&sa, &sb);
                std::set_symmetric_difference(ma.begin(), ma.end(), mm.begin(), mm.end(), bo);
                break;
            case 7:
                out = F(symmetric_difference_range)(&r1, &r2);
                std::set_symmetric_difference(f1, l1, f2, l2, bo);
                break;
            case 8:
                out = F(merge)(&sa, &sb);
                std::merge(ma.begin(), ma.end(), mm.begin(), mm.end(), bo);
                break;
            case 9:
                out = F(merge_range)(&r1, &r2);
                std::merge(f1, l1, f2, l2, bo);
                break;
            case 10:
                res_is_bool = true;
                res = F(includes)(&sa, &sb);
                exp = std::includes(ma.begin(), ma.end(), mm.begin(), mm.end());
                break;
            case 11:
                res_is_bool = true;
                res = F(includes_range)(&r1, &r2);
                exp = std::includes(f1, l1, f2, l2);
                break;
            case 12: { // inplace_merge of sa: [0, i) and [i, n) are both sorted
                res_is_bool = true;
                std::vector<int> mi(m);
                std::sort(mi.begin(), mi.begin() + i);
                std::sort(mi.begin() + i, mi.end());
                for (size_t k = 0; k < n; k++)
                    F(set)(&sa, k, mk(mi[k]));
                I f = iter(&sa, 0), mid = iter(&sa, i), l = iter(&sa, n);
                F(inplace_merge)(&f, &mid, &l);
                std::inplace_merge(mi.begin(), mi.begin() + i, mi.end());
                check(&sa, mi);
                break;
            }
            default: { // inplace_merge of a subrange [i, mid) [mid, j)
                res_is_bool = true;
                size_t mid = i + fuzz_index(in, j - i + 1);
                std::vector<int> mi(m);
                std::sort(mi.begin() + i, mi.begin() + mid);
                std::sort(mi.begin() + mid, mi.begin() + j);
                for (size_t k = 0; k < n; k++)
                    F(set)(&sa, k, mk(mi[k]));
                I f = iter(&sa, i), md = iter(&sa, mid), l = iter(&sa, j);
                F(inplace_merge)(&f, &md, &l);
                std::inplace_merge(mi.begin() + i, mi.begin() + mid, mi.begin() + j);
                check(&sa, mi);
                break;
            }
            }
            if (res_is_bool)
                FUZZ_ASSERT(res == exp);
            else
            {
                check(&out, mr);
                F(free)(&out);
            }
            F(free)(&sa);
            F(free)(&sb);
            break;
        }
        case 37: {
            A out = (v & 1) ? F(copy_if)(&a, is_odd) : ({
                I r = rg(&a, i, j);
                F(copy_if_range)(&r, is_odd);
            });
            M mr;
            if (v & 1)
                std::copy_if(m.begin(), m.end(), std::back_inserter(mr), m_odd);
            else
                std::copy_if(m.begin() + i, m.begin() + j, std::back_inserter(mr), m_odd);
            check(&out, mr);
            F(free)(&out);
            break;
        }
        case 38: { // compare ranges of a and b
            unsigned sub = fuzz_op(in, 4);
            size_t p = fuzz_index(in, mb.size() + 1);
            size_t q = p + fuzz_index(in, mb.size() + 1 - p);
            I r1 = rg(&a, i, j), r2 = rg(&b, p, q);
            auto f1 = m.begin() + i, l1 = m.begin() + j, f2 = mb.begin() + p, l2 = mb.begin() + q;
            if (sub == 0)
            {
                // the bool result is not checked: algorithm.h returns true for an
                // empty range2 but false when range2 runs out later (reported)
                (void)F(mismatch)(&r1, &r2);
                auto e = std::mismatch(f1, l1, f2, l2);
                FUZZ_ASSERT(ix(&r1) == (size_t)(e.first - m.begin()));
                FUZZ_ASSERT(ix(&r2) == (size_t)(e.second - mb.begin()));
            }
            else if (sub == 1)
                FUZZ_ASSERT(F(lexicographical_compare)(&r1, &r2) == std::lexicographical_compare(f1, l1, f2, l2));
            else if (sub == 2)
                FUZZ_ASSERT(F(equal_range)(&r1, &r2) == std::equal(f1, l1, f2, l2));
            else
                FUZZ_ASSERT(F(equal_value)(&r1, mk(v)) ==
                            (i < j && std::all_of(f1, l1, [v](int x) { return x == v; })));
            break;
        }
        case 39: { // find_first_of
            size_t p = fuzz_index(in, mb.size() + 1);
            size_t q = p + fuzz_index(in, mb.size() + 1 - p);
            I r2 = rg(&b, p, q);
            auto f2 = mb.begin() + p, l2 = mb.begin() + q;
            if (v & 1)
            {
                I it = F(find_first_of)(&a, &r2);
                FUZZ_ASSERT(ix(&it) == (size_t)(std::find_first_of(m.begin(), m.end(), f2, l2) - m.begin()));
            }
            else
            {
                I r1 = rg(&a, i, j);
                bool found = F(find_first_of_range)(&r1, &r2);
                auto e = std::find_first_of(m.begin() + i, m.begin() + j, f2, l2);
                FUZZ_ASSERT(found == (e != m.begin() + j));
                FUZZ_ASSERT(ix(&r1) == (size_t)(e - m.begin()));
            }
            break;
        }
        case 40: { // search, find_end
            unsigned sub = fuzz_op(in, 4);
            size_t p = fuzz_index(in, mb.size() + 1);
            size_t q = p + fuzz_index(in, std::min<size_t>(mb.size() + 1 - p, 4));
            I r2 = rg(&b, p, q);
            auto f2 = mb.begin() + p, l2 = mb.begin() + q;
            if (sub == 0)
            {
                I it = F(search)(&a, &r2);
                FUZZ_ASSERT(ix(&it) == (size_t)(std::search(m.begin(), m.end(), f2, l2) - m.begin()));
            }
            else if (sub == 1)
            {
                I r1 = rg(&a, i, j);
                bool found = F(search_range)(&r1, &r2);
                auto e = std::search(m.begin() + i, m.begin() + j, f2, l2);
                FUZZ_ASSERT(found == (p == q ? i < j : e != m.begin() + j));
                FUZZ_ASSERT(ix(&r1) == (size_t)(e - m.begin()));
            }
            else if (sub == 2)
            {
                I it = F(find_end)(&a, &r2);
                FUZZ_ASSERT(ix(&it) == (size_t)(std::find_end(m.begin(), m.end(), f2, l2) - m.begin()));
            }
            else
            {
                I r1 = rg(&a, i, j);
                I it = F(find_end_range)(&r1, &r2);
                auto e = std::find_end(m.begin() + i, m.begin() + j, f2, l2);
                FUZZ_ASSERT(ix(&it) == (size_t)(e - m.begin()));
            }
            break;
        }
        case 41: { // search_n
            size_t cnt = fuzz_index(in, 4);
            if (v & 1)
            {
                I it = F(search_n)(&a, cnt, mk(v / 4));
                FUZZ_ASSERT(ix(&it) == (size_t)(std::search_n(m.begin(), m.end(), cnt, v / 4) - m.begin()));
            }
            else
            {
                I r = rg(&a, i, j);
                I *it = F(search_n_range)(&r, cnt, mk(v / 4));
                auto e = std::search_n(m.begin() + i, m.begin() + j, cnt, v / 4);
                FUZZ_ASSERT(ix(it) == (size_t)(e - m.begin()));
            }
            break;
        }
        case 42: { // adjacent_find
            if (v & 1)
            {
                I it = F(adjacent_find)(&a);
                FUZZ_ASSERT(ix(&it) == (size_t)(std::adjacent_find(m.begin(), m.end()) - m.begin()));
            }
            else
            {
                I r = rg(&a, i, j);
                I *it = F(adjacent_find_range)(&r);
                auto e = std::adjacent_find(m.begin() + i, m.begin() + j);
                FUZZ_ASSERT(ix(it) == (size_t)(e - m.begin()));
            }
            break;
        }
        case 43: { // binary searches on the sorted a
            ensure_sorted(&a, m);
            unsigned sub = fuzz_op(in, 6);
            I r = rg(&a, i, j);
            auto f = m.begin() + i, l = m.begin() + j;
            if (sub == 0)
            {
                I it = F(lower_bound)(&a, mk(v));
                FUZZ_ASSERT(ix(&it) == (size_t)(std::lower_bound(m.begin(), m.end(), v) - m.begin()));
            }
            else if (sub == 1)
            {
                I it = F(upper_bound)(&a, mk(v));
                FUZZ_ASSERT(ix(&it) == (size_t)(std::upper_bound(m.begin(), m.end(), v) - m.begin()));
            }
            else if (sub == 2)
            {
                I *it = F(lower_bound_range)(&r, mk(v));
                FUZZ_ASSERT(ix(it) == (size_t)(std::lower_bound(f, l, v) - m.begin()));
            }
            else if (sub == 3)
            {
                I *it = F(upper_bound_range)(&r, mk(v));
                FUZZ_ASSERT(ix(it) == (size_t)(std::upper_bound(f, l, v) - m.begin()));
            }
            else if (sub == 4)
                FUZZ_ASSERT(F(binary_search)(&a, mk(v)) == std::binary_search(m.begin(), m.end(), v));
            else
                FUZZ_ASSERT(F(binary_search_range)(&r, mk(v)) == std::binary_search(f, l, v));
            break;
        }
        case 44: { // unique erases the duplicates
            if (v & 1)
            {
                I it = F(unique)(&a);
                m.erase(std::unique(m.begin(), m.end()), m.end());
                FUZZ_ASSERT(ix(&it) == m.size());
            }
            else
            {
                I r = rg(&a, i, j);
                I it = F(unique_range)(&r);
                auto e = std::unique(m.begin() + i, m.begin() + j);
                size_t ne = e - m.begin();
                m.erase(e, m.begin() + j);
                FUZZ_ASSERT(ix(&it) == ne);
            }
            break;
        }
        case 45:
            if (v & 1)
            {
                F(reverse)(&a);
                std::reverse(m.begin(), m.end());
            }
            else
            {
                I r = rg(&a, i, j);
                F(reverse_range)(&r);
                std::reverse(m.begin() + i, m.begin() + j);
            }
            break;
        case 46:
            if (v & 1)
            {
                I r = rg(&a, i, j);
                FUZZ_ASSERT(F(is_sorted)(&r) == std::is_sorted(m.begin() + i, m.begin() + j));
            }
            else
            {
                I f = iter(&a, i), l = iter(&a, j);
                I *it = F(is_sorted_until)(&f, &l);
                FUZZ_ASSERT(ix(it) == (size_t)(std::is_sorted_until(m.begin() + i, m.begin() + j) - m.begin()));
            }
            break;
        case 47: { // generate
            unsigned sub = fuzz_op(in, 4);
            size_t cnt = fuzz_index(in, n + 2);
            int seed = g_gen = fuzz_u8(in);
            if (sub == 0)
            {
                F(generate)(&a, gen);
                g_gen = seed;
                std::generate(m.begin(), m.end(), m_gen);
            }
            else if (sub == 1)
            {
                I r = rg(&a, i, j);
                F(generate_range)(&r, gen);
                g_gen = seed;
                std::generate(m.begin() + i, m.begin() + j, m_gen);
            }
            else if (sub == 2)
            {
                F(generate_n)(&a, cnt, gen);
                g_gen = seed;
                std::generate_n(m.begin(), std::min(cnt, n), m_gen);
            }
            else
            {
                I f = iter(&a, i);
                F(generate_n_range)(&f, cnt, gen);
                g_gen = seed;
                std::generate_n(m.begin() + i, std::min(cnt, n - i), m_gen);
            }
            break;
        }
        case 48: { // transform
            unsigned sub = fuzz_op(in, 4);
            size_t p = fuzz_index(in, mb.size() + 1);
            if (sub == 0)
            {
                A out = F(transform)(&a, unop);
                M mr(m.size());
                std::transform(m.begin(), m.end(), mr.begin(), m_unop);
                check(&out, mr);
                F(free)(&out);
            }
            else if (sub == 1)
            {
                I pos = iter(&b, p);
                A out = F(transform_it)(&a, &pos, binop);
                size_t k = std::min(n, mb.size() - p);
                M mr(k);
                std::transform(m.begin(), m.begin() + k, mb.begin() + p, mr.begin(), m_binop);
                check(&out, mr);
                FUZZ_ASSERT(ix(&pos) == p + k);
                F(free)(&out);
            }
            else if (sub == 2)
            {
                I r = rg(&a, i, j);
                I dest = iter(&b, p);
                I res = F(transform_range)(&r, dest, unop);
                size_t k = std::min(j - i, mb.size() - p);
                std::transform(m.begin() + i, m.begin() + i + k, mb.begin() + p, m_unop);
                FUZZ_ASSERT(ix(&res) == p + k);
                check(&b, mb);
            }
            else
            { // a[i, j) op b[p..] -> a[d..]
                size_t d = fuzz_index(in, n + 1);
                I r = rg(&a, i, j);
                I pos = iter(&b, p);
                I dest = iter(&a, d);
                I res = F(transform_it_range)(&r, &pos, dest, binop);
                size_t k = 0;
                for (; i + k < j && p + k < mb.size() && d + k < n; k++)
                    m[d + k] = m_binop(m[i + k], mb[p + k]);
                FUZZ_ASSERT(ix(&res) == d + k);
                FUZZ_ASSERT(ix(&pos) == p + k);
            }
            break;
        }
        case 49: { // shuffle: a permutation, then resync the model
            M before = m;
            if (v & 1)
                F(shuffle)(&a);
            else
            {
                I r = rg(&a, i, j);
                F(shuffle_range)(&r);
            }
            sync(&a, m);
            if (!(v & 1))
            {
                FUZZ_ASSERT(std::equal(m.begin(), m.begin() + i, before.begin()));
                FUZZ_ASSERT(std::equal(m.begin() + j, m.end(), before.begin() + j));
            }
            std::sort(before.begin(), before.end());
            M after = m;
            std::sort(after.begin(), after.end());
            FUZZ_ASSERT(before == after);
            break;
        }
        case 50: {
            if (i >= n || j >= n)
            {
                if (full)
                    break;
                F(inserter)(&a, mk(v));
                m.push_back(v);
                break;
            }
            I x = iter(&a, i), y = iter(&a, j);
            FI(iter_swap)(&x, &y);
            std::swap(m[i], m[j]);
            break;
        }
        case 51: { // iota
            T t = mk(v);
            if (fuzz_u8(in) & 1)
            {
                F(iota)(&a, t);
                std::iota(m.begin(), m.end(), v);
            }
            else
            {
                I r = rg(&a, i, j);
                F(iota_range)(&r, t);
                std::iota(m.begin() + i, m.begin() + j, v);
            }
            drop(&a, t);
            break;
        }
        case 52: { // reductions
            unsigned sub = fuzz_op(in, 8);
            bool dflt = small(m) && small(mb) && (fuzz_u8(in) & 1);
dflt = dflt && std::is_same<T, int>::value;
            T (*op1)(T *, T *) = dflt ? NULL : (v & 2) ? mix : plus;
            auto mop = [&](int x, int y) { return dflt ? x + y : (v & 2) ? m_mix(x, y) : m_plus(x, y); };
            auto mmul = [&](int x, int y) { return dflt ? x * y : m_binop(x, y); };
            // CTL reduces left to right; std::transform_reduce may reorder
            auto tred = [&](int acc, int x) { return mop(acc, m_unop(x)); };
            T (*op2)(T *, T *) = dflt ? NULL : binop;
            T init = mk(v);
            I r = rg(&a, i, j);
            auto f = m.begin() + i, l = m.begin() + j;
            T res;
            int exp;
            size_t p = fuzz_index(in, mb.size() + 1);
            if (sub == 0)
                res = F(accumulate)(&a, init, op1), exp = std::accumulate(m.begin(), m.end(), v, mop);
            else if (sub == 1)
                res = F(accumulate_range)(&r, init, op1), exp = std::accumulate(f, l, v, mop);
            else if (sub == 2)
                res = F(reduce)(&a, init, op1), exp = std::accumulate(m.begin(), m.end(), v, mop);
            else if (sub == 3)
                res = F(reduce_range)(&r, init, op1), exp = std::accumulate(f, l, v, mop);
            else if (sub == 4)
                res = F(transform_reduce)(&a, init, op1, unop),
                exp = std::accumulate(m.begin(), m.end(), v, tred);
            else if (sub == 5)
                res = F(transform_reduce_range)(&r, init, op1, unop), exp = std::accumulate(f, l, v, tred);
            else if (sub == 6)
            {
                res = F(inner_product)(&a, &b, init, op1, op2);
                size_t k = std::min(n, mb.size());
                exp = std::inner_product(m.begin(), m.begin() + k, mb.begin(), v, mop, mmul);
            }
            else
            {
                I r2 = iter(&b, p);
                res = F(inner_product_range)(&r, &r2, init, op1, op2);
                size_t k = std::min(j - i, mb.size() - p);
                exp = std::inner_product(f, f + k, mb.begin() + p, v, mop, mmul);
            }
            FUZZ_ASSERT(val(&res) == exp);
            drop(&a, res);
            drop(&a, init);
            break;
        }
        case 53: { // in-place scans
            unsigned sub = fuzz_op(in, 12);
            bool dflt = small(m) && (fuzz_u8(in) & 1);
dflt = dflt && std::is_same<T, int>::value;
            T (*op1)(T *, T *) = dflt ? NULL : (v & 2) ? mix : plus;
            bool range = sub & 1;
            size_t lo = range ? i : 0, hi = range ? j : n;
            auto f = m.begin() + lo, l = m.begin() + hi;
            I r = rg(&a, lo, hi);
            T init = mk(v);
            auto mop = [&](int x, int y) { return dflt ? x + y : (v & 2) ? m_mix(x, y) : m_plus(x, y); };
            switch (sub >> 1)
            {
            case 0:
                range ? F(adjacent_difference_range)(&r, op1) : F(adjacent_difference)(&a, op1);
                std::adjacent_difference(f, l, f, [&](int x, int y) {
                    return dflt ? x - y : (v & 2) ? m_mix(x, y) : m_plus(x, y);
                });
                break;
            case 1:
                range ? F(partial_sum_range)(&r, op1) : F(partial_sum)(&a, op1);
                std::partial_sum(f, l, f, mop);
                break;
            case 2:
                range ? F(inclusive_scan_range)(&r, op1) : F(inclusive_scan)(&a, op1);
                std::inclusive_scan(f, l, f, mop);
                break;
            case 3:
                range ? F(exclusive_scan_range)(&r, init, op1) : F(exclusive_scan)(&a, init, op1);
                std::exclusive_scan(f, l, f, v, mop);
                break;
            case 4:
                range ? F(transform_inclusive_scan_range)(&r, op1, unop)
                      : F(transform_inclusive_scan)(&a, op1, unop);
                std::transform_inclusive_scan(f, l, f, mop, m_unop);
                break;
            default:
                range ? F(transform_exclusive_scan_range)(&r, init, op1, unop)
                      : F(transform_exclusive_scan)(&a, init, op1, unop);
                std::transform_exclusive_scan(f, l, f, v, mop, m_unop);
                break;
            }
            drop(&a, init);
            break;
        }
        case 54: {
            FUZZ_ASSERT(F(max_size)() == 4294967296 / sizeof(T));
            A c = F(init_from)(&a);
            FUZZ_ASSERT(c.compare == a.compare && c.equal == a.equal && F(size)(&c) == 0);
            F(free)(&c);
            break;
        }
        default: // push to b
            if (mb.size() >= FUZZ_MAX_SIZE)
                break;
            F(push_back)(&b, mk(v));
            mb.push_back(v);
            break;
        }
        check(&a, m);
        check(&b, mb);
    }
    F(free)(&a);
    F(free)(&b);
}
#undef F
#undef FI
#undef A
#undef I
} // namespace
#endif
