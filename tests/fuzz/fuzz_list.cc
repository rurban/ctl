/* libFuzzer harness for ctl/list.h against std::list.
   The body below is instantiated twice via self-include: for the POD int
   and for the heap-allocated ip (int *) with copy/free, selected by the
   first input byte.
   SPDX-License-Identifier: MIT */
#ifndef FUZZ_BODY

#include <assert.h>
#include "fuzz.h"
#include <algorithm>
#include <list>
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

static int g_gen;
static inline int gen_val(int c)
{
    return c % 11 - 5;
}
static inline int uop(int x)
{
    return (x * 3 + 1) % 17;
}
static inline int bop(int x, int y)
{
    return (x + y) % 13;
}
static inline bool odd(int x)
{
    return x % 2 != 0;
}
static inline bool neg(int x)
{
    return x < 0;
}
static int int_is_odd(int *p)
{
    return odd(*p);
}
static int int_is_neg(int *p)
{
    return neg(*p);
}
static int int_gen(void)
{
    return gen_val(g_gen++);
}
static int int_unop(int *p)
{
    return uop(*p);
}
static int int_binop(int *a, int *b)
{
    return bop(*a, *b);
}
static int ip_is_odd(ip *p)
{
    return odd(**p);
}
static int ip_is_neg(ip *p)
{
    return neg(**p);
}
static ip ip_gen(void)
{
    return ip_mk(gen_val(g_gen++));
}
static ip ip_unop(ip *p)
{
    return ip_mk(uop(**p));
}
static ip ip_binop(ip *a, ip *b)
{
    return ip_mk(bop(**a, **b));
}

#define USE_INTERNAL_VERIFY
#define POD
#define T int
#define INCLUDE_ALGORITHM
#include <ctl/list.h>

#define T ip
#define INCLUDE_ALGORITHM
#include <ctl/list.h>

typedef std::list<int> S;
typedef std::vector<int> V;

static inline S::iterator nth(S &s, size_t i)
{
    return std::next(s.begin(), (long)i);
}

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
    g_gen = 0;
    if (fuzz_u8(&in) & 1)
        run_ip(&in);
    else
        run_int(&in);
    return 0;
}

#else // FUZZ_BODY: instantiated per FT

#define FA JOIN(list, FT)
#define FI JOIN(FA, it)
#define FB JOIN(FA, node)
#define M(n) JOIN(FA, n)
#define IT(n) JOIN(FI, n)
#define F(n) JOIN(FT, n)
#define VAL(p) F(val)(p)
#define MK(v) F(mk)(v)
#define MAXN ((size_t)FUZZ_MAX_SIZE)
#define IDX(it) IT(index)(it)

static FI JOIN(FA, fz_at)(FA *c, size_t i)
{
    FI it = M(begin)(c);
    IT(advance)(&it, (long)i);
    return it;
}

// the range [i, j) of c
static FI JOIN(FA, fz_range)(FA *c, size_t i, size_t j)
{
    FI f = JOIN(FA, fz_at)(c, i);
    FI l = JOIN(FA, fz_at)(c, j);
    IT(range)(&f, &l);
    return f;
}

static void JOIN(FA, fz_check)(FA *c, const S &s)
{
    M(verify)(c);
    FUZZ_ASSERT(M(size)(c) == s.size());
    FUZZ_ASSERT(!!M(empty)(c) == s.empty());
    auto si = s.begin();
    foreach (FA, c, it)
    {
        FUZZ_ASSERT(si != s.end());
        FUZZ_ASSERT(VAL(it.ref) == *si);
        ++si;
    }
    FUZZ_ASSERT(si == s.end());
    if (!s.empty())
    {
        FUZZ_ASSERT(VAL(M(front)(c)) == s.front());
        FUZZ_ASSERT(VAL(M(back)(c)) == s.back());
    }
    else
        FUZZ_ASSERT(M(front)(c) == NULL && M(back)(c) == NULL);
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

// replace the contents of c by v
static void JOIN(FA, fz_load)(FA *c, const V &v)
{
    M(clear)(c);
    for (int x : v)
        M(push_back)(c, MK(x));
}

static void JOIN(run, FT)(fuzz_in *in)
{
    FA a = M(init)();
    FA b = M(init)();
    JOIN(FA, fz_setcmp)(&a);
    JOIN(FA, fz_setcmp)(&b);
    S sa, sb;
    enum
    {
        PUSH_BACK,
        PUSH_FRONT,
        POP_BACK,
        POP_FRONT,
        INSERT,
        EMPLACE,
        INSERT_COUNT,
        INSERT_RANGE,
        INSERT_GENERIC,
        EMPLACE_FRONT,
        EMPLACE_BACK,
        ERASE,
        ERASE_NODE,
        ERASE_RANGE,
        ERASE_GENERIC,
        RESIZE,
        ASSIGN,
        ASSIGN_RANGE,
        ASSIGN_GENERIC,
        CLEAR,
        REVERSE,
        REMOVE,
        REMOVE_IF,
        ERASE_IF,
        SWAP,
        COPY_EQUAL,
        SPLICE,
        SPLICE_IT,
        SPLICE_RANGE,
        TRANSFER,
        NODE_SWAP,
        MOVE_RANGE,
        LIST_MERGE,
        SORT,
        UNIQUE,
        UNIQUE_RANGE,
        FIND,
        SHUFFLE,
        ITER_WALK,
        ITER_ADVANCE,
        B_OPS,
        // INCLUDE_ALGORITHM
        INSERTER,
        FIND_IF,
        ALL_ANY_NONE,
        FIND_RANGE,
        FIND_IF_RANGE,
        ALL_ANY_NONE_RANGE,
        ITER_SWAP,
        COPY_RANGE,
        SET_OPS,
        SET_OPS_RANGE,
        MERGE_RANGE,
        INCLUDES,
        IS_SORTED,
        GENERATE,
        GENERATE_N,
        TRANSFORM,
        TRANSFORM_IT,
        TRANSFORM_RANGE,
        TRANSFORM_IT_RANGE,
        COPY_IF,
        INPLACE_MERGE,
        COUNT,
        COUNT_IF,
        MISMATCH,
        LEXICOGRAPHICAL_COMPARE,
        FIND_FIRST_OF,
        SEARCH,
        FIND_END,
        EQUAL_RANGE,
        SEARCH_N,
        ADJACENT_FIND,
        EQUAL_VALUE,
        BOUNDS,
        REVERSE_RANGE,
        NOPS
    };
    while (fuzz_more(in))
    {
        const unsigned op = fuzz_op(in, NOPS);
        const size_t n = sa.size();
        V va(sa.begin(), sa.end()), vb(sb.begin(), sb.end());
        switch (op)
        {
        case PUSH_BACK:
        case PUSH_FRONT:
        case INSERTER: {
            int v = fuzz_int(in, 8);
            if (n >= MAXN)
                break;
            if (op == PUSH_FRONT)
            {
                M(push_front)(&a, MK(v));
                sa.push_front(v);
            }
            else
            {
                if (op == PUSH_BACK)
                    M(push_back)(&a, MK(v));
                else
                    M(inserter)(&a, MK(v));
                sa.push_back(v);
            }
            break;
        }
        case POP_BACK:
            if (n)
            {
                M(pop_back)(&a);
                sa.pop_back();
            }
            break;
        case POP_FRONT:
            if (n)
            {
                M(pop_front)(&a);
                sa.pop_front();
            }
            break;
        case INSERT:
        case EMPLACE: {
            size_t i = fuzz_index(in, n + 1);
            int v = fuzz_int(in, 8);
            if (n >= MAXN)
                break;
            FI it = JOIN(FA, fz_at)(&a, i);
            FI *r;
            if (op == INSERT)
                r = M(insert)(&it, MK(v));
            else
            {
                FT t = MK(v); // emplace copies
                r = M(emplace)(&it, &t);
                F(drop)(&t);
            }
            sa.insert(nth(sa, i), v);
            // pos points to the new element
            FUZZ_ASSERT(r == &it && IDX(&it) == i && VAL(it.ref) == v);
            break;
        }
        case INSERT_COUNT: {
            size_t i = fuzz_index(in, n + 1);
            size_t c = fuzz_index(in, 9);
            int v = fuzz_int(in, 8);
            if (n + c > MAXN)
                break;
            FI it = JOIN(FA, fz_at)(&a, i);
            FUZZ_ASSERT(M(insert_count)(&it, c, MK(v)) == &it);
            sa.insert(nth(sa, i), c, v);
            // pos points to the first inserted, or stays
            FUZZ_ASSERT(IDX(&it) == i);
            break;
        }
        case INSERT_RANGE:
        case INSERT_GENERIC: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = fuzz_index(in, sb.size() + 1);
            size_t k = j + fuzz_index(in, sb.size() - j + 1);
            if (n + k - j > MAXN)
                break;
            FI it = JOIN(FA, fz_at)(&a, i);
            FI r = JOIN(FA, fz_range)(&b, j, k);
            if (op == INSERT_RANGE)
            {
                FUZZ_ASSERT(M(insert_range)(&it, &r) == &it);
                FUZZ_ASSERT(IDX(&it) == i);
            }
            else
                M(insert_generic)(&it, &r);
            sa.insert(nth(sa, i), nth(sb, j), nth(sb, k));
            break;
        }
        case EMPLACE_FRONT:
        case EMPLACE_BACK: {
            int v = fuzz_int(in, 8);
            if (n >= MAXN)
                break;
            FT t = MK(v); // copied
            if (op == EMPLACE_FRONT)
            {
                FUZZ_ASSERT(M(emplace_front)(&a, &t) == a.head);
                sa.push_front(v);
            }
            else
            {
                FUZZ_ASSERT(M(emplace_back)(&a, &t) == a.tail);
                sa.push_back(v);
            }
            F(drop)(&t);
            break;
        }
        case ERASE:
        case ERASE_NODE: {
            size_t i = fuzz_index(in, n);
            if (!n)
                break;
            FI it = JOIN(FA, fz_at)(&a, i);
            if (op == ERASE)
                M(erase)(&it);
            else
                M(erase_node)(&a, it.node);
            sa.erase(nth(sa, i));
            break;
        }
        case ERASE_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            M(erase_range)(&r);
            sa.erase(nth(sa, i), nth(sa, j));
            break;
        }
        case ERASE_GENERIC: {
            size_t j = fuzz_index(in, sb.size() + 1);
            size_t k = j + fuzz_index(in, sb.size() - j + 1);
            FI r = JOIN(FA, fz_range)(&b, j, k);
            M(erase_generic)(&a, &r);
            for (size_t x = j; x < k; x++)
                sa.remove(vb[x]);
            break;
        }
        case RESIZE:
        case ASSIGN: {
            size_t c = fuzz_index(in, MAXN + 1);
            int v = fuzz_int(in, 8);
            if (op == RESIZE)
            {
                M(resize)(&a, c, MK(v));
                sa.resize(c, v);
            }
            else
            {
                M(assign)(&a, c, MK(v));
                sa.assign(c, v);
            }
            break;
        }
        case ASSIGN_RANGE: {
            size_t c = fuzz_index(in, 9);
            FT arr[8];
            S s;
            for (size_t i = 0; i < c; i++)
            {
                int v = fuzz_int(in, 8);
                arr[i] = MK(v);
                s.push_back(v);
            }
            M(assign_range)(&a, arr, arr + c);
            for (size_t i = 0; i < c; i++)
                F(drop)(&arr[i]);
            sa = s;
            break;
        }
        case ASSIGN_GENERIC: {
            size_t j = fuzz_index(in, sb.size() + 1);
            size_t k = j + fuzz_index(in, sb.size() - j + 1);
            FI r = JOIN(FA, fz_range)(&b, j, k);
            M(assign_generic)(&a, &r);
            sa.assign(nth(sb, j), nth(sb, k));
            break;
        }
        case CLEAR:
            M(clear)(&a);
            sa.clear();
            break;
        case REVERSE:
            M(reverse)(&a);
            sa.reverse();
            break;
        case REMOVE: {
            int v = fuzz_int(in, 8);
            size_t r = M(remove)(&a, MK(v)); // consumes the value
            size_t before = sa.size();
            sa.remove(v);
            FUZZ_ASSERT(r == before - sa.size());
            break;
        }
        case REMOVE_IF: {
            size_t r = M(remove_if)(&a, F(is_odd));
            size_t before = sa.size();
            sa.remove_if(odd);
            FUZZ_ASSERT(r == before - sa.size());
            break;
        }
        case ERASE_IF: {
            size_t r = M(erase_if)(&a, F(is_neg));
            size_t before = sa.size();
            sa.remove_if(neg);
            FUZZ_ASSERT(r == before - sa.size());
            break;
        }
        case SWAP:
            M(swap)(&a, &b);
            std::swap(sa, sb);
            break;
        case COPY_EQUAL: {
            FA c = M(copy)(&a);
            JOIN(FA, fz_check)(&c, sa);
            FUZZ_ASSERT(M(equal)(&c, &a));
            FUZZ_ASSERT(!!M(equal)(&a, &b) == (sa == sb));
            FA e = M(init_from)(&a);
            FUZZ_ASSERT(M(empty)(&e) && e.compare == a.compare && e.equal == a.equal);
            if (fuzz_u8(in) & 1)
            {
                M(free)(&b);
                FUZZ_ASSERT(b.compare == a.compare); // free keeps the methods
                b = c;
                sb = sa;
            }
            else
                M(free)(&c);
            break;
        }
        case SPLICE: {
            size_t i = fuzz_index(in, n + 1);
            if (n + sb.size() > MAXN)
                break;
            FI it = JOIN(FA, fz_at)(&a, i);
            M(splice)(&it, &b);
            sa.splice(nth(sa, i), sb);
            break;
        }
        case SPLICE_IT: {
            size_t i = fuzz_index(in, n + 1);
            size_t k = fuzz_index(in, sb.size());
            if (sb.empty() || n >= MAXN)
                break;
            FI it = JOIN(FA, fz_at)(&a, i);
            FI f2 = JOIN(FA, fz_at)(&b, k);
            M(splice_it)(&it, &f2);
            sa.splice(nth(sa, i), sb, nth(sb, k));
            break;
        }
        case SPLICE_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t k = fuzz_index(in, sb.size() + 1);
            size_t l = k + fuzz_index(in, sb.size() - k + 1);
            if (n + l - k > MAXN)
                break;
            FI it = JOIN(FA, fz_at)(&a, i);
            FI r2 = JOIN(FA, fz_range)(&b, k, l);
            M(splice_range)(&it, &r2);
            sa.splice(nth(sa, i), sb, nth(sb, k), nth(sb, l));
            break;
        }
        case TRANSFER: {
            // transfer_before/after b's k-th node to a
            bool after = fuzz_u8(in) & 1;
            size_t i = fuzz_index(in, after ? n : n + 1);
            size_t k = fuzz_index(in, sb.size());
            if (sb.empty() || n >= MAXN)
                break;
            FB *pos = JOIN(FA, fz_at)(&a, i).node;
            FB *node = JOIN(FA, fz_at)(&b, k).node;
            if (after)
            {
                M(transfer_after)(&a, &b, pos, node);
                sa.splice(n ? nth(sa, i + 1) : sa.end(), sb, nth(sb, k));
            }
            else
            {
                M(transfer_before)(&a, &b, pos, node);
                sa.splice(nth(sa, i), sb, nth(sb, k));
            }
            break;
        }
        case NODE_SWAP: {
            // list iter_swap swaps the nodes, also across lists
            bool other = fuzz_u8(in) & 1;
            size_t i = fuzz_index(in, n);
            S &s2 = other ? sb : sa;
            size_t k = fuzz_index(in, s2.size());
            if (!n || s2.empty())
                break;
            FI x = JOIN(FA, fz_at)(&a, i);
            FI y = JOIN(FA, fz_at)(other ? &b : &a, k);
            FB *nx = x.node, *ny = y.node;
            M(iter_swap)(&x, &y);
            std::swap(*nth(sa, i), *nth(s2, k));
            FUZZ_ASSERT(x.node == ny && y.node == nx);
            break;
        }
        case MOVE_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            if (sb.size() + j - i > MAXN)
                break;
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(move_range)(&r, &b) == &b);
            sb.splice(sb.end(), sa, nth(sa, i), nth(sa, j));
            break;
        }
        case LIST_MERGE: {
            if (n + sb.size() > MAXN)
                break;
            M(sort)(&a);
            M(sort)(&b);
            sa.sort();
            sb.sort();
            M(merge)(&a, &b);
            sa.merge(sb);
            break;
        }
        case SORT:
            M(sort)(&a);
            sa.sort();
            break;
        case UNIQUE:
            M(unique)(&a);
            sa.unique();
            break;
        case UNIQUE_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FI it = M(unique_range)(&r);
            auto e = std::unique(va.begin() + i, va.begin() + j);
            size_t ne = e - va.begin();
            va.erase(e, va.begin() + j);
            sa.assign(va.begin(), va.end());
            // returns the new end of the range
            FUZZ_ASSERT(IDX(&it) == ne);
            break;
        }
        case FIND: {
            int v = fuzz_int(in, 8);
            FT key = MK(v);
            FI it = M(find)(&a, key); // does not consume the key
            F(drop)(&key);
            size_t idx = std::find(va.begin(), va.end(), v) - va.begin();
            FUZZ_ASSERT(IDX(&it) == idx);
            FUZZ_ASSERT(!!IT(done)(&it) == (idx == n));
            break;
        }
        case SHUFFLE: {
            M(shuffle)(&a);
            V got;
            foreach (FA, &a, it)
                got.push_back(VAL(it.ref));
            V x = va, y = got;
            std::sort(x.begin(), x.end());
            std::sort(y.begin(), y.end());
            FUZZ_ASSERT(x == y);
            sa.assign(got.begin(), got.end());
            break;
        }
        case ITER_WALK: {
            FI e = M(end)(&a);
            FI bg = M(begin)(&a);
            FUZZ_ASSERT(IT(distance)(&bg, &e) == (long)n);
            FUZZ_ASSERT(IT(distance_range)(&bg) == n);
            FUZZ_ASSERT(IT(done)(&e));
            for (size_t k = n; k > 0; k--)
            {
                IT(prev)(&e);
                FUZZ_ASSERT(IDX(&e) == k - 1);
                FUZZ_ASSERT(VAL(IT(ref)(&e)) == va[k - 1]);
            }
            size_t k = 0;
            for (FI it = M(begin)(&a); !it.vtable.done(&it); it.vtable.next(&it), k++)
                FUZZ_ASSERT(VAL(it.vtable.ref(&it)) == va[k]);
            FUZZ_ASSERT(k == n);
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI p = M(begin)(&a);
            FI q = JOIN(FA, fz_at)(&a, i);
            FI l = JOIN(FA, fz_at)(&a, j);
            IT(set_pos)(&p, &q);
            IT(set_end)(&p, &l);
            FUZZ_ASSERT(IDX(&p) == i && IT(distance_range)(&p) == j - i);
            FUZZ_ASSERT(IT(distance)(&q, &l) == (long)(j - i));
            FUZZ_ASSERT(!!IT(done)(&p) == (i == j));
            IT(set_done)(&p);
            FUZZ_ASSERT(IT(done)(&p) && IDX(&p) == j);
            break;
        }
        case ITER_ADVANCE: {
            size_t i = fuzz_index(in, n + 1);
            long d = fuzz_int(in, 20);
            FI it = JOIN(FA, fz_at)(&a, i);
            FI *r = IT(advance)(&it, d);
            long ni = (long)i + d;
            if (ni < 0)
                FUZZ_ASSERT(r == NULL && IDX(&it) == i);
            else
            {
                FUZZ_ASSERT(r == &it);
                if (ni >= (long)n)
                    FUZZ_ASSERT(IT(done)(&it) && IDX(&it) == n);
                else
                    FUZZ_ASSERT(IDX(&it) == (size_t)ni && VAL(it.ref) == va[ni]);
            }
            // advance_end: new end stays within [node, list end]
            size_t e0 = i + fuzz_index(in, n - i + 1);
            FI f = JOIN(FA, fz_range)(&a, i, e0);
            long de = fuzz_int(in, 20);
            IT(advance_end)(&f, de);
            FI t = f;
            t.node = f.end;
            long ne = (long)e0 + de;
            FUZZ_ASSERT(IDX(&t) == ((ne >= (long)i && ne <= (long)n) ? (size_t)ne : e0));
            break;
        }
        case B_OPS: {
            unsigned sub = fuzz_u8(in) % 4;
            int v = fuzz_int(in, 8);
            if (sub == 0 && sb.size() < MAXN)
            {
                M(push_back)(&b, MK(v));
                sb.push_back(v);
            }
            else if (sub == 1 && sb.size() < MAXN)
            {
                M(push_front)(&b, MK(v));
                sb.push_front(v);
            }
            else if (sub == 2 && !sb.empty())
            {
                M(pop_front)(&b);
                sb.pop_front();
            }
            else if (sub == 3)
            {
                M(sort)(&b);
                sb.sort();
            }
            break;
        }
        // INCLUDE_ALGORITHM
        case FIND_IF: {
            FI it = M(find_if)(&a, F(is_odd));
            FUZZ_ASSERT(IDX(&it) == (size_t)(std::find_if(va.begin(), va.end(), odd) - va.begin()));
            it = M(find_if_not)(&a, F(is_odd));
            FUZZ_ASSERT(IDX(&it) == (size_t)(std::find_if_not(va.begin(), va.end(), odd) - va.begin()));
            break;
        }
        case ALL_ANY_NONE:
            FUZZ_ASSERT(M(all_of)(&a, F(is_odd)) == std::all_of(va.begin(), va.end(), odd));
            FUZZ_ASSERT(M(any_of)(&a, F(is_neg)) == std::any_of(va.begin(), va.end(), neg));
            FUZZ_ASSERT(M(none_of)(&a, F(is_odd)) == std::none_of(va.begin(), va.end(), odd));
            break;
        case FIND_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            int v = fuzz_int(in, 8);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FT key = MK(v);
            bool found = M(find_range)(&r, key); // does not consume the key
            F(drop)(&key);
            size_t idx = std::find(va.begin() + i, va.begin() + j, v) - va.begin();
            FUZZ_ASSERT(found == (idx != j));
            FUZZ_ASSERT(IDX(&r) == idx);
            break;
        }
        case FIND_IF_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FI it = M(find_if_range)(&r, F(is_odd));
            FUZZ_ASSERT(IDX(&it) == (size_t)(std::find_if(va.begin() + i, va.begin() + j, odd) - va.begin()));
            r = JOIN(FA, fz_range)(&a, i, j);
            it = M(find_if_not_range)(&r, F(is_odd));
            FUZZ_ASSERT(IDX(&it) == (size_t)(std::find_if_not(va.begin() + i, va.begin() + j, odd) - va.begin()));
            break;
        }
        case ALL_ANY_NONE_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            auto a0 = va.begin() + i, a1 = va.begin() + j;
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(all_of_range)(&r, F(is_odd)) == std::all_of(a0, a1, odd));
            r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(any_of_range)(&r, F(is_neg)) == std::any_of(a0, a1, neg));
            r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(none_of_range)(&r, F(is_odd)) == std::none_of(a0, a1, odd));
            break;
        }
        case ITER_SWAP: {
            // the generic iter_swap swaps the values
            size_t i = fuzz_index(in, n);
            size_t j = fuzz_index(in, n);
            if (!n)
                break;
            FI x = JOIN(FA, fz_at)(&a, i);
            FI y = JOIN(FA, fz_at)(&a, j);
            IT(iter_swap)(&x, &y);
            std::swap(*nth(sa, i), *nth(sa, j));
            break;
        }
        case COPY_RANGE: {
            size_t j = fuzz_index(in, sb.size() + 1);
            size_t k = j + fuzz_index(in, sb.size() - j + 1);
            if (n + k - j > MAXN)
                break;
            FI r = JOIN(FA, fz_range)(&b, j, k);
            FUZZ_ASSERT(M(copy_range)(&r, &a) == &a);
            sa.insert(sa.end(), nth(sb, j), nth(sb, k));
            break;
        }
        case SET_OPS:
        case SET_OPS_RANGE:
        case MERGE_RANGE: {
            unsigned sub = fuzz_u8(in) % 4;
            size_t i = 0, j = n, k = 0, l = sb.size();
            if (op != SET_OPS)
            {
                i = fuzz_index(in, n + 1);
                j = i + fuzz_index(in, n - i + 1);
                k = fuzz_index(in, sb.size() + 1);
                l = k + fuzz_index(in, sb.size() - k + 1);
            }
            M(sort)(&a);
            M(sort)(&b);
            sa.sort();
            sb.sort();
            va.assign(sa.begin(), sa.end());
            vb.assign(sb.begin(), sb.end());
            FI r1 = JOIN(FA, fz_range)(&a, i, j);
            FI r2 = JOIN(FA, fz_range)(&b, k, l);
            FA c;
            S sc;
            auto o = std::back_inserter(sc);
            auto a0 = va.begin() + i, a1 = va.begin() + j, b0 = vb.begin() + k, b1 = vb.begin() + l;
            if (op == MERGE_RANGE)
            {
                c = M(merge_range)(&r1, &r2);
                std::merge(a0, a1, b0, b1, o);
            }
            else if (sub == 0)
            {
                c = op == SET_OPS ? M(union)(&a, &b) : M(union_range)(&r1, &r2);
                std::set_union(a0, a1, b0, b1, o);
            }
            else if (sub == 1)
            {
                c = op == SET_OPS ? M(intersection)(&a, &b) : M(intersection_range)(&r1, &r2);
                std::set_intersection(a0, a1, b0, b1, o);
            }
            else if (sub == 2)
            {
                c = op == SET_OPS ? M(difference)(&a, &b) : M(difference_range)(&r1, &r2);
                std::set_difference(a0, a1, b0, b1, o);
            }
            else
            {
                c = op == SET_OPS ? M(symmetric_difference)(&a, &b) : M(symmetric_difference_range)(&r1, &r2);
                std::set_symmetric_difference(a0, a1, b0, b1, o);
            }
            JOIN(FA, fz_check)(&c, sc);
            M(free)(&c);
            break;
        }
        case INCLUDES: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            size_t k = fuzz_index(in, sb.size() + 1);
            size_t l = k + fuzz_index(in, sb.size() - k + 1);
            M(sort)(&a);
            M(sort)(&b);
            sa.sort();
            sb.sort();
            va.assign(sa.begin(), sa.end());
            vb.assign(sb.begin(), sb.end());
            FUZZ_ASSERT(M(includes)(&a, &b) == std::includes(va.begin(), va.end(), vb.begin(), vb.end()));
            FI r1 = JOIN(FA, fz_range)(&a, i, j);
            FI r2 = JOIN(FA, fz_range)(&b, k, l);
            FUZZ_ASSERT(M(includes_range)(&r1, &r2) ==
                        std::includes(va.begin() + i, va.begin() + j, vb.begin() + k, vb.begin() + l));
            break;
        }
        case IS_SORTED: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(is_sorted)(&r) == std::is_sorted(va.begin() + i, va.begin() + j));
            FI f = JOIN(FA, fz_at)(&a, i);
            FI l = JOIN(FA, fz_at)(&a, j);
            FI *u = M(is_sorted_until)(&f, &l);
            FUZZ_ASSERT(IDX(u) == (size_t)(std::is_sorted_until(va.begin() + i, va.begin() + j) - va.begin()));
            break;
        }
        case GENERATE:
        case GENERATE_N: {
            unsigned sub = fuzz_u8(in) & 1;
            size_t i = 0, j = n;
            if (op == GENERATE && sub)
            {
                i = fuzz_index(in, n + 1);
                j = i + fuzz_index(in, n - i + 1);
                FI r = JOIN(FA, fz_range)(&a, i, j);
                M(generate_range)(&r, F(gen));
            }
            else if (op == GENERATE)
                M(generate)(&a, F(gen));
            else
            {
                size_t c = fuzz_index(in, MAXN + 8);
                if (sub)
                {
                    i = fuzz_index(in, n + 1);
                    FI f = JOIN(FA, fz_at)(&a, i);
                    M(generate_n_range)(&f, c, F(gen));
                }
                else
                    M(generate_n)(&a, c, F(gen));
                j = std::min(n, i + c);
            }
            int g = g_gen - (int)(j - i);
            for (size_t k = i; k < j; k++)
                va[k] = gen_val(g++);
            sa.assign(va.begin(), va.end());
            break;
        }
        case TRANSFORM: {
            FA c = M(transform)(&a, F(unop));
            S sc;
            for (int x : va)
                sc.push_back(uop(x));
            JOIN(FA, fz_check)(&c, sc);
            M(free)(&c);
            break;
        }
        case TRANSFORM_IT: {
            size_t k = fuzz_index(in, sb.size() + 1);
            FI pos = JOIN(FA, fz_at)(&b, k);
            FA c = M(transform_it)(&a, &pos, F(binop));
            S sc;
            for (size_t x = 0; x < n && k + x < vb.size(); x++)
                sc.push_back(bop(va[x], vb[k + x]));
            JOIN(FA, fz_check)(&c, sc);
            M(free)(&c);
            break;
        }
        case TRANSFORM_RANGE: {
            // in place in a, or into b
            bool inplace = fuzz_u8(in) & 1;
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            V &dv = inplace ? va : vb;
            size_t k = fuzz_index(in, dv.size() + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FI d = JOIN(FA, fz_at)(inplace ? &a : &b, k);
            FI e = M(transform_range)(&r, d, F(unop));
            for (size_t x = i; x < j && k < dv.size(); x++)
                dv[k++] = uop(va[x]);
            FUZZ_ASSERT(IDX(&e) == k);
            sa.assign(va.begin(), va.end());
            sb.assign(vb.begin(), vb.end());
            break;
        }
        case TRANSFORM_IT_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            size_t p = fuzz_index(in, sb.size() + 1);
            size_t k = fuzz_index(in, sb.size() + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FI pos = JOIN(FA, fz_at)(&b, p);
            FI d = JOIN(FA, fz_at)(&b, k);
            FI e = M(transform_it_range)(&r, &pos, d, F(binop));
            for (size_t x = i; x < j && p < vb.size() && k < vb.size(); x++)
            {
                int v = bop(va[x], vb[p++]);
                vb[k++] = v;
            }
            FUZZ_ASSERT(IDX(&e) == k);
            sb.assign(vb.begin(), vb.end());
            break;
        }
        case COPY_IF: {
            FA c;
            S sc;
            if (fuzz_u8(in) & 1)
            {
                size_t i = fuzz_index(in, n + 1);
                size_t j = i + fuzz_index(in, n - i + 1);
                FI r = JOIN(FA, fz_range)(&a, i, j);
                c = M(copy_if_range)(&r, F(is_odd));
                std::copy_if(va.begin() + i, va.begin() + j, std::back_inserter(sc), odd);
            }
            else
            {
                c = M(copy_if)(&a, F(is_odd));
                std::copy_if(va.begin(), va.end(), std::back_inserter(sc), odd);
            }
            JOIN(FA, fz_check)(&c, sc);
            M(free)(&c);
            break;
        }
        case INPLACE_MERGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t m = i + fuzz_index(in, n - i + 1);
            size_t j = m + fuzz_index(in, n - m + 1);
            std::sort(va.begin() + i, va.begin() + m);
            std::sort(va.begin() + m, va.begin() + j);
            JOIN(FA, fz_load)(&a, va);
            FI f = JOIN(FA, fz_at)(&a, i);
            FI mid = JOIN(FA, fz_at)(&a, m);
            FI l = JOIN(FA, fz_at)(&a, j);
            M(inplace_merge)(&f, &mid, &l);
            std::inplace_merge(va.begin() + i, va.begin() + m, va.begin() + j);
            sa.assign(va.begin(), va.end());
            break;
        }
        case COUNT:
        case COUNT_IF: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            int v = fuzz_int(in, 8);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            if (op == COUNT)
            {
                FUZZ_ASSERT(M(count)(&a, MK(v)) == (size_t)std::count(va.begin(), va.end(), v));
                FUZZ_ASSERT(M(count_range)(&r, MK(v)) == (size_t)std::count(va.begin() + i, va.begin() + j, v));
            }
            else
            {
                FUZZ_ASSERT(M(count_if)(&a, F(is_odd)) == (size_t)std::count_if(va.begin(), va.end(), odd));
                FUZZ_ASSERT(M(count_if_range)(&r, F(is_neg)) ==
                            (size_t)std::count_if(va.begin() + i, va.begin() + j, neg));
            }
            break;
        }
        case MISMATCH:
        case LEXICOGRAPHICAL_COMPARE:
        case FIND_FIRST_OF:
        case SEARCH:
        case FIND_END:
        case EQUAL_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            size_t k = fuzz_index(in, sb.size() + 1);
            size_t l = k + fuzz_index(in, sb.size() - k + 1);
            bool whole = fuzz_u8(in) & 1;
            FI r1 = JOIN(FA, fz_range)(&a, i, j);
            FI r2 = JOIN(FA, fz_range)(&b, k, l);
            auto a0 = va.begin() + i, a1 = va.begin() + j, b0 = vb.begin() + k, b1 = vb.begin() + l;
            auto w0 = whole ? va.begin() : a0, w1 = whole ? va.end() : a1;
            if (op == MISMATCH)
            {
                bool res = M(mismatch)(&r1, &r2);
                auto p = std::mismatch(a0, a1, b0, b1);
                FUZZ_ASSERT(res == !std::equal(a0, a1, b0, b1));
                FUZZ_ASSERT(IDX(&r1) == (size_t)(p.first - va.begin()));
            }
            else if (op == LEXICOGRAPHICAL_COMPARE)
                FUZZ_ASSERT(M(lexicographical_compare)(&r1, &r2) == std::lexicographical_compare(a0, a1, b0, b1));
            else if (op == FIND_FIRST_OF)
            {
                size_t exp = std::find_first_of(w0, w1, b0, b1) - va.begin();
                if (whole)
                {
                    FI it = M(find_first_of)(&a, &r2);
                    FUZZ_ASSERT(IDX(&it) == exp);
                }
                else
                {
                    bool found = M(find_first_of_range)(&r1, &r2);
                    FUZZ_ASSERT(found == (exp != j));
                    FUZZ_ASSERT(IDX(&r1) == exp);
                }
            }
            else if (op == SEARCH)
            {
                size_t exp = std::search(w0, w1, b0, b1) - va.begin();
                if (whole)
                {
                    FI it = M(search)(&a, &r2);
                    FUZZ_ASSERT(IDX(&it) == exp);
                }
                else
                {
                    bool found = M(search_range)(&r1, &r2);
                    FUZZ_ASSERT(found == (i != j && (exp != j || k == l)));
                    if (found)
                        FUZZ_ASSERT(IDX(&r1) == exp);
                }
            }
            else if (op == FIND_END)
            {
                size_t exp = std::find_end(w0, w1, b0, b1) - va.begin();
                FI it = whole ? M(find_end)(&a, &r2) : M(find_end_range)(&r1, &r2);
                FUZZ_ASSERT(IDX(&it) == exp);
            }
            else
                FUZZ_ASSERT(M(equal_range)(&r1, &r2) == std::equal(a0, a1, b0, b1));
            break;
        }
        case SEARCH_N: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            size_t c = fuzz_index(in, 4);
            int v = fuzz_int(in, 4);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FI *p = M(search_n_range)(&r, c, MK(v));
            FUZZ_ASSERT(IDX(p) == (size_t)(std::search_n(va.begin() + i, va.begin() + j, c, v) - va.begin()));
            FI it = M(search_n)(&a, c, MK(v));
            FUZZ_ASSERT(IDX(&it) == (size_t)(std::search_n(va.begin(), va.end(), c, v) - va.begin()));
            break;
        }
        case ADJACENT_FIND: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FI *p = M(adjacent_find_range)(&r);
            FUZZ_ASSERT(IDX(p) == (size_t)(std::adjacent_find(va.begin() + i, va.begin() + j) - va.begin()));
            FI it = M(adjacent_find)(&a);
            FUZZ_ASSERT(IDX(&it) == (size_t)(std::adjacent_find(va.begin(), va.end()) - va.begin()));
            break;
        }
        case EQUAL_VALUE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            int v = fuzz_int(in, 2);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            bool exp = i != j && std::all_of(va.begin() + i, va.begin() + j, [v](int x) { return x == v; });
            FUZZ_ASSERT(M(equal_value)(&r, MK(v)) == exp);
            break;
        }
        case BOUNDS: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            int v = fuzz_int(in, 8);
            M(sort)(&a);
            sa.sort();
            va.assign(sa.begin(), sa.end());
            auto a0 = va.begin() + i, a1 = va.begin() + j;
            FI it = M(lower_bound)(&a, MK(v));
            FUZZ_ASSERT(IDX(&it) == (size_t)(std::lower_bound(va.begin(), va.end(), v) - va.begin()));
            it = M(upper_bound)(&a, MK(v));
            FUZZ_ASSERT(IDX(&it) == (size_t)(std::upper_bound(va.begin(), va.end(), v) - va.begin()));
            FUZZ_ASSERT(M(binary_search)(&a, MK(v)) == std::binary_search(va.begin(), va.end(), v));
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(IDX(M(lower_bound_range)(&r, MK(v))) == (size_t)(std::lower_bound(a0, a1, v) - va.begin()));
            r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(IDX(M(upper_bound_range)(&r, MK(v))) == (size_t)(std::upper_bound(a0, a1, v) - va.begin()));
            r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(binary_search_range)(&r, MK(v)) == std::binary_search(a0, a1, v));
            break;
        }
        case REVERSE_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            M(reverse_range)(&r);
            std::reverse(va.begin() + i, va.begin() + j);
            sa.assign(va.begin(), va.end());
            break;
        }
        }
        JOIN(FA, fz_check)(&a, sa);
        JOIN(FA, fz_check)(&b, sb);
    }
    M(free)(&a);
    M(free)(&b);
}

#undef FA
#undef FI
#undef FB
#undef M
#undef IT
#undef F
#undef VAL
#undef MK
#undef MAXN
#undef IDX

#endif // FUZZ_BODY
