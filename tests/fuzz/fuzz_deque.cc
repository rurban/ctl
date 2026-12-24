/* libFuzzer harness for ctl/deque.h against std::deque.
   The body below is instantiated twice via self-include: for the POD int
   and for the heap-allocated ip (int *) with copy/free, selected by the
   first input byte.
   SPDX-License-Identifier: MIT */
#ifndef FUZZ_BODY

#include <assert.h>
#include "fuzz.h"
#include <algorithm>
#include <deque>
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

#define POD
#define T int
#define INCLUDE_ALGORITHM
#include <ctl/deque.h>

#define T ip
#define INCLUDE_ALGORITHM
#include <ctl/deque.h>

typedef std::deque<int> S;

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

#define FA JOIN(deq, FT)
#define FI JOIN(FA, it)
#define M(n) JOIN(FA, n)
#define IT(n) JOIN(FI, n)
#define F(n) JOIN(FT, n)
#define VAL(p) F(val)(p)
#define MK(v) F(mk)(v)
#define MAXN ((size_t)FUZZ_MAX_SIZE)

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
    FUZZ_ASSERT(M(size)(c) == s.size());
    FUZZ_ASSERT(!!M(empty)(c) == s.empty());
    size_t k = 0;
    foreach (FA, c, it)
    {
        FUZZ_ASSERT(k < s.size());
        FUZZ_ASSERT(VAL(it.ref) == s[k]);
        FUZZ_ASSERT(IT(index)(&it) == k);
        k++;
    }
    FUZZ_ASSERT(k == s.size());
    if (!s.empty())
    {
        FUZZ_ASSERT(VAL(M(front)(c)) == s.front());
        FUZZ_ASSERT(VAL(M(back)(c)) == s.back());
        FUZZ_ASSERT(VAL(M(at)(c, s.size() / 2)) == s[s.size() / 2]);
    }
    else
        FUZZ_ASSERT(M(back)(c) == NULL);
    FUZZ_ASSERT(M(at)(c, s.size()) == NULL);
}

static void JOIN(FA, fz_same)(FA *c, const S &s)
{
    JOIN(FA, fz_check)(c, s);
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

// consume a value owned by the caller
static void JOIN(FA, fz_drop)(FT v)
{
    F(drop)(&v);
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
        AT,
        SET,
        INSERT_INDEX,
        INSERT,
        ERASE_INDEX,
        ERASE,
        ERASE_RANGE,
        INSERT_COUNT,
        INSERT_RANGE,
        INSERT_GENERIC,
        EMPLACE,
        EMPLACE_FRONT,
        EMPLACE_BACK,
        RESIZE,
        ASSIGN,
        ASSIGN_RANGE,
        ASSIGN_GENERIC,
        CLEAR,
        SORT,
        SORT_RANGE,
        RANGED_SORT,
        REMOVE_IF,
        ERASE_IF,
        FIND,
        SWAP,
        COPY_EQUAL,
        MOVE_RANGE,
        ITER_WALK,
        ITER_ADVANCE,
        B_OPS,
        CAPACITY,
        // INCLUDE_ALGORITHM
        FIND_IF,
        ALL_ANY_NONE,
        FIND_RANGE,
        FIND_IF_RANGE,
        ALL_ANY_NONE_RANGE,
        ITER_SWAP,
        INSERTER,
        COPY_RANGE,
        SET_OPS,
        SET_OPS_RANGE,
        INCLUDES,
        MERGE,
        IS_SORTED,
        GENERATE,
        GENERATE_N,
        TRANSFORM,
        TRANSFORM_IT,
        TRANSFORM_RANGE,
        TRANSFORM_IT_RANGE,
        SHUFFLE,
        COPY_IF,
        INPLACE_MERGE,
        COUNT,
        COUNT_IF,
        MISMATCH,
        LEXICOGRAPHICAL_COMPARE,
        FIND_FIRST_OF,
        SEARCH,
        FIND_END,
        SEARCH_N,
        ADJACENT_FIND,
        EQUAL_VALUE,
        EQUAL_RANGE,
        BOUNDS,
        UNIQUE,
        REVERSE,
        NOPS
    };
    while (fuzz_more(in))
    {
        const unsigned op = fuzz_op(in, NOPS);
        const size_t n = sa.size();
        switch (op)
        {
        case PUSH_BACK:
        case PUSH_FRONT:
        case INSERTER: {
            int v = fuzz_int(in, 8);
            if (n >= MAXN)
                break;
            if (op == PUSH_BACK)
            {
                M(push_back)(&a, MK(v));
                sa.push_back(v);
            }
            else if (op == PUSH_FRONT)
            {
                M(push_front)(&a, MK(v));
                sa.push_front(v);
            }
            else
            {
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
        case AT: {
            size_t i = fuzz_index(in, n);
            if (n)
                FUZZ_ASSERT(VAL(M(at)(&a, i)) == sa[i]);
            break;
        }
        case SET: {
            size_t i = fuzz_index(in, n);
            int v = fuzz_int(in, 8);
            if (n)
            {
                M(set)(&a, i, MK(v));
                sa[i] = v;
            }
            break;
        }
        case INSERT_INDEX:
        case INSERT:
        case EMPLACE: {
            size_t i = fuzz_index(in, n + 1);
            int v = fuzz_int(in, 8);
            if (n >= MAXN)
                break;
            if (op == INSERT_INDEX)
                M(insert_index)(&a, i, MK(v));
            else
            {
                FI it = JOIN(FA, fz_at)(&a, i);
                if (op == INSERT)
                    M(insert)(&it, MK(v));
                else
                {
                    FT t = MK(v); // ownership moves into the deque
                    M(emplace)(&it, &t);
                }
            }
            sa.insert(sa.begin() + i, v);
            break;
        }
        case ERASE_INDEX: {
            size_t i = fuzz_index(in, n);
            if (n)
            {
                FUZZ_ASSERT(M(erase_index)(&a, i) == i);
                sa.erase(sa.begin() + i);
            }
            break;
        }
        case ERASE: {
            size_t i = fuzz_index(in, n);
            if (n)
            {
                FI it = JOIN(FA, fz_at)(&a, i);
                FI *r = M(erase)(&it);
                sa.erase(sa.begin() + i);
                FUZZ_ASSERT(r == &it && it.index == i);
                if (i < sa.size())
                    FUZZ_ASSERT(VAL(it.ref) == sa[i]);
            }
            break;
        }
        case ERASE_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            M(erase_range)(&r);
            sa.erase(sa.begin() + i, sa.begin() + j);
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
            sa.insert(sa.begin() + i, c, v);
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
                M(insert_range)(&it, &r);
            else
            {
                M(insert_generic)(&it, &r);
                FUZZ_ASSERT(it.index == i + k - j);
            }
            sa.insert(sa.begin() + i, sb.begin() + j, sb.begin() + k);
            break;
        }
        case EMPLACE_FRONT:
        case EMPLACE_BACK: {
            int v = fuzz_int(in, 8);
            if (n >= MAXN)
                break;
            FT t = MK(v);
            if (op == EMPLACE_FRONT)
            {
                M(emplace_front)(&a, &t);
                sa.push_front(v);
            }
            else
            {
                M(emplace_back)(&a, &t);
                sa.push_back(v);
            }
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
            sa.assign(sb.begin() + j, sb.begin() + k);
            break;
        }
        case CLEAR:
            M(clear)(&a);
            sa.clear();
            break;
        case SORT:
            M(sort)(&a);
            std::sort(sa.begin(), sa.end());
            break;
        case SORT_RANGE:
        case RANGED_SORT: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            if (op == SORT_RANGE)
                M(sort_range)(&a, i, j);
            else if (j > i)
                M(_ranged_sort)(&a, i, j - 1, a.compare); // including to
            std::sort(sa.begin() + i, sa.begin() + j);
            break;
        }
        case REMOVE_IF: {
            size_t r = M(remove_if)(&a, F(is_odd));
            size_t before = sa.size();
            sa.erase(std::remove_if(sa.begin(), sa.end(), odd), sa.end());
            FUZZ_ASSERT(r == before - sa.size());
            break;
        }
        case ERASE_IF: {
            size_t r = M(erase_if)(&a, F(is_neg));
            size_t before = sa.size();
            sa.erase(std::remove_if(sa.begin(), sa.end(), neg), sa.end());
            FUZZ_ASSERT(r == before - sa.size());
            break;
        }
        case FIND: {
            int v = fuzz_int(in, 8);
            FT key = MK(v);
            FI it = M(find)(&a, key); // find does not consume the key
            F(drop)(&key);
            size_t idx = std::find(sa.begin(), sa.end(), v) - sa.begin();
            FUZZ_ASSERT(it.index == idx);
            FUZZ_ASSERT(!!IT(done)(&it) == (idx == n));
            if (idx < n)
                FUZZ_ASSERT(VAL(IT(ref)(&it)) == v);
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
            FUZZ_ASSERT(!!M(equal)(&c, &b) == (sa == sb));
            if (fuzz_u8(in) & 1)
            {
                // the copy replaces b, testing copy ownership
                M(free)(&b);
                b = c;
                sb = sa;
            }
            else
                M(free)(&c);
            break;
        }
        case MOVE_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            if (sb.size() + j - i > MAXN)
                break;
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(move_range)(&r, &b) == &b);
            sb.insert(sb.end(), sa.begin() + i, sa.begin() + j);
            sa.erase(sa.begin() + i, sa.begin() + j);
            break;
        }
        case ITER_WALK: {
            // backwards from end with prev
            FI e = M(end)(&a);
            FI bg = M(begin)(&a);
            FUZZ_ASSERT(IT(distance)(&bg, &e) == (long)n);
            FUZZ_ASSERT(IT(distance_range)(&bg) == n);
            FUZZ_ASSERT(IT(done)(&e));
            for (size_t k = n; k > 0; k--)
            {
                IT(prev)(&e);
                FUZZ_ASSERT(IT(index)(&e) == k - 1);
                FUZZ_ASSERT(VAL(IT(ref)(&e)) == sa[k - 1]);
            }
            // vtable walk
            size_t k = 0;
            for (FI it = M(begin)(&a); !it.vtable.done(&it); it.vtable.next(&it), k++)
                FUZZ_ASSERT(VAL(it.vtable.ref(&it)) == sa[k]);
            FUZZ_ASSERT(k == n);
            // set_pos, set_end, set_done
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI p = M(begin)(&a);
            FI q = JOIN(FA, fz_at)(&a, i);
            FI l = JOIN(FA, fz_at)(&a, j);
            IT(set_pos)(&p, &q);
            IT(set_end)(&p, &l);
            FUZZ_ASSERT(IT(index)(&p) == i && IT(distance_range)(&p) == j - i);
            FUZZ_ASSERT(!!IT(done)(&p) == (i == j));
            IT(set_done)(&p);
            FUZZ_ASSERT(IT(done)(&p) && IT(index)(&p) == j);
            break;
        }
        case ITER_ADVANCE: {
            size_t i = fuzz_index(in, n + 1);
            long d = fuzz_int(in, 20);
            FI it = JOIN(FA, fz_at)(&a, i);
            FI *r = IT(advance)(&it, d);
            FUZZ_ASSERT(r == &it);
            long ni = (long)i + d;
            if (ni < 0 || ni >= (long)n)
                FUZZ_ASSERT(IT(done)(&it) && it.index == n);
            else
            {
                FUZZ_ASSERT(it.index == (size_t)ni);
                FUZZ_ASSERT(VAL(it.ref) == sa[ni]);
            }
            // advance_end: new end stays within [index, size]
            FI f = JOIN(FA, fz_range)(&a, i, i + fuzz_index(in, n - i + 1));
            size_t e0 = f.end;
            long de = fuzz_int(in, 20);
            IT(advance_end)(&f, de);
            long ne = (long)e0 + de;
            if (ne >= (long)i && ne <= (long)n)
                FUZZ_ASSERT(f.end == (size_t)ne);
            else
                FUZZ_ASSERT(f.end == e0);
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
                std::sort(sb.begin(), sb.end());
            }
            break;
        }
        case CAPACITY:
            M(shrink_to_fit)(&a);
            FUZZ_ASSERT(M(max_size)() > MAXN);
            break;
        // INCLUDE_ALGORITHM
        case FIND_IF: {
            FI it = M(find_if)(&a, F(is_odd));
            FUZZ_ASSERT(it.index == (size_t)(std::find_if(sa.begin(), sa.end(), odd) - sa.begin()));
            it = M(find_if_not)(&a, F(is_odd));
            FUZZ_ASSERT(it.index == (size_t)(std::find_if_not(sa.begin(), sa.end(), odd) - sa.begin()));
            break;
        }
        case ALL_ANY_NONE:
            FUZZ_ASSERT(M(all_of)(&a, F(is_odd)) == std::all_of(sa.begin(), sa.end(), odd));
            FUZZ_ASSERT(M(any_of)(&a, F(is_neg)) == std::any_of(sa.begin(), sa.end(), neg));
            FUZZ_ASSERT(M(none_of)(&a, F(is_odd)) == std::none_of(sa.begin(), sa.end(), odd));
            break;
        case FIND_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            int v = fuzz_int(in, 8);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FT key = MK(v);
            bool found = M(find_range)(&r, key); // does not consume the key
            F(drop)(&key);
            size_t idx = std::find(sa.begin() + i, sa.begin() + j, v) - sa.begin();
            FUZZ_ASSERT(found == (idx != j));
            FUZZ_ASSERT(r.index == idx);
            break;
        }
        case FIND_IF_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FI it = M(find_if_range)(&r, F(is_odd));
            FUZZ_ASSERT(it.index == (size_t)(std::find_if(sa.begin() + i, sa.begin() + j, odd) - sa.begin()));
            r = JOIN(FA, fz_range)(&a, i, j);
            it = M(find_if_not_range)(&r, F(is_odd));
            FUZZ_ASSERT(it.index == (size_t)(std::find_if_not(sa.begin() + i, sa.begin() + j, odd) - sa.begin()));
            break;
        }
        case ALL_ANY_NONE_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(all_of_range)(&r, F(is_odd)) == std::all_of(sa.begin() + i, sa.begin() + j, odd));
            r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(any_of_range)(&r, F(is_neg)) == std::any_of(sa.begin() + i, sa.begin() + j, neg));
            r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(none_of_range)(&r, F(is_odd)) == std::none_of(sa.begin() + i, sa.begin() + j, odd));
            break;
        }
        case ITER_SWAP: {
            size_t i = fuzz_index(in, n);
            size_t j = fuzz_index(in, n);
            if (!n)
                break;
            FI x = JOIN(FA, fz_at)(&a, i);
            FI y = JOIN(FA, fz_at)(&a, j);
            IT(iter_swap)(&x, &y);
            std::swap(sa[i], sa[j]);
            break;
        }
        case COPY_RANGE: {
            size_t j = fuzz_index(in, sb.size() + 1);
            size_t k = j + fuzz_index(in, sb.size() - j + 1);
            if (n + k - j > MAXN)
                break;
            FI r = JOIN(FA, fz_range)(&b, j, k);
            FUZZ_ASSERT(M(copy_range)(&r, &a) == &a);
            sa.insert(sa.end(), sb.begin() + j, sb.begin() + k);
            break;
        }
        case SET_OPS:
        case SET_OPS_RANGE:
        case MERGE: {
            unsigned sub = fuzz_u8(in) % 4;
            size_t i = 0, j = n, k = 0, l = sb.size();
            if (op == SET_OPS_RANGE)
            {
                i = fuzz_index(in, n + 1);
                j = i + fuzz_index(in, n - i + 1);
                k = fuzz_index(in, sb.size() + 1);
                l = k + fuzz_index(in, sb.size() - k + 1);
            }
            M(sort)(&a);
            M(sort)(&b);
            std::sort(sa.begin(), sa.end());
            std::sort(sb.begin(), sb.end());
            FI r1 = JOIN(FA, fz_range)(&a, i, j);
            FI r2 = JOIN(FA, fz_range)(&b, k, l);
            FA c;
            S sc;
            auto o = std::back_inserter(sc);
            auto a0 = sa.begin() + i, a1 = sa.begin() + j, b0 = sb.begin() + k, b1 = sb.begin() + l;
            if (op == MERGE)
            {
                c = sub & 1 ? M(merge)(&a, &b) : M(merge_range)(&r1, &r2);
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
            std::sort(sa.begin(), sa.end());
            std::sort(sb.begin(), sb.end());
            FUZZ_ASSERT(M(includes)(&a, &b) == std::includes(sa.begin(), sa.end(), sb.begin(), sb.end()));
            FI r1 = JOIN(FA, fz_range)(&a, i, j);
            FI r2 = JOIN(FA, fz_range)(&b, k, l);
            FUZZ_ASSERT(M(includes_range)(&r1, &r2) ==
                        std::includes(sa.begin() + i, sa.begin() + j, sb.begin() + k, sb.begin() + l));
            break;
        }
        case IS_SORTED: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(is_sorted)(&r) == std::is_sorted(sa.begin() + i, sa.begin() + j));
            FI f = JOIN(FA, fz_at)(&a, i);
            FI l = JOIN(FA, fz_at)(&a, j);
            FI *u = M(is_sorted_until)(&f, &l);
            FUZZ_ASSERT(u->index == (size_t)(std::is_sorted_until(sa.begin() + i, sa.begin() + j) - sa.begin()));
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
                sa[k] = gen_val(g++);
            break;
        }
        case TRANSFORM: {
            FA c = M(transform)(&a, F(unop));
            S sc(sa);
            std::transform(sa.begin(), sa.end(), sc.begin(), uop);
            JOIN(FA, fz_check)(&c, sc);
            M(free)(&c);
            break;
        }
        case TRANSFORM_IT: {
            size_t k = fuzz_index(in, sb.size() + 1);
            FI pos = JOIN(FA, fz_at)(&b, k);
            FA c = M(transform_it)(&a, &pos, F(binop));
            S sc;
            for (size_t x = 0; x < n && k + x < sb.size(); x++)
                sc.push_back(bop(sa[x], sb[k + x]));
            JOIN(FA, fz_check)(&c, sc);
            M(free)(&c);
            break;
        }
        case TRANSFORM_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            size_t k = fuzz_index(in, sb.size() + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FI d = JOIN(FA, fz_at)(&b, k);
            FI e = M(transform_range)(&r, d, F(unop));
            for (size_t x = i; x < j && k < sb.size(); x++)
                sb[k++] = uop(sa[x]);
            FUZZ_ASSERT(e.index == k);
            break;
        }
        case TRANSFORM_IT_RANGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            size_t p = fuzz_index(in, sb.size() + 1);
            size_t k = fuzz_index(in, sb.size() + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            // pos and dest may alias in b
            FI pos = JOIN(FA, fz_at)(&b, p);
            FI d = JOIN(FA, fz_at)(&b, k);
            FI e = M(transform_it_range)(&r, &pos, d, F(binop));
            for (size_t x = i; x < j && p < sb.size() && k < sb.size(); x++)
            {
                int v = bop(sa[x], sb[p++]);
                sb[k++] = v;
            }
            FUZZ_ASSERT(e.index == k);
            break;
        }
        case SHUFFLE: {
            size_t i = 0, j = n;
            if (fuzz_u8(in) & 1)
            {
                i = fuzz_index(in, n + 1);
                j = i + fuzz_index(in, n - i + 1);
                FI r = JOIN(FA, fz_range)(&a, i, j);
                M(shuffle_range)(&r);
            }
            else
                M(shuffle)(&a);
            // same multiset in [i, j), the rest unchanged
            S got;
            foreach (FA, &a, it)
                got.push_back(VAL(it.ref));
            FUZZ_ASSERT(got.size() == n);
            FUZZ_ASSERT(std::equal(got.begin(), got.begin() + i, sa.begin()));
            FUZZ_ASSERT(std::equal(got.begin() + j, got.end(), sa.begin() + j));
            S x(sa.begin() + i, sa.begin() + j), y(got.begin() + i, got.begin() + j);
            std::sort(x.begin(), x.end());
            std::sort(y.begin(), y.end());
            FUZZ_ASSERT(x == y);
            sa = got;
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
                std::copy_if(sa.begin() + i, sa.begin() + j, std::back_inserter(sc), odd);
            }
            else
            {
                c = M(copy_if)(&a, F(is_odd));
                std::copy_if(sa.begin(), sa.end(), std::back_inserter(sc), odd);
            }
            JOIN(FA, fz_check)(&c, sc);
            M(free)(&c);
            break;
        }
        case INPLACE_MERGE: {
            size_t i = fuzz_index(in, n + 1);
            size_t m = i + fuzz_index(in, n - i + 1);
            size_t j = m + fuzz_index(in, n - m + 1);
            M(sort_range)(&a, i, m);
            M(sort_range)(&a, m, j);
            std::sort(sa.begin() + i, sa.begin() + m);
            std::sort(sa.begin() + m, sa.begin() + j);
            JOIN(FA, fz_check)(&a, sa);
            FI f = JOIN(FA, fz_at)(&a, i);
            FI mid = JOIN(FA, fz_at)(&a, m);
            FI l = JOIN(FA, fz_at)(&a, j);
            M(inplace_merge)(&f, &mid, &l);
            std::inplace_merge(sa.begin() + i, sa.begin() + m, sa.begin() + j);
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
                // count and count_range consume the value
                FUZZ_ASSERT(M(count)(&a, MK(v)) == (size_t)std::count(sa.begin(), sa.end(), v));
                FUZZ_ASSERT(M(count_range)(&r, MK(v)) == (size_t)std::count(sa.begin() + i, sa.begin() + j, v));
            }
            else
            {
                FUZZ_ASSERT(M(count_if)(&a, F(is_odd)) == (size_t)std::count_if(sa.begin(), sa.end(), odd));
                FUZZ_ASSERT(M(count_if_range)(&r, F(is_neg)) ==
                            (size_t)std::count_if(sa.begin() + i, sa.begin() + j, neg));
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
            auto a0 = sa.begin() + i, a1 = sa.begin() + j, b0 = sb.begin() + k, b1 = sb.begin() + l;
            if (op == MISMATCH)
            {
                // true if the ranges differ, in a value or in their length.
                // range1 is left at the first mismatch.
                bool res = M(mismatch)(&r1, &r2);
                auto p = std::mismatch(a0, a1, b0, b1);
                FUZZ_ASSERT(res == !std::equal(a0, a1, b0, b1));
                FUZZ_ASSERT(r1.index == (size_t)(p.first - sa.begin()));
            }
            else if (op == LEXICOGRAPHICAL_COMPARE)
                FUZZ_ASSERT(M(lexicographical_compare)(&r1, &r2) == std::lexicographical_compare(a0, a1, b0, b1));
            else if (op == FIND_FIRST_OF)
            {
                size_t exp = std::find_first_of(whole ? sa.begin() : a0, whole ? sa.end() : a1, b0, b1) - sa.begin();
                if (whole)
                {
                    FI it = M(find_first_of)(&a, &r2);
                    FUZZ_ASSERT(it.index == exp);
                }
                else
                {
                    bool found = M(find_first_of_range)(&r1, &r2);
                    FUZZ_ASSERT(found == (exp != j));
                    FUZZ_ASSERT(r1.index == exp);
                }
            }
            else if (op == SEARCH)
            {
                size_t exp = std::search(whole ? sa.begin() : a0, whole ? sa.end() : a1, b0, b1) - sa.begin();
                if (whole)
                {
                    FI it = M(search)(&a, &r2);
                    FUZZ_ASSERT(it.index == exp);
                }
                else
                {
                    bool found = M(search_range)(&r1, &r2);
                    FUZZ_ASSERT(found == (i != j && (exp != j || k == l)));
                    if (found)
                        FUZZ_ASSERT(r1.index == exp);
                }
            }
            else if (op == FIND_END)
            {
                size_t exp = std::find_end(whole ? sa.begin() : a0, whole ? sa.end() : a1, b0, b1) - sa.begin();
                FI it = whole ? M(find_end)(&a, &r2) : M(find_end_range)(&r1, &r2);
                FUZZ_ASSERT(it.index == exp);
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
            FUZZ_ASSERT(p->index == (size_t)(std::search_n(sa.begin() + i, sa.begin() + j, c, v) - sa.begin()));
            FI it = M(search_n)(&a, c, MK(v));
            FUZZ_ASSERT(it.index == (size_t)(std::search_n(sa.begin(), sa.end(), c, v) - sa.begin()));
            break;
        }
        case ADJACENT_FIND: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FI *p = M(adjacent_find_range)(&r);
            FUZZ_ASSERT(p->index == (size_t)(std::adjacent_find(sa.begin() + i, sa.begin() + j) - sa.begin()));
            FI it = M(adjacent_find)(&a);
            FUZZ_ASSERT(it.index == (size_t)(std::adjacent_find(sa.begin(), sa.end()) - sa.begin()));
            break;
        }
        case EQUAL_VALUE: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            int v = fuzz_int(in, 2);
            FI r = JOIN(FA, fz_range)(&a, i, j);
            bool exp = i != j && std::all_of(sa.begin() + i, sa.begin() + j, [v](int x) { return x == v; });
            FUZZ_ASSERT(M(equal_value)(&r, MK(v)) == exp);
            break;
        }
        case BOUNDS: {
            size_t i = fuzz_index(in, n + 1);
            size_t j = i + fuzz_index(in, n - i + 1);
            int v = fuzz_int(in, 8);
            M(sort)(&a);
            std::sort(sa.begin(), sa.end());
            auto a0 = sa.begin() + i, a1 = sa.begin() + j;
            FI it = M(lower_bound)(&a, MK(v));
            FUZZ_ASSERT(it.index == (size_t)(std::lower_bound(sa.begin(), sa.end(), v) - sa.begin()));
            it = M(upper_bound)(&a, MK(v));
            FUZZ_ASSERT(it.index == (size_t)(std::upper_bound(sa.begin(), sa.end(), v) - sa.begin()));
            FUZZ_ASSERT(M(binary_search)(&a, MK(v)) == std::binary_search(sa.begin(), sa.end(), v));
            FI r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(lower_bound_range)(&r, MK(v))->index == (size_t)(std::lower_bound(a0, a1, v) - sa.begin()));
            r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(upper_bound_range)(&r, MK(v))->index == (size_t)(std::upper_bound(a0, a1, v) - sa.begin()));
            r = JOIN(FA, fz_range)(&a, i, j);
            FUZZ_ASSERT(M(binary_search_range)(&r, MK(v)) == std::binary_search(a0, a1, v));
            break;
        }
        case UNIQUE: {
            size_t i = 0, j = n;
            FI it;
            if (fuzz_u8(in) & 1)
            {
                i = fuzz_index(in, n + 1);
                j = i + fuzz_index(in, n - i + 1);
                FI r = JOIN(FA, fz_range)(&a, i, j);
                it = M(unique_range)(&r);
            }
            else
                it = M(unique)(&a);
            // erases the consecutive duplicates in [i, j)
            auto e = std::unique(sa.begin() + i, sa.begin() + j);
            size_t ne = e - sa.begin();
            sa.erase(e, sa.begin() + j);
            FUZZ_ASSERT(it.index == ne);
            break;
        }
        case REVERSE: {
            if (fuzz_u8(in) & 1)
            {
                size_t i = fuzz_index(in, n + 1);
                size_t j = i + fuzz_index(in, n - i + 1);
                FI r = JOIN(FA, fz_range)(&a, i, j);
                M(reverse_range)(&r);
                std::reverse(sa.begin() + i, sa.begin() + j);
            }
            else
            {
                M(reverse)(&a);
                std::reverse(sa.begin(), sa.end());
            }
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
#undef M
#undef IT
#undef F
#undef VAL
#undef MK
#undef MAXN

#endif // FUZZ_BODY
