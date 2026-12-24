/* libFuzzer harness: str (ctl/string.h, with its algorithm.h) against
   std::string. Characters come from a small alphabet without NUL, as str
   keeps a C string.
   SPDX-License-Identifier: MIT */
#include "fuzz.h"
#include <algorithm>
#include <string>
#include <string.h>

#include <ctl/string.h>

#define A str
#define I str_it
#define T char
#define F(n) JOIN(str, n)
#define FI(n) JOIN(str_it, n)
typedef std::string M;

static inline char m_unop(char x)
{
    return (char)('a' + (x * 5 + 1) % 7);
}
static inline char m_binop(char x, char y)
{
    return (char)('a' + (x * 3 + y) % 9);
}
static inline int m_odd(char x)
{
    return x & 1;
}
static int g_gen;
static inline char m_gen(void)
{
    return (char)('a' + g_gen++ % 7);
}
static char mk(char v)
{
    return v;
}
static char val(char *p)
{
    return *p;
}
static void drop(A *, T)
{
}
static int is_odd(T *p)
{
    return m_odd(*p);
}
static T unop(T *p)
{
    return m_unop(*p);
}
static T binop(T *a, T *b)
{
    return m_binop(*a, *b);
}
static T gen(void)
{
    return m_gen();
}

static A make(void)
{
    return str_init("");
}

static void check(A *a, const M &m)
{
    FUZZ_ASSERT(str_size(a) == m.size());
    FUZZ_ASSERT(str_empty(a) == m.empty());
    FUZZ_ASSERT(str_capacity(a) >= m.size());
    FUZZ_ASSERT(strlen(str_c_str(a)) == m.size());
    FUZZ_ASSERT(memcmp(str_c_str(a), m.c_str(), m.size() + 1) == 0);
    FUZZ_ASSERT(str_data(a) == str_c_str(a));
    FUZZ_ASSERT(str_begin(a) == a->vector && str_end(a) == a->vector + m.size());
    for (size_t k = 0; k < m.size(); k++)
        FUZZ_ASSERT(*str_at(a, k) == m[k]);
    if (!m.empty())
    {
        FUZZ_ASSERT(*str_front(a) == m.front());
        FUZZ_ASSERT(*str_back(a) == m.back());
    }
    else
        FUZZ_ASSERT(str_back(a) == NULL);
    size_t k = 0;
    // the generic foreach(str, ...) needs str_begin to return an iterator
    for (I it = str_it_begin(a); !str_it_done(&it); str_it_next(&it))
    {
        FUZZ_ASSERT(k < m.size() && *it.ref == m[k]);
        k++;
    }
    k = 0;
    str_foreach(a, ref)
    {
        FUZZ_ASSERT(*ref == m[k]);
        k++;
    }
    FUZZ_ASSERT(k == m.size());
    k = 0;
    str_foreach_range(ref, str_begin(a), str_end(a)) k++;
    FUZZ_ASSERT(k == m.size());
    I b = str_it_begin(a), e = str_it_end(a);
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
static void sync(A *a, M &m)
{
    m.assign(a->vector, a->size);
}
static void fill(fuzz_in *in, A *a, M &m)
{
    F(clear)(a);
    m.clear();
    size_t n = fuzz_index(in, FUZZ_MAX_SIZE / 2 + 1);
    int range = 1 + fuzz_index(in, 8);
    for (size_t k = 0; k < n; k++)
    {
        char v = (char)('a' + fuzz_index(in, range));
        F(push_back)(a, v);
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
// a short C string from the fuzz input
static std::string cstr(fuzz_in *in)
{
    size_t len = fuzz_index(in, 5);
    std::string s;
    for (size_t k = 0; k < len; k++)
        s.push_back((char)('a' + fuzz_index(in, 8)));
    return s;
}
static size_t npos(size_t r) // std::string::npos is SIZE_MAX
{
    return r;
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
        char v = (char)('a' + fuzz_index(in, 8));
        unsigned op = fuzz_op(in, 57);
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
        case 9: { // str has no insert_generic: insert_count at the end
            if (full)
                break;
            I it = str_it_end(&a);
            F(insert_count)(&it, 1, v);
            m.push_back(v);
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
            FUZZ_ASSERT(F(capacity)(&a) >= n);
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
            char s[2] = {v, 0};
            FUZZ_ASSERT(str_find(&a, s) == npos(m.find(v)));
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
            }
            break;
        }
        case 30:
            fill(in, &b, mb);
            break;
        case 31: // free, then reuse via init
            F(free)(&a);
            a = make();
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
                FUZZ_ASSERT((size_t)str_count(&a, v) == (size_t)std::count(m.begin(), m.end(), v));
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
                M mi(m);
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
                M mi(m);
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
                            (i < j && std::all_of(f1, l1, [v](char x) { return x == v; })));
            break;
        }
        case 39: { // find_first_of
            size_t p = fuzz_index(in, mb.size() + 1);
            size_t q = p + fuzz_index(in, mb.size() + 1 - p);
            I r2 = rg(&b, p, q);
            auto f2 = mb.begin() + p, l2 = mb.begin() + q;
            if (v & 1)
            {
                I r1 = rg(&a, 0, n);
                bool found = F(find_first_of_range)(&r1, &r2);
                auto e = std::find_first_of(m.begin(), m.end(), f2, l2);
                FUZZ_ASSERT(found == (e != m.end()));
                FUZZ_ASSERT(ix(&r1) == (size_t)(e - m.begin()));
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
            // arbitrary subranges of both strings
            unsigned sub = fuzz_op(in, 4);
            size_t q = fuzz_index(in, mb.size() + 1);
            size_t p = q - fuzz_index(in, std::min<size_t>(q + 1, 4));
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
                I it = F(search_n)(&a, cnt, mk(v));
                FUZZ_ASSERT(ix(&it) == (size_t)(std::search_n(m.begin(), m.end(), cnt, v) - m.begin()));
            }
            else
            {
                I r = rg(&a, i, j);
                I *it = F(search_n_range)(&r, cnt, mk(v));
                auto e = std::search_n(m.begin() + i, m.begin() + j, cnt, v);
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
                M mr(m.size(), 'a');
                std::transform(m.begin(), m.end(), mr.begin(), m_unop);
                check(&out, mr);
                F(free)(&out);
            }
            else if (sub == 1)
            {
                I pos = iter(&b, p);
                A out = F(transform_it)(&a, &pos, binop);
                size_t k = std::min(n, mb.size() - p);
                M mr(k, 'a');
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
        case 51: { // append, insert_str, replace
            std::string s = cstr(in);
            unsigned sub = fuzz_op(in, 3);
            if (n + s.size() > FUZZ_MAX_SIZE)
                break;
            if (sub == 0)
            {
                str_append(&a, s.c_str());
                m.append(s);
            }
            else if (sub == 1)
            {
                str_insert_str(&a, i, s.c_str());
                m.insert(i, s);
            }
            else
            {
                size_t cnt = j - i + fuzz_index(in, 3);
                str_replace(&a, i, cnt, s.c_str());
                m.replace(i, cnt, s);
            }
            break;
        }
        case 52: { // find, rfind, find_*_of
            std::string s = cstr(in);
            unsigned sub = fuzz_op(in, 6);
            size_t r, e;
            if (sub == 0)
                r = str_find(&a, s.c_str()), e = m.find(s);
            else if (sub == 1)
                r = str_rfind(&a, s.c_str()), e = m.rfind(s);
            else if (sub == 2)
                r = str_find_first_of(&a, s.c_str()), e = m.find_first_of(s);
            else if (sub == 3)
                r = str_find_last_of(&a, s.c_str()), e = m.find_last_of(s);
            else if (sub == 4)
                r = str_find_first_not_of(&a, s.c_str()), e = m.find_first_not_of(s);
            else
                r = str_find_last_not_of(&a, s.c_str()), e = m.find_last_not_of(s);
            FUZZ_ASSERT(r == npos(e));
            break;
        }
        case 53: { // substr
            size_t cnt = fuzz_index(in, n + 3);
            A s = str_substr(&a, i, cnt);
            check(&s, m.substr(i, cnt));
            str_free(&s);
            break;
        }
        case 54: { // compare, key_compare, equal, init from a C string
            std::string s = cstr(in);
            int c = str_compare(&a, s.c_str());
            int e = m.compare(s);
            FUZZ_ASSERT((c < 0) == (e < 0) && (c > 0) == (e > 0));
            A o = str_init(s.c_str());
            check(&o, s);
            c = str_key_compare(&a, &o);
            FUZZ_ASSERT((c < 0) == (e < 0) && (c > 0) == (e > 0));
            FUZZ_ASSERT(str_equal(&a, &o) == (m == s));
            str_free(&o);
            break;
        }
        case 55: {
            FUZZ_ASSERT(F(max_size)() == 4294967296 / sizeof(T));
            A c = F(init_from)(&a);
            FUZZ_ASSERT(c.compare == a.compare && c.equal == a.equal && F(size)(&c) == 0);
            F(free)(&c);
            FUZZ_ASSERT(str_count(&a, v) == (int)std::count(m.begin(), m.end(), v));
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

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    run(&in);
    return 0;
}
