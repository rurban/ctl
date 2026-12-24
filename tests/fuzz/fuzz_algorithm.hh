/* Shared body of fuzz_algorithm_{vector,deque,list}.cc: runs the
   ctl/algorithm.h functions on two CTL containers and the matching STL
   containers, comparing results, iterator positions (as indices) and contents
   after every step.
   Before including define:
     CA      the CTL container (vec_int, deq_hint, ...)
     ET      its element type
     MK(v)   ET from an int (a new owned value)
     VAL(p)  int from an ET*
     STLC    the std container of int
     ALGO_VEC, ALGO_DEQ or ALGO_LIST
     RUNNER  name of the generated run function
   SPDX-License-Identifier: MIT */

#ifndef FUZZ_ALGORITHM_ONCE
#define FUZZ_ALGORITHM_ONCE
#include <algorithm>
#include <iterator>
#include <vector>

/* values stay small: |v| < 17, so no signed overflow anywhere */
static int pred_int(int k, int v)
{
    return k == 0 ? (v & 1) == 0 : k == 1 ? v < 0 : v > 2;
}
static int unop_int(int v)
{
    return (v * 3 + 1) % 17;
}
static int binop_int(int a, int b)
{
    return (a - b) % 13;
}
static int g_gen;
static int gen_int(void)
{
    int v = g_gen - 8;
    g_gen = (g_gen + 5) % 16;
    return v;
}

template <class C> static typename C::iterator stl_at(C &c, size_t k)
{
    return std::next(c.begin(), (long)k);
}
template <class C> static size_t stl_idx(C &c, typename C::iterator it)
{
    return (size_t)std::distance(c.begin(), it);
}
template <class C> static void stl_sort_sub(C &c, size_t a, size_t b)
{
    std::vector<int> tmp(stl_at(c, a), stl_at(c, b));
    std::sort(tmp.begin(), tmp.end());
    std::copy(tmp.begin(), tmp.end(), stl_at(c, a));
}
#endif

#define IT JOIN(CA, it)
#define AF(n) JOIN(CA, n)
#define IF(n) JOIN(IT, n)
#define HF(n) JOIN(CA, JOIN(fz, n))

static int HF(p0)(ET *x)
{
    return pred_int(0, VAL(x));
}
static int HF(p1)(ET *x)
{
    return pred_int(1, VAL(x));
}
static int HF(p2)(ET *x)
{
    return pred_int(2, VAL(x));
}
static ET HF(gen)(void)
{
    return MK(gen_int());
}
static ET HF(unop)(ET *x)
{
    return MK(unop_int(VAL(x)));
}
static ET HF(binop)(ET *x, ET *y)
{
    return MK(binop_int(VAL(x), VAL(y)));
}

static void HF(freev)(CA *c, ET *v)
{
    if (c->free)
        c->free(v);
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

template <class V> static void HF(check_seq)(CA *c, const V &s)
{
    FUZZ_ASSERT(AF(size)(c) == s.size());
    auto si = s.begin();
    foreach (CA, c, it)
    {
        FUZZ_ASSERT(VAL(it.ref) == *si);
        ++si;
    }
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

static size_t HF(idx)(IT *it)
{
    return IF(index)(it);
}

/* overwrite [a, b) of c with the values of s */
static void HF(assign_sub)(CA *c, STLC &s, size_t a, size_t b)
{
    IT it = HF(rng)(c, a, b);
    auto si = stl_at(s, a);
    for (; !IF(done)(&it); IF(next)(&it), ++si)
    {
        HF(freev)(c, it.ref);
        *it.ref = MK(*si);
    }
}

static void HF(sort)(CA *c, STLC &s)
{
    AF(sort)(c);
#ifdef ALGO_LIST
    s.sort();
#else
    std::sort(s.begin(), s.end());
#endif
}

static void RUNNER(fuzz_in *in)
{
    int (*const preds[3])(ET *) = {HF(p0), HF(p1), HF(p2)};
    CA c[2] = {AF(init)(), AF(init)()};
#ifdef SETUP
    SETUP(&c[0]);
    SETUP(&c[1]);
#endif
    STLC s[2];
    while (fuzz_more(in))
    {
        unsigned op = fuzz_op(in, 28);
        int w = fuzz_u8(in) & 1;
        CA *x = &c[w], *y = &c[!w];
        STLC &sx = s[w], &sy = s[!w];
        unsigned sub = fuzz_u8(in);
        size_t nx = sx.size(), ny = sy.size();
        size_t a = fuzz_index(in, nx + 1), b = fuzz_index(in, nx + 1);
        if (a > b)
            std::swap(a, b);
        size_t a2 = fuzz_index(in, ny + 1), b2 = fuzz_index(in, ny + 1);
        if (a2 > b2)
            std::swap(a2, b2);
        int v = fuzz_int(in, 8);
        int p = (int)(sub % 3);
        auto f1 = stl_at(sx, a), l1 = stl_at(sx, b);
        auto f2 = stl_at(sy, a2), l2 = stl_at(sy, b2);
        auto spred = [p](int e) { return pred_int(p, e) != 0; };
#ifdef FUZZ_DEBUG
        fprintf(stderr, "op %u sub %u a %zu b %zu a2 %zu b2 %zu v %d\n x:", op, sub, a, b, a2, b2, v);
        for (int e : sx)
            fprintf(stderr, " %d", e);
        fprintf(stderr, "\n y:");
        for (int e : sy)
            fprintf(stderr, " %d", e);
        fprintf(stderr, "\n");
#endif
        switch (op)
        {
        case 0: // push_back / inserter
            if (nx < FUZZ_MAX_SIZE)
            {
                if (sub & 8)
                    AF(inserter)(x, MK(v));
                else
                    AF(push_back)(x, MK(v));
                sx.push_back(v);
            }
            break;
        case 1: // pop_back / clear
            if (sub % 16 == 0)
            {
                AF(clear)(x);
                sx.clear();
            }
            else if (nx)
            {
                AF(pop_back)(x);
                sx.pop_back();
            }
            break;
        case 2:
            HF(sort)(x, sx);
            break;
        case 3: { // whole container predicates
            switch ((sub >> 2) % 5)
            {
            case 0: {
                IT r = AF(find_if)(x, preds[p]);
                FUZZ_ASSERT(HF(idx)(&r) == stl_idx(sx, std::find_if(sx.begin(), sx.end(), spred)));
                break;
            }
            case 1: {
                IT r = AF(find_if_not)(x, preds[p]);
                FUZZ_ASSERT(HF(idx)(&r) == stl_idx(sx, std::find_if_not(sx.begin(), sx.end(), spred)));
                break;
            }
            case 2:
                FUZZ_ASSERT(AF(all_of)(x, preds[p]) == std::all_of(sx.begin(), sx.end(), spred));
                break;
            case 3:
                FUZZ_ASSERT(AF(any_of)(x, preds[p]) == std::any_of(sx.begin(), sx.end(), spred));
                break;
            case 4:
                FUZZ_ASSERT(AF(none_of)(x, preds[p]) == std::none_of(sx.begin(), sx.end(), spred));
                break;
            }
            break;
        }
        case 4: { // range predicates
            IT r = HF(rng)(x, a, b);
            switch ((sub >> 2) % 5)
            {
            case 0: {
                IT f = AF(find_if_range)(&r, preds[p]);
                FUZZ_ASSERT(HF(idx)(&f) == stl_idx(sx, std::find_if(f1, l1, spred)));
                break;
            }
            case 1: {
                IT f = AF(find_if_not_range)(&r, preds[p]);
                FUZZ_ASSERT(HF(idx)(&f) == stl_idx(sx, std::find_if_not(f1, l1, spred)));
                break;
            }
            case 2:
                FUZZ_ASSERT(AF(all_of_range)(&r, preds[p]) == std::all_of(f1, l1, spred));
                break;
            case 3:
                FUZZ_ASSERT(AF(any_of_range)(&r, preds[p]) == std::any_of(f1, l1, spred));
                break;
            case 4:
                FUZZ_ASSERT(AF(none_of_range)(&r, preds[p]) == std::none_of(f1, l1, spred));
                break;
            }
            break;
        }
        case 5: { // find_range, find
            ET val = MK(v);
            if (sub & 4)
            {
                IT r = HF(rng)(x, a, b);
                auto e = std::find(f1, l1, v);
                FUZZ_ASSERT(AF(find_range)(&r, val) == (e != l1));
                FUZZ_ASSERT(HF(idx)(&r) == stl_idx(sx, e));
            }
            else
            {
                IT r = AF(find)(x, val);
                FUZZ_ASSERT(HF(idx)(&r) == stl_idx(sx, std::find(sx.begin(), sx.end(), v)));
            }
            HF(freev)(x, &val);
            break;
        }
        case 6: { // count*
            IT r = HF(rng)(x, a, b);
            switch ((sub >> 2) % 4)
            {
            case 0:
                FUZZ_ASSERT(AF(count)(x, MK(v)) == (size_t)std::count(sx.begin(), sx.end(), v));
                break;
            case 1:
                FUZZ_ASSERT(AF(count_range)(&r, MK(v)) == (size_t)std::count(f1, l1, v));
                break;
            case 2:
                FUZZ_ASSERT(AF(count_if)(x, preds[p]) == (size_t)std::count_if(sx.begin(), sx.end(), spred));
                break;
            case 3:
                FUZZ_ASSERT(AF(count_if_range)(&r, preds[p]) == (size_t)std::count_if(f1, l1, spred));
                break;
            }
            break;
        }
        case 7: { // copy_if
            std::vector<int> e;
            CA o;
            if (sub & 4)
            {
                IT r = HF(rng)(x, a, b);
                o = AF(copy_if_range)(&r, preds[p]);
                std::copy_if(f1, l1, std::back_inserter(e), spred);
            }
            else
            {
                o = AF(copy_if)(x, preds[p]);
                std::copy_if(sx.begin(), sx.end(), std::back_inserter(e), spred);
            }
            HF(check_seq)(&o, e);
            AF(free)(&o);
            break;
        }
        case 8: { // mismatch, lexicographical_compare, equal*
            IT r1 = HF(rng)(x, a, b);
            IT r2 = HF(rng)(y, a2, b2);
            switch ((sub >> 2) % 5)
            {
            case 0: {
                auto pr = std::mismatch(f1, l1, f2, l2);
                bool m = AF(mismatch)(&r1, &r2);
                FUZZ_ASSERT(m == (pr.first != l1 || pr.second != l2));
                FUZZ_ASSERT(HF(idx)(&r1) == stl_idx(sx, pr.first));
                FUZZ_ASSERT(HF(idx)(&r2) == stl_idx(sy, pr.second));
                break;
            }
            case 1:
                FUZZ_ASSERT(AF(lexicographical_compare)(&r1, &r2) == std::lexicographical_compare(f1, l1, f2, l2));
                break;
            case 2:
                FUZZ_ASSERT(AF(equal_range)(&r1, &r2) == std::equal(f1, l1, f2, l2));
                break;
            case 3:
                FUZZ_ASSERT(AF(equal_value)(&r1, MK(v)) ==
                            (f1 != l1 && std::all_of(f1, l1, [v](int e) { return e == v; })));
                break;
            case 4:
                FUZZ_ASSERT((bool)AF(equal)(x, y) == (sx == sy));
                break;
            }
            break;
        }
        case 9: { // find_first_of
            IT r2 = HF(rng)(y, a2, b2);
            if (sub & 4)
            {
                IT r1 = HF(rng)(x, a, b);
                auto e = std::find_first_of(f1, l1, f2, l2);
                FUZZ_ASSERT(AF(find_first_of_range)(&r1, &r2) == (e != l1));
                FUZZ_ASSERT(HF(idx)(&r1) == stl_idx(sx, e));
            }
            else
            {
                IT r = AF(find_first_of)(x, &r2);
                FUZZ_ASSERT(HF(idx)(&r) == stl_idx(sx, std::find_first_of(sx.begin(), sx.end(), f2, l2)));
            }
            break;
        }
        case 10: { // search, find_end
            IT r2 = HF(rng)(y, a2, b2);
            IT r1 = HF(rng)(x, a, b);
            switch ((sub >> 2) % 4)
            {
            case 0: {
                IT r = AF(search)(x, &r2);
                FUZZ_ASSERT(HF(idx)(&r) == stl_idx(sx, std::search(sx.begin(), sx.end(), f2, l2)));
                break;
            }
            case 1: {
                auto e = std::search(f1, l1, f2, l2);
                FUZZ_ASSERT(AF(search_range)(&r1, &r2) == (e != l1));
                FUZZ_ASSERT(HF(idx)(&r1) == stl_idx(sx, e));
                break;
            }
            case 2: {
                IT r = AF(find_end)(x, &r2);
                FUZZ_ASSERT(HF(idx)(&r) == stl_idx(sx, std::find_end(sx.begin(), sx.end(), f2, l2)));
                break;
            }
            case 3: {
                IT r = AF(find_end_range)(&r1, &r2);
                FUZZ_ASSERT(HF(idx)(&r) == stl_idx(sx, std::find_end(f1, l1, f2, l2)));
                break;
            }
            }
            break;
        }
        case 11: { // search_n, adjacent_find
            size_t cnt = (sub >> 3) % 5;
            switch ((sub >> 1) % 4)
            {
            case 0: {
                IT r = AF(search_n)(x, cnt, MK(v));
                FUZZ_ASSERT(HF(idx)(&r) == stl_idx(sx, std::search_n(sx.begin(), sx.end(), cnt, v)));
                break;
            }
            case 1: {
                IT r = HF(rng)(x, a, b);
                IT *e = AF(search_n_range)(&r, cnt, MK(v));
                FUZZ_ASSERT(HF(idx)(e) == stl_idx(sx, std::search_n(f1, l1, cnt, v)));
                break;
            }
            case 2: {
                IT r = AF(adjacent_find)(x);
                FUZZ_ASSERT(HF(idx)(&r) == stl_idx(sx, std::adjacent_find(sx.begin(), sx.end())));
                break;
            }
            case 3: {
                IT r = HF(rng)(x, a, b);
                IT *e = AF(adjacent_find_range)(&r);
                FUZZ_ASSERT(HF(idx)(e) == stl_idx(sx, std::adjacent_find(f1, l1)));
                break;
            }
            }
            break;
        }
        case 12: { // generate*
            int seed = (int)(sub >> 4);
            size_t cnt = fuzz_index(in, FUZZ_MAX_SIZE + 4);
            g_gen = seed;
            switch ((sub >> 1) % 4)
            {
            case 0:
                AF(generate)(x, HF(gen));
                g_gen = seed;
                std::generate(sx.begin(), sx.end(), gen_int);
                break;
            case 1: {
                IT r = HF(rng)(x, a, b);
                AF(generate_range)(&r, HF(gen));
                g_gen = seed;
                std::generate(f1, l1, gen_int);
                break;
            }
            case 2:
                AF(generate_n)(x, cnt, HF(gen));
                g_gen = seed;
                std::generate_n(sx.begin(), std::min(cnt, nx), gen_int);
                break;
            case 3: {
                IT r = HF(rng)(x, a, b);
                AF(generate_n_range)(&r, cnt, HF(gen));
                g_gen = seed;
#ifdef ALGO_LIST // lists ignore the range end
                std::generate_n(f1, std::min(cnt, nx - a), gen_int);
#else // the range end limits count
                std::generate_n(f1, std::min(cnt, b - a), gen_int);
#endif
                break;
            }
            }
            break;
        }
        case 13: { // transform*
            switch ((sub >> 1) % 4)
            {
            case 0: {
                CA o = AF(transform)(x, HF(unop));
                std::vector<int> e(nx);
                std::transform(sx.begin(), sx.end(), e.begin(), unop_int);
                HF(check_seq)(&o, e);
                AF(free)(&o);
                break;
            }
            case 1: {
                IT pos = HF(at)(y, a2);
                CA o = AF(transform_it)(x, &pos, HF(binop));
                size_t n = std::min(nx, ny - a2);
                std::vector<int> e(n);
                std::transform(sx.begin(), stl_at(sx, n), f2, e.begin(), binop_int);
                HF(check_seq)(&o, e);
                FUZZ_ASSERT(HF(idx)(&pos) == a2 + n);
                AF(free)(&o);
                break;
            }
            case 2: {
                IT r = HF(rng)(x, a, b);
                if (sub & 64) // in place
                {
                    IT d = AF(transform_range)(&r, HF(at)(x, a), HF(unop));
                    std::transform(f1, l1, f1, unop_int);
                    FUZZ_ASSERT(HF(idx)(&d) == b);
                    break;
                }
                IT dest = HF(at)(y, a2);
                IT d = AF(transform_range)(&r, dest, HF(unop));
                size_t n = std::min(b - a, ny - a2);
                std::transform(f1, stl_at(sx, a + n), f2, unop_int);
                FUZZ_ASSERT(HF(idx)(&d) == a2 + n);
                break;
            }
            case 3: {
                IT r = HF(rng)(x, a, b);
                size_t pp = fuzz_index(in, nx + 1);
                IT pos = HF(at)(x, pp);
                IT dest = HF(at)(y, a2);
                IT d = AF(transform_it_range)(&r, &pos, dest, HF(binop));
                size_t n = std::min(std::min(b - a, nx - pp), ny - a2);
                std::transform(f1, stl_at(sx, a + n), stl_at(sx, pp), f2, binop_int);
                FUZZ_ASSERT(HF(idx)(&d) == a2 + n);
                FUZZ_ASSERT(HF(idx)(&pos) == pp + n);
                break;
            }
            }
            break;
        }
        case 14: { // shuffle: only check for a permutation
            std::vector<int> before(sx.begin(), sx.end());
            size_t from = 0, to = nx;
#ifdef ALGO_LIST
            AF(shuffle)(x);
#else
            if (sub & 2)
            {
                IT r = HF(rng)(x, a, b);
                AF(shuffle_range)(&r);
                from = a, to = b;
            }
            else
                AF(shuffle)(x);
#endif
            std::vector<int> after;
            foreach (CA, x, it)
                after.push_back(VAL(it.ref));
            FUZZ_ASSERT(after.size() == nx);
            FUZZ_ASSERT(std::equal(before.begin(), before.begin() + from, after.begin()));
            FUZZ_ASSERT(std::equal(before.begin() + to, before.end(), after.begin() + to));
            FUZZ_ASSERT(std::is_permutation(before.begin() + from, before.begin() + to, after.begin() + from));
            std::copy(after.begin(), after.end(), sx.begin());
            break;
        }
        case 15: { // merge (sorted)
            HF(sort)(x, sx);
            HF(sort)(y, sy);
            f1 = stl_at(sx, a), l1 = stl_at(sx, b);
            f2 = stl_at(sy, a2), l2 = stl_at(sy, b2);
            std::vector<int> e;
            CA o;
#ifndef ALGO_LIST
            if (!(sub & 2))
            {
                o = AF(merge)(x, y);
                std::merge(sx.begin(), sx.end(), sy.begin(), sy.end(), std::back_inserter(e));
            }
            else
#endif
            {
                IT r1 = HF(rng)(x, a, b);
                IT r2 = HF(rng)(y, a2, b2);
                o = AF(merge_range)(&r1, &r2);
                std::merge(f1, l1, f2, l2, std::back_inserter(e));
            }
            HF(check_seq)(&o, e);
            AF(free)(&o);
            break;
        }
        case 16: { // inplace_merge
            size_t m = a + fuzz_index(in, b - a + 1);
            stl_sort_sub(sx, a, m);
            stl_sort_sub(sx, m, b);
            HF(assign_sub)(x, sx, a, b);
            IT first = HF(at)(x, a), middle = HF(at)(x, m), last = HF(at)(x, b);
            AF(inplace_merge)(&first, &middle, &last);
            std::inplace_merge(stl_at(sx, a), stl_at(sx, m), stl_at(sx, b));
            break;
        }
        case 17: { // set operations (sorted)
            HF(sort)(x, sx);
            HF(sort)(y, sy);
            f1 = stl_at(sx, a), l1 = stl_at(sx, b);
            f2 = stl_at(sy, a2), l2 = stl_at(sy, b2);
            IT r1 = HF(rng)(x, a, b);
            IT r2 = HF(rng)(y, a2, b2);
            bool whole = sub & 2;
            if (whole)
            {
                f1 = sx.begin(), l1 = sx.end();
                f2 = sy.begin(), l2 = sy.end();
            }
            std::vector<int> e;
            CA o;
            switch ((sub >> 2) % 4)
            {
            case 0:
                o = whole ? AF(union)(x, y) : AF(union_range)(&r1, &r2);
                std::set_union(f1, l1, f2, l2, std::back_inserter(e));
                break;
            case 1:
                o = whole ? AF(intersection)(x, y) : AF(intersection_range)(&r1, &r2);
                std::set_intersection(f1, l1, f2, l2, std::back_inserter(e));
                break;
            case 2:
                o = whole ? AF(difference)(x, y) : AF(difference_range)(&r1, &r2);
                std::set_difference(f1, l1, f2, l2, std::back_inserter(e));
                break;
            case 3:
                o = whole ? AF(symmetric_difference)(x, y) : AF(symmetric_difference_range)(&r1, &r2);
                std::set_symmetric_difference(f1, l1, f2, l2, std::back_inserter(e));
                break;
            }
            HF(check_seq)(&o, e);
            AF(free)(&o);
            break;
        }
        case 18: { // includes (sorted)
            HF(sort)(x, sx);
            HF(sort)(y, sy);
            f1 = stl_at(sx, a), l1 = stl_at(sx, b);
            f2 = stl_at(sy, a2), l2 = stl_at(sy, b2);
            if (sub & 2)
                FUZZ_ASSERT(AF(includes)(x, y) == std::includes(sx.begin(), sx.end(), sy.begin(), sy.end()));
            else
            {
                IT r1 = HF(rng)(x, a, b);
                IT r2 = HF(rng)(y, a2, b2);
                FUZZ_ASSERT(AF(includes_range)(&r1, &r2) == std::includes(f1, l1, f2, l2));
            }
            break;
        }
        case 19: { // is_sorted, is_sorted_until
            if (sub & 2)
            {
                IT r = HF(rng)(x, a, b);
                FUZZ_ASSERT(AF(is_sorted)(&r) == std::is_sorted(f1, l1));
            }
            else
            {
                IT first = HF(at)(x, a), last = HF(at)(x, b);
                IT *e = AF(is_sorted_until)(&first, &last);
                FUZZ_ASSERT(HF(idx)(e) == stl_idx(sx, std::is_sorted_until(f1, l1)));
            }
            break;
        }
        case 20: { // binary search family (sorted)
            HF(sort)(x, sx);
            f1 = stl_at(sx, a), l1 = stl_at(sx, b);
            IT r = HF(rng)(x, a, b);
            switch ((sub >> 1) % 6)
            {
            case 0: {
                IT e = AF(lower_bound)(x, MK(v));
                FUZZ_ASSERT(HF(idx)(&e) == stl_idx(sx, std::lower_bound(sx.begin(), sx.end(), v)));
                break;
            }
            case 1: {
                IT e = AF(upper_bound)(x, MK(v));
                FUZZ_ASSERT(HF(idx)(&e) == stl_idx(sx, std::upper_bound(sx.begin(), sx.end(), v)));
                break;
            }
            case 2:
                FUZZ_ASSERT(AF(binary_search)(x, MK(v)) == std::binary_search(sx.begin(), sx.end(), v));
                break;
            case 3: {
                IT *e = AF(lower_bound_range)(&r, MK(v));
                FUZZ_ASSERT(HF(idx)(e) == stl_idx(sx, std::lower_bound(f1, l1, v)));
                break;
            }
            case 4: {
                IT *e = AF(upper_bound_range)(&r, MK(v));
                FUZZ_ASSERT(HF(idx)(e) == stl_idx(sx, std::upper_bound(f1, l1, v)));
                break;
            }
            case 5:
                FUZZ_ASSERT(AF(binary_search_range)(&r, MK(v)) == std::binary_search(f1, l1, v));
                break;
            }
            break;
        }
        case 21: { // unique
            if (sub & 2)
            {
                IT r = HF(rng)(x, a, b);
                IT e = AF(unique_range)(&r);
                auto ue = std::unique(f1, l1);
                size_t ne = stl_idx(sx, ue);
                sx.erase(ue, l1);
                FUZZ_ASSERT(HF(idx)(&e) == ne);
            }
            else
            {
#ifdef ALGO_LIST
                AF(unique)(x);
                sx.unique();
#else
                IT e = AF(unique)(x);
                sx.erase(std::unique(sx.begin(), sx.end()), sx.end());
                FUZZ_ASSERT(HF(idx)(&e) == sx.size());
#endif
            }
            break;
        }
        case 22: { // reverse
            if (sub & 2)
            {
                IT r = HF(rng)(x, a, b);
                AF(reverse_range)(&r);
                std::reverse(f1, l1);
            }
            else
            {
                AF(reverse)(x);
                std::reverse(sx.begin(), sx.end());
            }
            break;
        }
        case 23: { // iter_swap
            if (nx)
            {
                size_t i = fuzz_index(in, nx), j = fuzz_index(in, nx);
                IT ia = HF(at)(x, i), ib = HF(at)(x, j);
                IF(iter_swap)(&ia, &ib);
                std::iter_swap(stl_at(sx, i), stl_at(sx, j));
            }
            break;
        }
        case 24: { // copy_range
            if (nx + (b2 - a2) <= FUZZ_MAX_SIZE)
            {
                IT r2 = HF(rng)(y, a2, b2);
                CA *o = AF(copy_range)(&r2, x);
                FUZZ_ASSERT(o == x);
                sx.insert(sx.end(), f2, l2);
            }
            break;
        }
        case 25: { // copy, swap
            if (sub & 2)
            {
                AF(swap)(x, y);
                std::swap(sx, sy);
            }
            else
            {
                AF(free)(y);
                *y = AF(copy)(x);
                sy = sx;
            }
            break;
        }
        case 26: { // erase an element, to get gaps
            if (nx)
            {
                IT it = HF(at)(x, a == nx ? 0 : a);
                AF(erase)(&it);
                sx.erase(stl_at(sx, a == nx ? 0 : a));
            }
            break;
        }
        default: { // assign a range of fresh values, sorted or descending
            for (auto it = f1; it != l1; ++it)
            {
                int k = (int)(stl_idx(sx, it) - a) % 8;
                *it = (sub & 2) ? v + k : v - k;
            }
            HF(assign_sub)(x, sx, a, b);
            break;
        }
        }
        HF(check)(&c[0], s[0]);
        HF(check)(&c[1], s[1]);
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
