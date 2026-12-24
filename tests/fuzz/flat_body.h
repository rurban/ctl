/* Shared harness body for fuzz_flat_{set,multiset,map,multimap}.cc.
   Included once per instantiation with:
     CT        CTL container type (e.g. fset_int)
     ELT       element type T
     RUN       name of the generated runner function
     MULTI     1 for the multi variants
     ISMAP     1 for flat_map (at(key), insert_or_assign)
     KEY(p)    int key of a T*,  VAL(p) int value of a T* (0 for sets)
     MAKE(k,v) a new owned T,   BORROW(kp) a borrowed lookup T for int *kp
     INITC     expression returning a fresh empty CT
     PRED      int (*)(ELT *) used for remove_if/erase_if
   The model is std::map<int,int> or std::multimap<int,int> (value 0 for sets).
   SPDX-License-Identifier: MIT */

#ifndef FLAT_BODY_ONCE
#define FLAT_BODY_ONCE
/* insert like the CTL: unique keys keep the existing pair, equal keys of a
   multi container go to the upper bound (std::multimap::insert does that) */
static inline std::map<int, int>::iterator minsert(std::map<int, int> &m, int k, int v)
{
    return m.insert({k, v}).first;
}
static inline std::multimap<int, int>::iterator minsert(std::multimap<int, int> &m, int k, int v)
{
    return m.insert({k, v});
}
#endif

#define FN(name) JOIN(CT, name)
#define IT JOIN(CT, it)
#define ITF(name) JOIN(IT, name)

static void JOIN(RUN, check)(CT *c, typename std::conditional<MULTI, std::multimap<int, int>, std::map<int, int>>::type &m)
{
    FUZZ_ASSERT(FN(size)(c) == m.size());
    FUZZ_ASSERT(FN(empty)(c) == m.empty());
    FUZZ_ASSERT(FN(capacity)(c) >= FN(size)(c));
    size_t i = 0;
    for (auto &kv : m)
    {
        FUZZ_ASSERT(KEY(&c->vector[i]) == kv.first);
        FUZZ_ASSERT(VAL(&c->vector[i]) == kv.second);
        i++;
    }
}

static void RUN(fuzz_in in)
{
    typedef typename std::conditional<MULTI, std::multimap<int, int>, std::map<int, int>>::type M;
    CT a = INITC, b = INITC;
    M ma, mb;
    while (fuzz_more(&in))
    {
        unsigned op = fuzz_op(&in, 24);
        bool sw = fuzz_u8(&in) & 1; /* operate on a or b */
        CT *c = sw ? &b : &a;
        CT *o = sw ? &a : &b;
        M &m = sw ? mb : ma;
        M &mo = sw ? ma : mb;
        int k = fuzz_int(&in, 16);
        int v = VALUED ? fuzz_int(&in, 100) : 0;
        int kk = k;
        ELT key = BORROW(&kk);
        switch (op)
        {
        case 0: /* insert */
        case 1: /* emplace */
        {
            if (m.size() >= FUZZ_MAX_SIZE)
                break;
            ELT val = MAKE(k, v);
            IT it = op ? FN(emplace)(c, &val) : FN(insert)(c, val);
            auto mi = minsert(m, k, v);
            FUZZ_ASSERT(ITF(index)(&it) == (size_t)std::distance(m.begin(), mi));
            break;
        }
        case 2: /* insert_found */
        {
            if (m.size() >= FUZZ_MAX_SIZE)
                break;
            int found = -1;
            bool had = m.count(k) > 0;
            IT it = FN(insert_found)(c, MAKE(k, v), &found);
            auto mi = minsert(m, k, v);
            FUZZ_ASSERT(found == (int)had);
            FUZZ_ASSERT(ITF(index)(&it) == (size_t)std::distance(m.begin(), mi));
            break;
        }
        case 3: /* emplace_hint */
        {
            if (m.size() >= FUZZ_MAX_SIZE)
                break;
            size_t h = fuzz_index(&in, m.size() + 1);
            IT pos = FN(begin)(c);
            ITF(advance)(&pos, (long)h);
            ELT val = MAKE(k, v);
            IT it = FN(emplace_hint)(&pos, &val);
            auto mh = std::next(m.begin(), (long)h);
            typename M::iterator mi;
            if (MULTI)
            {
                bool fits = (mh == m.begin() || std::prev(mh)->first <= k) && (mh == m.end() || k <= mh->first);
                mi = fits ? m.emplace_hint(mh, k, v) : minsert(m, k, v);
            }
            else
                mi = m.emplace_hint(mh, k, v);
            FUZZ_ASSERT(ITF(index)(&it) == (size_t)std::distance(m.begin(), mi));
            break;
        }
        case 4: /* insert_range from self or the other container */
        {
            bool self = fuzz_u8(&in) & 1;
            CT *src = self ? c : o;
            M &ms = self ? m : mo;
            size_t f = fuzz_index(&in, ms.size() + 1);
            size_t l = f + fuzz_index(&in, ms.size() - f + 1);
            if (m.size() + (l - f) > 2 * FUZZ_MAX_SIZE)
                break;
            IT first = FN(begin)(src), last = FN(begin)(src);
            ITF(advance)(&first, (long)f);
            ITF(advance)(&last, (long)l);
            ITF(range)(&first, &last);
            std::vector<std::pair<int, int>> add(std::next(ms.begin(), (long)f), std::next(ms.begin(), (long)l));
            FN(insert_range)(c, &first);
            for (auto &kv : add)
                minsert(m, kv.first, kv.second);
            break;
        }
        case 5: /* extract */
        {
            bool found = false;
            ELT x = FN(extract)(c, key, &found);
            auto mi = m.lower_bound(k);
            bool has = mi != m.end() && mi->first == k;
            FUZZ_ASSERT(found == has);
            if (has)
            {
                FUZZ_ASSERT(KEY(&x) == k && VAL(&x) == mi->second);
                m.erase(mi);
                if (c->free)
                    c->free(&x);
            }
            break;
        }
        case 6: /* replace by the other container */
            FN(replace)(c, o);
            m = mo;
            mo.clear();
            break;
        case 7: /* erase by key */
            FUZZ_ASSERT(FN(erase)(c, key) == m.erase(k));
            break;
        case 8: /* erase_it */
        {
            if (m.empty())
                break;
            size_t i = fuzz_index(&in, m.size());
            IT pos = FN(begin)(c);
            ITF(advance)(&pos, (long)i);
            IT it = FN(erase_it)(&pos);
            m.erase(std::next(m.begin(), (long)i));
            FUZZ_ASSERT(ITF(index)(&it) == i);
            break;
        }
        case 9: /* erase_range */
        {
            size_t f = fuzz_index(&in, m.size() + 1);
            size_t l = f + fuzz_index(&in, m.size() - f + 1);
            IT first = FN(begin)(c), last = FN(begin)(c);
            ITF(advance)(&first, (long)f);
            ITF(advance)(&last, (long)l);
            ITF(range)(&first, &last);
            FN(erase_range)(&first);
            m.erase(std::next(m.begin(), (long)f), std::next(m.begin(), (long)l));
            break;
        }
        case 10: /* swap */
            FN(swap)(c, o);
            std::swap(m, mo);
            break;
        case 11: /* remove_if / erase_if */
        {
            size_t n = (k & 1) ? FN(remove_if)(c, PRED) : FN(erase_if)(c, PRED);
            size_t mn = 0;
            for (auto it = m.begin(); it != m.end();)
                if (it->first % 3 == 0)
                    it = m.erase(it), mn++;
                else
                    ++it;
            FUZZ_ASSERT(n == mn);
            break;
        }
        case 12: /* clear */
            FN(clear)(c);
            m.clear();
            break;
        case 13: /* count, contains, find */
        {
            FUZZ_ASSERT(FN(count)(c, key) == m.count(k));
            FUZZ_ASSERT(FN(contains)(c, key) == (m.count(k) > 0));
            IT it = FN(find)(c, key);
            auto mi = m.lower_bound(k);
            if (mi == m.end() || mi->first != k)
                FUZZ_ASSERT(ITF(done)(&it));
            else
            {
                FUZZ_ASSERT(!ITF(done)(&it));
                FUZZ_ASSERT(ITF(index)(&it) == (size_t)std::distance(m.begin(), mi));
                FUZZ_ASSERT(KEY(ITF(ref)(&it)) == k && VAL(ITF(ref)(&it)) == mi->second);
            }
            break;
        }
        case 14: /* lower_bound, upper_bound, equal_range */
        {
            IT lo = FN(lower_bound)(c, key);
            IT hi = FN(upper_bound)(c, key);
            FUZZ_ASSERT(ITF(index)(&lo) == (size_t)std::distance(m.begin(), m.lower_bound(k)));
            FUZZ_ASSERT(ITF(index)(&hi) == (size_t)std::distance(m.begin(), m.upper_bound(k)));
            IT el, eu;
            FN(equal_range)(c, key, &el, &eu);
            auto er = m.equal_range(k);
            FUZZ_ASSERT(ITF(index)(&el) == (size_t)std::distance(m.begin(), er.first));
            FUZZ_ASSERT(ITF(index)(&eu) == (size_t)std::distance(m.begin(), er.second));
            break;
        }
        case 15: /* copy, equal */
        {
            CT cp = FN(copy)(c);
            FUZZ_ASSERT(FN(equal)(&cp, c));
            JOIN(RUN, check)(&cp, m);
            /* equal compares the keys only (compare-equivalence) */
            bool same = m.size() == mo.size() &&
                        std::equal(m.begin(), m.end(), mo.begin(),
                                   [](const std::pair<const int, int> &x, const std::pair<const int, int> &y)
                                   { return x.first == y.first; });
            FUZZ_ASSERT(FN(equal)(c, o) == same);
            FN(free)(&cp);
            break;
        }
        case 16: /* assign the other container a copy of this one */
            FN(free)(o);
            *o = FN(copy)(c);
            mo = m;
            break;
        case 17: /* element access */
        {
            if (m.empty())
                break;
            size_t i = fuzz_index(&in, m.size());
            auto mi = std::next(m.begin(), (long)i);
#if ISMAP
            int ak = mi->first;
            ELT akey = BORROW(&ak);
            ELT *r = FN(at)(c, akey);
#else
            ELT *r = FN(at)(c, i);
#endif
            FUZZ_ASSERT(KEY(r) == mi->first && VAL(r) == mi->second);
            FUZZ_ASSERT(FN(front)(c) == FN(data)(c));
            FUZZ_ASSERT(KEY(FN(front)(c)) == m.begin()->first);
            FUZZ_ASSERT(KEY(FN(back)(c)) == m.rbegin()->first && VAL(FN(back)(c)) == m.rbegin()->second);
            break;
        }
        case 18: /* iterators: foreach, advance, distance, prev */
        {
            auto mi = m.begin();
            size_t n = 0;
            foreach (CT, c, it)
            {
                FUZZ_ASSERT(KEY(it.ref) == mi->first && VAL(it.ref) == mi->second);
                ++mi, n++;
            }
            FUZZ_ASSERT(n == m.size());
            IT b0 = FN(begin)(c), e0 = FN(end)(c);
            FUZZ_ASSERT(ITF(distance)(&b0, &e0) == (long)m.size());
            size_t i = fuzz_index(&in, m.size() + 1);
            ITF(advance)(&b0, (long)i);
            FUZZ_ASSERT(ITF(index)(&b0) == i);
            FUZZ_ASSERT(ITF(done)(&b0) == (i == m.size()));
            if (i)
            {
                ITF(prev)(&b0);
                FUZZ_ASSERT(KEY(ITF(ref)(&b0)) == std::next(m.begin(), (long)i - 1)->first);
            }
            break;
        }
        case 19: /* capacity */
        {
            size_t cap = FN(capacity)(c);
            size_t r = fuzz_index(&in, 2 * FUZZ_MAX_SIZE);
            FN(reserve)(c, r);
            FUZZ_ASSERT(FN(capacity)(c) >= r && FN(capacity)(c) >= cap);
            if (k & 1)
            {
                FN(shrink_to_fit)(c);
                FUZZ_ASSERT(FN(capacity)(c) == m.size());
            }
            FUZZ_ASSERT(FN(max_size)() >= FUZZ_MAX_SIZE);
            break;
        }
        case 20: /* free and reuse */
            FN(free)(c);
            m.clear();
            break;
#if ISMAP
        case 21: /* insert_or_assign */
        case 22: /* insert_or_assign_found */
        {
            if (m.size() >= FUZZ_MAX_SIZE)
                break;
            bool had = m.count(k) > 0;
            int found = -1;
            IT it = op == 21 ? FN(insert_or_assign)(c, MAKE(k, v)) : FN(insert_or_assign_found)(c, MAKE(k, v), &found);
            m[k] = v;
            if (op == 22)
                FUZZ_ASSERT(found == (int)had);
            FUZZ_ASSERT(ITF(index)(&it) == (size_t)std::distance(m.begin(), m.find(k)));
            break;
        }
#endif
        default: /* init_from: an empty container with the same methods */
        {
            CT e = FN(init_from)(c);
            FUZZ_ASSERT(FN(empty)(&e) && e.compare == c->compare && e.free == c->free && e.copy == c->copy);
            FN(free)(&e);
            break;
        }
        }
        JOIN(RUN, check)(&a, ma);
        JOIN(RUN, check)(&b, mb);
    }
    FN(free)(&a);
    FN(free)(&b);
}

#undef FN
#undef IT
#undef ITF
