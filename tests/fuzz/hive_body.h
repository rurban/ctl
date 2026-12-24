/* Harness body for fuzz_hive.cc, included once per instantiation with
   CT, ELT, RUN, KEY(p), VAL(p), MAKE(k,v), BORROW(kp), INITC, PRED.
   The model tracks every live element by its (stable) address and value, and
   the LIFO stack of erased slots that the next inserts must reuse.
   SPDX-License-Identifier: MIT */

#define FN(name) JOIN(CT, name)
#define IT JOIN(CT, it)
#define ITF(name) JOIN(IT, name)

namespace JOIN(RUN, ns)
{
typedef std::pair<int, int> V;
struct Model
{
    std::map<ELT *, V> live;   /* address -> value */
    std::vector<ELT *> freed;  /* erased slots, top = back */
};

static V val(ELT *p)
{
    return V(KEY(p), VAL(p));
}

/* iteration order as (address, value) */
static std::vector<std::pair<ELT *, V>> seq(CT *c)
{
    std::vector<std::pair<ELT *, V>> s;
    foreach (CT, c, it)
        s.push_back({it.ref, val(it.ref)});
    return s;
}

static void check(CT *c, Model &m)
{
    FUZZ_ASSERT(FN(size)(c) == m.live.size());
    FUZZ_ASSERT(FN(empty)(c) == m.live.empty());
    FUZZ_ASSERT(FN(capacity)(c) >= FN(size)(c));
    size_t n = 0;
    foreach (CT, c, it)
    {
        auto f = m.live.find(it.ref);
        FUZZ_ASSERT(f != m.live.end());
        FUZZ_ASSERT(f->second == val(it.ref));
        n++;
    }
    FUZZ_ASSERT(n == m.live.size());
    IT e = FN(end)(c);
    FUZZ_ASSERT(ITF(done)(&e));
}

/* expect an insert to land in the most recently erased slot, else a new one */
static void inserted(Model &m, IT *it, int k, int v)
{
    FUZZ_ASSERT(!ITF(done)(it));
    ELT *p = ITF(ref)(it);
    if (!m.freed.empty())
    {
        FUZZ_ASSERT(p == m.freed.back());
        m.freed.pop_back();
    }
    FUZZ_ASSERT(!m.live.count(p));
    FUZZ_ASSERT(KEY(p) == k && VAL(p) == v);
    m.live[p] = V(k, v);
}

static void erased(Model &m, ELT *p)
{
    m.live.erase(p);
    m.freed.push_back(p);
}

/* is p inside one of c's blocks */
static bool owned(CT *c, ELT *p)
{
    for (JOIN(CT, block) *b = c->head; b; b = b->next)
        if (p >= b->data && p < b->data + b->cap)
            return true;
    return false;
}

/* vector-of-values equality like hive.equal (KEY only for the own type, which
   compares by key) */
static bool same(const std::vector<std::pair<ELT *, V>> &x, const std::vector<std::pair<ELT *, V>> &y, bool keyonly)
{
    if (x.size() != y.size())
        return false;
    for (size_t i = 0; i < x.size(); i++)
        if (keyonly ? x[i].second.first != y[i].second.first : x[i].second != y[i].second)
            return false;
    return true;
}
} // namespace

static void RUN(fuzz_in in)
{
    using namespace JOIN(RUN, ns);
    CT a = INITC, b = INITC;
    Model ma, mb;
    while (fuzz_more(&in))
    {
        unsigned op = fuzz_op(&in, 22);
        bool sw = fuzz_u8(&in) & 1;
        CT *c = sw ? &b : &a;
        CT *o = sw ? &a : &b;
        Model &m = sw ? mb : ma;
        Model &mo = sw ? ma : mb;
        int k = fuzz_int(&in, 16);
        int v = VALUED ? fuzz_int(&in, 4) : 0;
        int kk = k;
        ELT key = BORROW(&kk);
        switch (op)
        {
        case 0: /* insert */
        case 1: /* emplace */
        case 2: /* emplace_hint, hint ignored */
        {
            if (m.live.size() >= FUZZ_MAX_SIZE)
                break;
            ELT x = MAKE(k, v);
            IT it;
            if (op == 0)
                it = FN(insert)(c, x);
            else if (op == 1)
                it = FN(emplace)(c, &x);
            else
            {
                IT h = FN(begin)(c);
                size_t i = fuzz_index(&in, m.live.size() + 1);
                for (size_t j = 0; j < i; j++)
                    ITF(next)(&h);
                it = FN(emplace_hint)(&h, &x);
            }
            inserted(m, &it, k, v);
            break;
        }
        case 3: /* erase_it */
        {
            if (m.live.empty())
                break;
            auto s = seq(c);
            size_t i = fuzz_index(&in, s.size());
            IT it = FN(begin)(c);
            for (size_t j = 0; j < i; j++)
                ITF(next)(&it);
            FUZZ_ASSERT(ITF(ref)(&it) == s[i].first);
            IT nx = FN(erase_it)(&it);
            erased(m, s[i].first);
            if (i + 1 < s.size())
                FUZZ_ASSERT(ITF(ref)(&nx) == s[i + 1].first);
            else
                FUZZ_ASSERT(ITF(done)(&nx));
            break;
        }
        case 4: /* remove_if / erase_if */
        {
            auto s = seq(c);
            size_t n = (k & 1) ? FN(remove_if)(c, PRED) : FN(erase_if)(c, PRED);
            size_t mn = 0;
            for (auto &e : s)
                if (e.second.first % 3 == 0)
                    erased(m, e.first), mn++;
            FUZZ_ASSERT(n == mn);
            break;
        }
        case 5: /* clear */
            FN(clear)(c);
            m = Model();
            break;
        case 6: /* swap */
            FN(swap)(c, o);
            std::swap(m, mo);
            break;
        case 7: /* copy, equal to its source */
        {
            CT cp = FN(copy)(c);
            FUZZ_ASSERT(FN(equal)(&cp, c));
            FUZZ_ASSERT(same(seq(&cp), seq(c), false));
            FN(free)(&cp);
            break;
        }
        case 8: /* equal */
            FUZZ_ASSERT(FN(equal)(c, o) == same(seq(c), seq(o), KEYONLY));
            break;
        case 9: /* find, contains, count */
        {
            auto s = seq(c);
            size_t cnt = 0;
            ELT *first = NULL;
            for (auto &e : s)
                if (e.second.first == k)
                {
                    cnt++;
                    if (!first)
                        first = e.first;
                }
            IT it = FN(find)(c, key);
            if (first)
                FUZZ_ASSERT(ITF(ref)(&it) == first);
            else
                FUZZ_ASSERT(ITF(done)(&it));
            FUZZ_ASSERT(FN(contains)(c, key) == (first != NULL));
            FUZZ_ASSERT(FN(count)(c, key) == cnt);
            break;
        }
        case 10: /* insert_range from self or other, starting at the i-th element */
        {
            bool self = fuzz_u8(&in) & 1;
            CT *src = self ? c : o;
            auto s = seq(src);
            size_t i = fuzz_index(&in, s.size() + 1);
            if (m.live.size() + s.size() - i > 2 * FUZZ_MAX_SIZE)
                break;
            IT r = FN(begin)(src);
            for (size_t j = 0; j < i; j++)
                ITF(next)(&r);
            /* record the slots the inserts must take: LIFO reuse, then new */
            size_t before = m.live.size();
            FN(insert_range)(c, &r);
            std::vector<V> want;
            for (size_t j = i; j < s.size(); j++)
                want.push_back(s[j].second);
            /* find the new elements: reused slots in LIFO order first */
            std::vector<std::pair<ELT *, V>> now = seq(c);
            size_t reuse = std::min(m.freed.size(), want.size());
            for (size_t j = 0; j < reuse; j++)
            {
                ELT *p = m.freed.back();
                m.freed.pop_back();
                FUZZ_ASSERT(val(p) == want[j]);
                m.live[p] = want[j];
            }
            /* the rest went to fresh slots: in iteration order after all old */
            std::vector<std::pair<ELT *, V>> fresh;
            for (auto &e : now)
                if (!m.live.count(e.first))
                    fresh.push_back(e);
            FUZZ_ASSERT(fresh.size() == want.size() - reuse);
            for (size_t j = 0; j < fresh.size(); j++)
            {
                FUZZ_ASSERT(fresh[j].second == want[reuse + j]);
                m.live[fresh[j].first] = fresh[j].second;
            }
            FUZZ_ASSERT(m.live.size() == before + want.size());
            break;
        }
        case 11: /* assign count copies */
        {
            size_t n = fuzz_index(&in, FUZZ_MAX_SIZE);
            FN(assign)(c, n, MAKE(k, v));
            m = Model();
            auto s = seq(c);
            FUZZ_ASSERT(s.size() == n);
            for (auto &e : s)
            {
                FUZZ_ASSERT(e.second == V(k, v));
                m.live[e.first] = e.second;
            }
            break;
        }
        case 12: /* assign_range from an array */
        {
            size_t n = fuzz_index(&in, 16);
            ELT arr[16];
            for (size_t j = 0; j < n; j++)
                arr[j] = MAKE(fuzz_int(&in, 16), v);
            FN(assign_range)(c, arr, arr + n);
            m = Model();
            auto s = seq(c);
            FUZZ_ASSERT(s.size() == n);
            for (size_t j = 0; j < n; j++)
            {
                FUZZ_ASSERT(s[j].second == val(&arr[j]));
                m.live[s[j].first] = s[j].second;
            }
            for (size_t j = 0; j < n; j++)
                if (c->free)
                    c->free(&arr[j]);
            break;
        }
        case 13: /* shrink_to_fit: drops empty blocks and their free slots */
        {
            FN(shrink_to_fit)(c);
            std::vector<ELT *> keep;
            for (ELT *p : m.freed)
                if (owned(c, p))
                    keep.push_back(p);
            m.freed = keep;
            for (auto &e : m.live)
                FUZZ_ASSERT(owned(c, e.first));
            break;
        }
        case 14: /* splice other into self */
            FN(splice)(c, o);
            if (c != o)
            {
                m.live.insert(mo.live.begin(), mo.live.end());
                m.freed.insert(m.freed.end(), mo.freed.begin(), mo.freed.end());
                mo = Model();
            }
            break;
        case 15: /* unique */
        {
            auto s = seq(c);
            size_t n = FN(unique)(c), mn = 0;
            for (size_t j = 1, prev = 0; j < s.size(); j++)
                if (KEYONLY ? s[j].second.first == s[prev].second.first : s[j].second == s[prev].second)
                    erased(m, s[j].first), mn++;
                else
                    prev = j;
            FUZZ_ASSERT(n == mn);
            break;
        }
        case 16: /* sort values into the iteration slots */
        {
            auto s = seq(c);
            FN(sort)(c);
            std::vector<V> vals;
            for (auto &e : s)
                vals.push_back(e.second);
            std::stable_sort(vals.begin(), vals.end(), [](const V &x, const V &y) { return x.first < y.first; });
            auto t = seq(c);
            FUZZ_ASSERT(t.size() == s.size());
            for (size_t j = 0; j < t.size(); j++)
            {
                FUZZ_ASSERT(t[j].first == s[j].first);
                FUZZ_ASSERT(t[j].second.first == vals[j].first);
                m.live[t[j].first] = t[j].second; /* sort is unstable for equal keys */
            }
            break;
        }
        case 17: /* reserve */
        {
            size_t n = fuzz_index(&in, 4 * FUZZ_MAX_SIZE);
            FN(reserve)(c, n);
            FUZZ_ASSERT(FN(capacity)(c) >= n);
            FUZZ_ASSERT(FN(max_size)() >= n);
            break;
        }
        case 18: /* free and reuse */
            FN(free)(c);
            m = Model();
            break;
        case 19: /* init_from */
        {
            CT e = FN(init_from)(c);
            FUZZ_ASSERT(FN(empty)(&e) && e.compare == c->compare && e.equal == c->equal && e.free == c->free);
            FN(free)(&e);
            break;
        }
        default: /* begin/next/end walk agrees with the element count */
        {
            IT it = FN(begin)(c);
            size_t n = 0;
            for (; !ITF(done)(&it); ITF(next)(&it))
                n++;
            FUZZ_ASSERT(n == m.live.size());
            IT e = FN(end)(c);
            FUZZ_ASSERT(ITF(ref)(&e) == NULL);
            break;
        }
        }
        check(&a, ma);
        check(&b, mb);
    }
    FN(free)(&a);
    FN(free)(&b);
}

#undef FN
#undef IT
#undef ITF
