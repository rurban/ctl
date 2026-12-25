/* Shared libFuzzer driver for the open-addressing maps ctl/swisstable.h and
   ctl/hashmap.h (identical API) with int keys and values.
   Define before including: FZ_A (e.g. swiss_int_int), FZ_INIT(hash, equal)
   returning a fresh map (hash NULL: the container's default), FZ_RUN.
   Model: std::unordered_map<int, int>.
   SPDX-License-Identifier: MIT */

#define FZ_IT JOIN(FZ_A, it)
#define FZ_F(name) JOIN(FZ_A, name)

typedef std::unordered_map<int, int> model;

static int fz_weak;
static int fz_mod;

static size_t fz_hash(int *k)
{
    unsigned v = (unsigned)*k;
    return fz_weak == 1 ? v % 8 : (size_t)v * 0x9E3779B97F4A7C15ULL;
}
static int fz_equal(int *a, int *b)
{
    return *a == *b;
}
static int fz_pred_v(int k, int v)
{
    return (((k + v) % fz_mod) + fz_mod) % fz_mod == 0;
}
static int fz_pred(int *k, int *v)
{
    return fz_pred_v(*k, *v);
}

static std::vector<std::pair<int, int>> fz_order(FZ_A *s)
{
    std::vector<std::pair<int, int>> v;
    for (FZ_IT it = FZ_F(begin)(s); !FZ_F(it_done)(&it); FZ_F(it_next)(&it))
        v.push_back({*FZ_F(it_key)(&it), *FZ_F(it_ref)(&it)});
    return v;
}

static void fz_check(FZ_A *s, const model &m)
{
    FUZZ_ASSERT(FZ_F(size)(s) == m.size());
    FUZZ_ASSERT(FZ_F(empty)(s) == m.empty());
    FUZZ_ASSERT(s->capacity > s->size);
    FUZZ_ASSERT(FZ_F(load_factor)(s) == (float)m.size() / (float)s->capacity);
    model seen;
    for (FZ_IT it = FZ_F(begin)(s); !FZ_F(it_done)(&it); FZ_F(it_next)(&it))
    {
        int k = *FZ_F(it_key)(&it);
        auto f = m.find(k);
        FUZZ_ASSERT(f != m.end() && f->second == *FZ_F(it_ref)(&it));
        FUZZ_ASSERT(seen.insert({k, 0}).second);
    }
    FUZZ_ASSERT(seen.size() == m.size());
    /* every key reachable by probing */
    for (auto &p : m)
    {
        int *v = FZ_F(find)(s, p.first);
        FUZZ_ASSERT(v && *v == p.second);
    }
}

static void FZ_RUN(fuzz_in *in)
{
    fz_weak = fuzz_u8(in) % 3; // 0 strong, 1 weak (key % 8), 2 container default
    FZ_A s[2];
    model m[2];
    for (int i = 0; i < 2; i++)
        s[i] = fz_weak == 2 ? FZ_INIT(NULL, NULL) : FZ_INIT(fz_hash, fz_equal);
    const int R = 40;
    while (fuzz_more(in))
    {
        unsigned op = fuzz_op(in, 32);
        int t = fuzz_u8(in) & 1;
        FZ_A *a = &s[t], *b = &s[!t];
        model &ma = m[t], &mb = m[!t];
#ifdef FZ_TRACE
        fprintf(stderr, "op %u on %d, sizes %zu %zu\n", op, t, ma.size(), mb.size());
#endif
        bool full = ma.size() >= FUZZ_MAX_SIZE;
        switch (op)
        {
        case 0:
        case 1: { // insert keeps, insert_or_assign replaces
            int k = fuzz_int(in, R), v = fuzz_int(in, 1000);
            if (full) break;
            if (op)
            {
                FUZZ_ASSERT(FZ_F(insert_or_assign)(a, k, v) == !ma.count(k));
                ma[k] = v;
            }
            else
                FUZZ_ASSERT(FZ_F(insert)(a, k, v) == ma.insert({k, v}).second);
            break;
        }
        case 2: { // emplace: keeps
            int k = fuzz_int(in, R), v = fuzz_int(in, 1000);
            if (full) break;
            FZ_IT it = FZ_F(emplace)(a, k, &v);
            auto r = ma.insert({k, v});
            FUZZ_ASSERT(*FZ_F(it_key)(&it) == k && *FZ_F(it_ref)(&it) == r.first->second);
            break;
        }
        case 3: { // emplace_hint at begin, end or equal_range(k2)
            int k = fuzz_int(in, R), v = fuzz_int(in, 1000), k2 = fuzz_int(in, R);
            unsigned how = fuzz_u8(in) % 3;
            if (full) break;
            FZ_IT pos = FZ_F(begin)(a), hi;
            if (how == 1)
                pos = FZ_F(end)(a);
            else if (how == 2)
                FZ_F(equal_range)(a, k2, &pos, &hi);
            FZ_IT it = FZ_F(emplace_hint)(&pos, k, &v);
            auto r = ma.insert({k, v});
            FUZZ_ASSERT(*FZ_F(it_key)(&it) == k && *FZ_F(it_ref)(&it) == r.first->second);
            break;
        }
        case 4: { // erase
            int k = fuzz_int(in, R);
            FUZZ_ASSERT(FZ_F(erase)(a, k) == (ma.erase(k) == 1));
            break;
        }
        case 5: { // extract
            int k = fuzz_int(in, R);
            int v = 12345;
            bool found = FZ_F(extract)(a, k, &v);
            auto f = ma.find(k);
            FUZZ_ASSERT(found == (f != ma.end()));
            if (found)
            {
                FUZZ_ASSERT(v == f->second);
                ma.erase(f);
            }
            break;
        }
        case 6: { // find, at, contains, count; modify through the pointer
            int k = fuzz_int(in, R);
            int *v = FZ_F(find)(a, k);
            auto f = ma.find(k);
            FUZZ_ASSERT(FZ_F(contains)(a, k) == (f != ma.end()));
            FUZZ_ASSERT(FZ_F(count)(a, k) == ma.count(k));
            if (f != ma.end())
            {
                FUZZ_ASSERT(v && *v == f->second);
                FUZZ_ASSERT(FZ_F(at)(a, k) == v);
                *v += 5;
                f->second += 5;
            }
            else
                FUZZ_ASSERT(!v);
            break;
        }
        case 7: { // equal_range
            int k = fuzz_int(in, R);
            FZ_IT lo, hi;
            FZ_F(equal_range)(a, k, &lo, &hi);
            size_t n = 0;
            for (FZ_IT it = lo; !FZ_F(it_done)(&it) && it.entry != hi.entry; FZ_F(it_next)(&it))
            {
                FUZZ_ASSERT(*FZ_F(it_key)(&it) == k && *FZ_F(it_ref)(&it) == ma[k]);
                n++;
            }
            FUZZ_ASSERT(n == ma.count(k));
            break;
        }
        case 8: { // insert_range from b at an advanced position: keeps
            if (ma.size() + mb.size() > FUZZ_MAX_SIZE) break;
            size_t j = fuzz_index(in, mb.size() + 1);
            auto o = fz_order(b);
            FZ_IT r = FZ_F(begin)(b);
            for (size_t i = 0; i < j; i++)
                FZ_F(it_next)(&r);
            FZ_F(insert_range)(a, &r);
            for (size_t i = j; i < o.size(); i++)
                ma.insert(o[i]);
            break;
        }
        case 9: { // insert_range from itself is a no-op
            FZ_IT r = FZ_F(begin)(a);
            FZ_F(insert_range)(a, &r);
            break;
        }
        case 10: { // erase_if
            fz_mod = 1 + fuzz_u8(in) % 5;
            size_t n = FZ_F(erase_if)(a, fz_pred);
            size_t e = std::erase_if(ma, [](const auto &p) { return fz_pred_v(p.first, p.second); });
            FUZZ_ASSERT(n == e);
            break;
        }
        case 11: { // merge b into a: moves absent keys
            if (ma.size() + mb.size() > FUZZ_MAX_SIZE) break;
            FZ_F(merge)(a, b);
            for (auto it = mb.begin(); it != mb.end();)
                if (ma.insert(*it).second)
                    it = mb.erase(it);
                else
                    ++it;
            break;
        }
        case 12: // merge with itself is a no-op
            FZ_F(merge)(a, a);
            break;
        case 13: { // equal
            bool eq = ma == mb;
            FUZZ_ASSERT(FZ_F(equal)(a, b) == eq);
            break;
        }
        case 14: // clear
            FZ_F(clear)(a);
            ma.clear();
            break;
        case 15: { // rehash
            size_t n = fuzz_u8(in) % 200;
            size_t cap = a->capacity;
            FUZZ_ASSERT(FZ_F(rehash)(a, n));
            FUZZ_ASSERT(a->capacity >= cap && a->capacity >= n);
            break;
        }
        case 16: { // reserve
            size_t n = fuzz_u8(in) % 200;
            FUZZ_ASSERT(FZ_F(reserve)(a, n));
            FUZZ_ASSERT((float)a->capacity * a->max_load_factor >= (float)n);
            break;
        }
        case 17: { // max_load_factor 0.125 .. 2
            float f = 0.125f * (float)(1 + fuzz_u8(in) % 16);
            FZ_F(max_load_factor)(a, f);
            FUZZ_ASSERT(a->max_load_factor == f);
            break;
        }
        case 18: // swap
            FZ_F(swap)(a, b);
            std::swap(ma, mb);
            break;
        case 19: { // copy
            FZ_A c = FZ_F(copy)(a);
            FUZZ_ASSERT(FZ_F(equal)(&c, a) && FZ_F(equal)(a, &c));
            fz_check(&c, ma);
            int k = fuzz_int(in, R);
            model mc = ma;
            if (mc.size() < FUZZ_MAX_SIZE)
            {
                FZ_F(insert)(&c, k, 1);
                mc.insert({k, 1});
                fz_check(&c, mc);
                fz_check(a, ma);
            }
            FZ_F(free)(&c);
            break;
        }
        case 20: // assign b = a
            FZ_F(assign)(b, a);
            mb = ma;
            break;
        case 21: { // init_from, then use it
            FZ_A c = FZ_F(init_from)(a);
            FUZZ_ASSERT(c.max_load_factor == a->max_load_factor);
            model mc;
            fz_check(&c, mc);
            int k = fuzz_int(in, R);
            FZ_F(insert)(&c, k, 2);
            mc[k] = 2;
            fz_check(&c, mc);
            FZ_F(free)(&c);
            break;
        }
        case 22: { // iteration and modification through it_ref
            auto o = fz_order(a);
            FUZZ_ASSERT(o.size() == ma.size());
            if (o.empty())
            {
                FZ_IT it = FZ_F(begin)(a);
                FUZZ_ASSERT(FZ_F(it_done)(&it));
                break;
            }
            size_t j = fuzz_index(in, o.size());
            FZ_IT it = FZ_F(begin)(a);
            for (size_t i = 0; i < j; i++)
                FZ_F(it_next)(&it);
            FUZZ_ASSERT(*FZ_F(it_key)(&it) == o[j].first);
            *FZ_F(it_ref)(&it) -= 1;
            ma[o[j].first] -= 1;
            FZ_IT e = FZ_F(end)(a);
            FUZZ_ASSERT(FZ_F(it_done)(&e));
            break;
        }
        case 23: // free and re-init
            FZ_F(free)(a);
            *a = fz_weak == 2 ? FZ_INIT(NULL, NULL) : FZ_INIT(fz_hash, fz_equal);
            ma.clear();
            break;
        case 24: // max_size
            FUZZ_ASSERT(FZ_F(max_size)() > FUZZ_MAX_SIZE);
            break;
        default: { // insert a run of consecutive keys
            int k = fuzz_int(in, R);
            int n = fuzz_u8(in) % 16;
            for (int i = 0; i < n && ma.size() < FUZZ_MAX_SIZE; i++)
            {
                FZ_F(insert)(a, k + i, i);
                ma.insert({k + i, i});
            }
            break;
        }
        }
        fz_check(a, ma);
        fz_check(b, mb);
    }
    FZ_F(free)(&s[0]);
    FZ_F(free)(&s[1]);
}
