/* Shared libFuzzer driver for unordered_map, included by fuzz_unordered_map.cc
   once per pair type. Define before including:
     FZ_T, FZ_A (e.g. umap_kv), FZ_MK(key, value) owned pair, FZ_KEY(T *) int key,
     FZ_DEL(T) free an owned pair, FZ_RUN name of the generated driver.
   The pair's value is the int member `value`. Model: std::unordered_map<int, int>.
   SPDX-License-Identifier: MIT */

static int FZ_F(_fz_weak);
static int FZ_F(_fz_mod);
static int FZ_F(_fz_gen);

static size_t FZ_F(_fz_hash)(FZ_T *x)
{
    unsigned v = (unsigned)FZ_KEY(x);
    return FZ_F(_fz_weak) ? v % 8 : (size_t)v * 0x9E3779B97F4A7C15ULL;
}
static int FZ_F(_fz_equal)(FZ_T *a, FZ_T *b)
{
    return FZ_KEY(a) == FZ_KEY(b);
}
static int FZ_F(_fz_pred_v)(int k, int v)
{
    int m = FZ_F(_fz_mod);
    return (((k + v) % m) + m) % m == 0;
}
static int FZ_F(_fz_pred)(FZ_T *x)
{
    return FZ_F(_fz_pred_v)(FZ_KEY(x), x->value);
}
static std::pair<int, int> FZ_F(_fz_gen_v)(void)
{
    int g = FZ_F(_fz_gen)++;
    return {(g * 7) % 41 - 20, g};
}
static FZ_T FZ_F(_fz_genf)(void)
{
    std::pair<int, int> p = FZ_F(_fz_gen_v)();
    return FZ_MK(p.first, p.second);
}
static std::pair<int, int> FZ_F(_fz_unop_v)(int k, int v)
{
    return {(k * 3) % 29, v + k};
}
static FZ_T FZ_F(_fz_unop)(FZ_T *x)
{
    std::pair<int, int> p = FZ_F(_fz_unop_v)(FZ_KEY(x), x->value);
    return FZ_MK(p.first, p.second);
}

/* pairs in iteration order */
static std::vector<std::pair<int, int>> FZ_F(_fz_order)(FZ_A *s)
{
    std::vector<std::pair<int, int>> v;
    foreach (FZ_A, s, it)
        v.push_back({FZ_KEY(it.ref), it.ref->value});
    return v;
}

static void FZ_F(_fz_check)(FZ_A *s, const model &m)
{
    FUZZ_ASSERT(FZ_F(size)(s) == m.size());
    FUZZ_ASSERT(!FZ_F(empty)(s) == !m.empty());
    model seen;
    foreach (FZ_A, s, it)
    {
        int k = FZ_KEY(it.ref);
        auto f = m.find(k);
        FUZZ_ASSERT(f != m.end() && f->second == it.ref->value);
        FUZZ_ASSERT(seen.insert({k, 0}).second);
        FUZZ_ASSERT((size_t)(it.buckets - s->buckets) == FZ_F(bucket)(s, *it.ref));
    }
    FUZZ_ASSERT(seen.size() == m.size());
    size_t bc = FZ_F(bucket_count)(s);
    if (bc)
    {
        size_t sum = 0;
        for (size_t i = 0; i < bc; i++)
            sum += FZ_F(bucket_size)(s, i);
        FUZZ_ASSERT(sum == m.size());
    }
    else
        FUZZ_ASSERT(m.empty());
}

static void FZ_F(_fz_check_new)(FZ_A *s, const model &m)
{
    FZ_F(_fz_check)(s, m);
    FZ_F(free)(s);
}

static bool FZ_F(_fz_keys_equal)(const model &a, const model &b)
{
    if (a.size() != b.size())
        return false;
    for (auto &p : a)
        if (!b.count(p.first))
            return false;
    return true;
}

static void FZ_RUN(fuzz_in *in)
{
    FZ_F(_fz_weak) = fuzz_u8(in) & 1;
    FZ_F(_fz_gen) = 0;
    FZ_A s[2];
    model m[2];
    for (int i = 0; i < 2; i++)
        s[i] = FZ_F(init)(FZ_F(_fz_hash), FZ_F(_fz_equal));
    const int R = 40;
    while (fuzz_more(in))
    {
        unsigned op = fuzz_op(in, 40);
        int t = fuzz_u8(in) & 1;
        FZ_A *a = &s[t], *b = &s[!t];
        model &ma = m[t], &mb = m[!t];
#ifdef FZ_TRACE
        fprintf(stderr, "op %u on %d, sizes %zu %zu\n", op, t, ma.size(), mb.size());
#endif
        bool full = ma.size() >= FUZZ_MAX_SIZE;
        switch (op)
        {
        case 0: { // insert: keeps an existing value
            int k = fuzz_int(in, R), v = fuzz_int(in, 1000);
            if (full) break;
            FZ_F(insert)(a, FZ_MK(k, v));
            ma.insert({k, v});
            break;
        }
        case 1: { // insert_found
            int k = fuzz_int(in, R), v = fuzz_int(in, 1000);
            if (full) break;
            int found = -1;
            FZ_IT it = FZ_F(insert_found)(a, FZ_MK(k, v), &found);
            auto r = ma.insert({k, v});
            FUZZ_ASSERT(found == !r.second);
            FUZZ_ASSERT(FZ_KEY(it.ref) == k && it.ref->value == r.first->second);
            break;
        }
        case 2: { // insert_or_assign
            int k = fuzz_int(in, R), v = fuzz_int(in, 1000);
            if (full) break;
            FZ_IT it = FZ_F(insert_or_assign)(a, FZ_MK(k, v));
            ma[k] = v;
            FUZZ_ASSERT(FZ_KEY(it.ref) == k && it.ref->value == v);
            break;
        }
        case 3: { // insert_or_assign_found
            int k = fuzz_int(in, R), v = fuzz_int(in, 1000);
            if (full) break;
            int found = -1;
            FZ_IT it = FZ_F(insert_or_assign_found)(a, FZ_MK(k, v), &found);
            FUZZ_ASSERT(found == (int)ma.count(k));
            ma[k] = v;
            FUZZ_ASSERT(FZ_KEY(it.ref) == k && it.ref->value == v);
            break;
        }
        case 4: { // emplace / emplace_found
            int k = fuzz_int(in, R), v = fuzz_int(in, 1000);
            bool fnd = fuzz_u8(in) & 1;
            if (full) break;
            FZ_T p = FZ_MK(k, v);
            int found = -1;
            FZ_IT it = fnd ? FZ_F(emplace_found)(a, &p, &found) : FZ_F(emplace)(a, &p);
            auto r = ma.insert({k, v});
            if (fnd)
                FUZZ_ASSERT(found == !r.second);
            FUZZ_ASSERT(FZ_KEY(it.ref) == k && it.ref->value == r.first->second);
            break;
        }
        case 5: { // emplace_hint at find(k2), begin or end
            int k = fuzz_int(in, R), v = fuzz_int(in, 1000), k2 = fuzz_int(in, R);
            unsigned how = fuzz_u8(in) % 3;
            if (full) break;
            FZ_IT pos;
            if (how == 0)
            {
                FZ_T key = FZ_MK(k2, 0);
                pos = FZ_F(find)(a, key);
                FZ_DEL(key);
            }
            else if (how == 1)
                pos = FZ_F(begin)(a);
            else
                pos = FZ_F(end)(a);
            FZ_T p = FZ_MK(k, v);
            FZ_IT it = FZ_F(emplace_hint)(&pos, &p);
            auto r = ma.insert({k, v});
            FUZZ_ASSERT(FZ_KEY(it.ref) == k && it.ref->value == r.first->second);
            break;
        }
        case 6: { // erase
            int k = fuzz_int(in, R);
            FZ_T key = FZ_MK(k, 0);
            FZ_F(erase)(a, key);
            FZ_DEL(key);
            ma.erase(k);
            break;
        }
        case 7: { // extract
            int k = fuzz_int(in, R);
            FZ_T key = FZ_MK(k, 0);
            bool found = false;
            FZ_T p = FZ_F(extract)(a, key, &found);
            FZ_DEL(key);
            auto f = ma.find(k);
            FUZZ_ASSERT(found == (f != ma.end()));
            if (found)
            {
                FUZZ_ASSERT(FZ_KEY(&p) == k && p.value == f->second);
                ma.erase(f);
                FZ_DEL(p);
            }
            break;
        }
        case 8: { // find, at
            int k = fuzz_int(in, R);
            FZ_T key = FZ_MK(k, 0);
            FZ_IT it = FZ_F(find)(a, key);
            auto f = ma.find(k);
            if (f != ma.end())
            {
                FUZZ_ASSERT(!FZ_F(it_done)(&it) && FZ_KEY(it.ref) == k && it.ref->value == f->second);
                FZ_T *at = FZ_F(at)(a, key);
                FUZZ_ASSERT(at == it.ref);
                at->value++;
                f->second++;
            }
            else
                FUZZ_ASSERT(FZ_F(it_done)(&it));
            FZ_DEL(key);
            break;
        }
        case 9: { // count, contains (both consume the key)
            int k = fuzz_int(in, R);
            FUZZ_ASSERT(FZ_F(count)(a, FZ_MK(k, 0)) == ma.count(k));
            FUZZ_ASSERT(FZ_F(contains)(a, FZ_MK(k, 0)) == (ma.count(k) == 1));
            break;
        }
        case 10: { // equal_range
            int k = fuzz_int(in, R);
            FZ_T key = FZ_MK(k, 0);
            FZ_IT lo, hi;
            FZ_F(equal_range)(a, key, &lo, &hi);
            FZ_DEL(key);
            size_t n = 0;
            for (FZ_IT it = lo; !FZ_F(it_done)(&it) && it.node != hi.node; FZ_F(it_next)(&it))
            {
                FUZZ_ASSERT(FZ_KEY(it.ref) == k);
                n++;
            }
            FUZZ_ASSERT(n == ma.count(k));
            break;
        }
        case 11: // clear
            FZ_F(clear)(a);
            ma.clear();
            break;
        case 12: { // erase_if / remove_if
            FZ_F(_fz_mod) = 1 + fuzz_u8(in) % 5;
            bool rem = fuzz_u8(in) & 1;
            size_t n = rem ? FZ_F(remove_if)(a, FZ_F(_fz_pred)) : FZ_F(erase_if)(a, FZ_F(_fz_pred));
            size_t e = std::erase_if(ma, [&](const auto &p) { return FZ_F(_fz_pred_v)(p.first, p.second); });
            FUZZ_ASSERT(n == e);
            break;
        }
        case 13: { // rehash / reserve
            size_t n = fuzz_u8(in) % 100;
            if (fuzz_u8(in) & 1)
                FZ_F(rehash)(a, n);
            else
            {
                FZ_F(reserve)(a, n);
                FUZZ_ASSERT(FZ_F(bucket_count)(a) >= n);
            }
            break;
        }
        case 14: { // max_load_factor, load_factor, max_bucket_count
            float f = 0.25f * (float)(1 + fuzz_u8(in) % 8);
            FZ_F(max_load_factor)(a, f);
            FUZZ_ASSERT(a->max_load_factor == f);
            FUZZ_ASSERT(FZ_F(load_factor)(a) == (float)ma.size() / (float)FZ_F(bucket_count)(a));
            (void)FZ_F(max_bucket_count)(a);
            break;
        }
        case 15: { // copy, equal
            FZ_A c = FZ_F(copy)(a);
            FUZZ_ASSERT(FZ_F(equal)(&c, a));
            FZ_F(_fz_check_new)(&c, ma);
            break;
        }
        case 16: // copy-assign b = copy(a)
            FZ_F(free)(b);
            *b = FZ_F(copy)(a);
            mb = ma;
            break;
        case 17: // swap
            FZ_F(swap)(a, b);
            std::swap(ma, mb);
            break;
        case 18: // equal: keys only
            FUZZ_ASSERT(FZ_F(equal)(a, b) == FZ_F(_fz_keys_equal)(ma, mb));
            break;
        case 19: { // union, merge: a's value wins
            bool mg = fuzz_u8(in) & 1;
            FZ_A c = mg ? FZ_F(merge)(a, b) : FZ_F(union)(a, b);
            model mc = ma;
            mc.insert(mb.begin(), mb.end());
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 20: { // intersection, difference, symmetric_difference
            unsigned which = fuzz_u8(in) % 3;
            FZ_A c;
            model mc;
            if (which == 0)
            {
                c = FZ_F(intersection)(a, b);
                for (auto &p : ma)
                    if (mb.count(p.first))
                        mc.insert(p);
            }
            else if (which == 1)
            {
                c = FZ_F(difference)(a, b);
                for (auto &p : ma)
                    if (!mb.count(p.first))
                        mc.insert(p);
            }
            else
            {
                c = FZ_F(symmetric_difference)(a, b);
                for (auto &p : ma)
                    if (!mb.count(p.first))
                        mc.insert(p);
                for (auto &p : mb)
                    if (!ma.count(p.first))
                        mc.insert(p);
            }
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 21: { // union_range / merge_range / intersection_range with advanced iterators
            unsigned which = fuzz_u8(in) % 3;
            size_t j1 = fuzz_index(in, ma.size() + 1), j2 = fuzz_index(in, mb.size() + 1);
            auto o1 = FZ_F(_fz_order)(a), o2 = FZ_F(_fz_order)(b);
            FZ_IT r1 = FZ_F(begin)(a), r2 = FZ_F(begin)(b);
            if (which == 0)
                FZ_F(it_advance)(&r1, (long)j1);
            FZ_F(it_advance)(&r2, (long)j2);
            model mc;
            FZ_A c;
            if (which == 0)
            {
                c = FZ_F(union_range)(&r1, &r2);
                mc.insert(o1.begin() + j1, o1.end());
                mc.insert(o2.begin() + j2, o2.end());
            }
            else if (which == 1)
            {
                c = FZ_F(merge_range)(&r1, &r2);
                mc = ma;
                mc.insert(o2.begin() + j2, o2.end());
            }
            else
            {
                c = FZ_F(intersection_range)(&r1, &r2);
                for (size_t i = j2; i < o2.size(); i++)
                    if (ma.count(o2[i].first))
                        mc.insert(o2[i]);
            }
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 22: { // insert_range / insert_generic from b, from an advanced position
            if (ma.size() + mb.size() > FUZZ_MAX_SIZE) break;
            bool gen = fuzz_u8(in) & 1;
            size_t j = fuzz_index(in, mb.size() + 1);
            auto o = FZ_F(_fz_order)(b);
            FZ_IT r = FZ_F(begin)(b);
            FZ_F(it_advance)(&r, (long)j);
            if (gen)
                FZ_F(insert_generic)(a, &r);
            else
                FZ_F(insert_range)(a, &r);
            ma.insert(o.begin() + j, o.end());
            break;
        }
        case 23: { // erase_generic with b's keys from an advanced position
            size_t j = fuzz_index(in, mb.size() + 1);
            auto o = FZ_F(_fz_order)(b);
            FZ_IT r = FZ_F(begin)(b);
            FZ_F(it_advance)(&r, (long)j);
            FZ_F(erase_generic)(a, &r);
            for (size_t i = j; i < o.size(); i++)
                ma.erase(o[i].first);
            break;
        }
        case 24: { // iteration: begin/next/advance (also negative)/end/done, modify through ref
            auto o = FZ_F(_fz_order)(a);
            if (o.empty())
            {
                FZ_IT it = FZ_F(begin)(a);
                FUZZ_ASSERT(FZ_F(it_done)(&it));
                break;
            }
            long j = (long)fuzz_index(in, o.size());
            bool neg = fuzz_u8(in) & 1;
            FZ_IT it = FZ_F(begin)(a);
            if (neg)
            {
                FZ_F(it_next)(&it);
                FZ_F(it_advance)(&it, j - (long)o.size());
            }
            else
                FZ_F(it_advance)(&it, j);
            FUZZ_ASSERT(!FZ_F(it_done)(&it) && FZ_KEY(it.ref) == o[j].first);
            FZ_F(it_ref)(&it)->value += 3;
            ma[o[j].first] += 3;
            FZ_IT e = FZ_F(end)(a);
            FUZZ_ASSERT(FZ_F(it_done)(&e));
            break;
        }
        case 25: { // find_if / find_if_not
            FZ_F(_fz_mod) = 1 + fuzz_u8(in) % 5;
            bool nt = fuzz_u8(in) & 1;
            FZ_IT it = nt ? FZ_F(find_if_not)(a, FZ_F(_fz_pred)) : FZ_F(find_if)(a, FZ_F(_fz_pred));
            bool any = false;
            for (auto &p : ma)
                any |= FZ_F(_fz_pred_v)(p.first, p.second) != nt;
            FUZZ_ASSERT(FZ_F(it_done)(&it) == !any);
            if (any)
                FUZZ_ASSERT(FZ_F(_fz_pred)(it.ref) != nt);
            break;
        }
        case 26: { // all_of / any_of / none_of / count_if
            FZ_F(_fz_mod) = 1 + fuzz_u8(in) % 5;
            size_t n = 0;
            for (auto &p : ma)
                n += FZ_F(_fz_pred_v)(p.first, p.second);
            FUZZ_ASSERT(FZ_F(count_if)(a, FZ_F(_fz_pred)) == n);
            FUZZ_ASSERT(FZ_F(all_of)(a, FZ_F(_fz_pred)) == (n == ma.size()));
            FUZZ_ASSERT(FZ_F(any_of)(a, FZ_F(_fz_pred)) == (n > 0));
            FUZZ_ASSERT(FZ_F(none_of)(a, FZ_F(_fz_pred)) == (n == 0));
            break;
        }
        case 27: { // copy_if, then use the result
            FZ_F(_fz_mod) = 1 + fuzz_u8(in) % 5;
            int k = fuzz_int(in, R);
            FZ_A c = FZ_F(copy_if)(a, FZ_F(_fz_pred));
            model mc;
            for (auto &p : ma)
                if (FZ_F(_fz_pred_v)(p.first, p.second))
                    mc.insert(p);
            FZ_F(_fz_check)(&c, mc);
            FZ_T key = FZ_MK(k, 0);
            FZ_F(erase)(&c, key);
            FZ_DEL(key);
            mc.erase(k);
            FZ_F(insert_or_assign)(&c, FZ_MK(k, 7));
            mc[k] = 7;
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 28: { // generate
            int g = FZ_F(_fz_gen);
            FZ_F(generate)(a, FZ_F(_fz_genf));
            FZ_F(_fz_gen) = g;
            size_t n = ma.size();
            ma.clear();
            for (size_t i = 0; i < n; i++)
                ma.insert(FZ_F(_fz_gen_v)());
            break;
        }
        case 29: { // generate_n
            size_t n = fuzz_u8(in) % (FUZZ_MAX_SIZE + 1);
            int g = FZ_F(_fz_gen);
            FZ_F(generate_n)(a, n, FZ_F(_fz_genf));
            FZ_F(_fz_gen) = g;
            ma.clear();
            for (size_t i = 0; i < n; i++)
                ma.insert(FZ_F(_fz_gen_v)());
            break;
        }
        case 30: { // transform, then use the result. First pair per new key wins,
                   // in a's iteration order
            int k = fuzz_int(in, R);
            auto o = FZ_F(_fz_order)(a);
            FZ_A c = FZ_F(transform)(a, FZ_F(_fz_unop));
            model mc;
            for (auto &p : o)
                mc.insert(FZ_F(_fz_unop_v)(p.first, p.second));
            FZ_F(_fz_check)(&c, mc);
            FZ_T key = FZ_MK(k, 0);
            FZ_F(erase)(&c, key);
            FZ_DEL(key);
            mc.erase(k);
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 31: { // init_from: empty with the same hash/equal, then use it
            int k = fuzz_int(in, R);
            FZ_A c = FZ_F(init_from)(a);
            model mc;
            FZ_F(_fz_check)(&c, mc);
            FZ_T key = FZ_MK(k, 0);
            FZ_IT f = FZ_F(find)(&c, key);
            FUZZ_ASSERT(FZ_F(it_done)(&f));
            FZ_F(erase)(&c, key);
            FZ_DEL(key);
            FZ_F(insert_or_assign)(&c, FZ_MK(k, 1));
            mc[k] = 1;
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 32: { // bucket / bucket_size of a key
            int k = fuzz_int(in, R);
            FZ_T key = FZ_MK(k, 0);
            size_t bi = FZ_F(bucket)(a, key);
            FUZZ_ASSERT(bi < FZ_F(bucket_count)(a));
            size_t n = 0;
            for (JOIN(FZ_A, node) *node = a->buckets[bi]; node; node = node->next)
                n += FZ_KEY(&node->value) == k;
            FUZZ_ASSERT(n == ma.count(k));
            FUZZ_ASSERT(FZ_F(bucket_size)(a, bi) >= n);
            FZ_DEL(key);
            break;
        }
        case 33: // max_size
            FUZZ_ASSERT(FZ_F(max_size)() > FUZZ_MAX_SIZE);
            break;
        case 34: // free and re-init
            FZ_F(free)(a);
            ma.clear();
            FZ_F(_fz_check)(a, ma);
            *a = FZ_F(init)(FZ_F(_fz_hash), FZ_F(_fz_equal));
            break;
        case 35: { // inserter
            int k = fuzz_int(in, R), v = fuzz_int(in, 1000);
            if (full) break;
            FZ_F(inserter)(a, FZ_MK(k, v));
            ma.insert({k, v});
            break;
        }
        case 36: { // insert_range from itself is a no-op
            FZ_IT r = FZ_F(begin)(a);
            FZ_F(insert_range)(a, &r);
            break;
        }
        default: { // erase every key via iteration order
            auto o = FZ_F(_fz_order)(a);
            for (auto &p : o)
            {
                FZ_T key = FZ_MK(p.first, 0);
                FZ_F(erase)(a, key);
                FZ_DEL(key);
            }
            ma.clear();
            break;
        }
        }
        FZ_F(_fz_check)(a, ma);
        FZ_F(_fz_check)(b, mb);
    }
    FZ_F(free)(&s[0]);
    FZ_F(free)(&s[1]);
}

#undef FZ_T
#undef FZ_A
#undef FZ_MK
#undef FZ_KEY
#undef FZ_DEL
#undef FZ_RUN
