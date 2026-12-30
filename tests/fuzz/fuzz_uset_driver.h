/* Shared libFuzzer driver for unordered_set, included by fuzz_unordered_set.cc
   and fuzz_unordered_set_cached.cc once per element type.
   Before including define:
     FZ_T          element type, with <ctl/unordered_set.h> already included
     FZ_A          container prefix, e.g. uset_int
     FZ_MK(int)    make an owned element
     FZ_VAL(T *)   its int value
     FZ_DEL(T)     free an owned element (no-op for POD)
     FZ_RUN        name of the generated driver function
   The model is std::unordered_set<int> on the element values.
   SPDX-License-Identifier: MIT */

#define FZ_IT JOIN(FZ_A, it)
#define FZ_F(name) JOIN(FZ_A, name)

static int FZ_F(_fz_weak);
static int FZ_F(_fz_mod);
static int FZ_F(_fz_gen);

static size_t FZ_F(_fz_hash)(FZ_T *x)
{
    unsigned v = (unsigned)FZ_VAL(x);
    return FZ_F(_fz_weak) ? v % 8 : (size_t)v * 0x9E3779B97F4A7C15ULL;
}
static int FZ_F(_fz_equal)(FZ_T *a, FZ_T *b)
{
    return FZ_VAL(a) == FZ_VAL(b);
}
#ifdef FZ_INDEXED
static int FZ_F(_fz_less)(FZ_T *a, FZ_T *b)
{
    return FZ_VAL(a) < FZ_VAL(b);
}
#endif

/* a new set; with an indexed security policy mostly with a compare, else
   without one, falling back to the (no-op) action */
static FZ_A FZ_F(_fz_init)(fuzz_in *in)
{
    FZ_A s = FZ_F(init)(FZ_F(_fz_hash), FZ_F(_fz_equal));
#ifdef FZ_INDEXED
    s.compare = fuzz_u8(in) % 8 ? FZ_F(_fz_less) : NULL;
#else
    (void)in;
#endif
    return s;
}
static int FZ_F(_fz_pred_v)(int v)
{
    return ((v % FZ_F(_fz_mod)) + FZ_F(_fz_mod)) % FZ_F(_fz_mod) == 0;
}
static int FZ_F(_fz_pred)(FZ_T *x)
{
    return FZ_F(_fz_pred_v)(FZ_VAL(x));
}
static int FZ_F(_fz_gen_v)(void)
{
    return (FZ_F(_fz_gen)++ * 7) % 41 - 20;
}
static FZ_T FZ_F(_fz_genf)(void)
{
    return FZ_MK(FZ_F(_fz_gen_v)());
}
static int FZ_F(_fz_unop_v)(int v)
{
    return (v * 3) % 29;
}
static FZ_T FZ_F(_fz_unop)(FZ_T *x)
{
    return FZ_MK(FZ_F(_fz_unop_v)(FZ_VAL(x)));
}

/* elements in iteration order */
static std::vector<int> FZ_F(_fz_order)(FZ_A *s)
{
    std::vector<int> v;
    foreach (FZ_A, s, it)
        v.push_back(FZ_VAL(it.ref));
    return v;
}

static void FZ_F(_fz_check)(FZ_A *s, const std::unordered_set<int> &m)
{
    FUZZ_ASSERT(FZ_F(size)(s) == m.size());
    FUZZ_ASSERT(!FZ_F(empty)(s) == !m.empty());
    std::unordered_set<int> seen;
    size_t n = 0;
    foreach (FZ_A, s, it)
    {
        int v = FZ_VAL(it.ref);
        FUZZ_ASSERT(it.ref == FZ_F(it_ref)(&it));
        FUZZ_ASSERT(m.count(v));
        FUZZ_ASSERT(seen.insert(v).second);
        /* the iterator's bucket is the element's bucket */
        FUZZ_ASSERT((size_t)(it.buckets - s->buckets) == FZ_F(bucket)(s, *it.ref));
        n++;
    }
    FUZZ_ASSERT(n == m.size());
#ifdef FZ_INDEXED
    /* the index holds exactly the nodes, and only exists with a compare */
    FUZZ_ASSERT(!s->idx || s->idx->index.size == m.size());
    FUZZ_ASSERT(s->compare || !s->idx);
#if CTL_USET_SECURITY_COLLCOUNTING == 1
    FUZZ_ASSERT(!s->compare || m.empty() || s->idx);
#endif
#endif
    size_t bc = FZ_F(bucket_count)(s);
    if (bc)
    {
        size_t sum = 0;
        for (size_t i = 0; i < bc; i++)
            sum += FZ_F(bucket_size)(s, i);
        FUZZ_ASSERT(sum == m.size());
        FUZZ_ASSERT(FZ_F(load_factor)(s) == (float)m.size() / (float)bc);
    }
    else
        FUZZ_ASSERT(m.empty());
}

static void FZ_F(_fz_check_new)(FZ_A *s, const std::unordered_set<int> &m)
{
    FZ_F(_fz_check)(s, m);
    FZ_F(free)(s);
}

static void FZ_RUN(fuzz_in *in)
{
    FZ_F(_fz_weak) = fuzz_u8(in) & 1;
    FZ_F(_fz_gen) = 0;
    FZ_A s[2];
    std::unordered_set<int> m[2];
    for (int i = 0; i < 2; i++)
        s[i] = FZ_F(_fz_init)(in);
    const int R = 40;
    while (fuzz_more(in))
    {
        unsigned op = fuzz_op(in, 40);
        int t = fuzz_u8(in) & 1;
        FZ_A *a = &s[t], *b = &s[!t];
        std::unordered_set<int> &ma = m[t], &mb = m[!t];
#ifdef FZ_TRACE
        fprintf(stderr, "op %u on %d, sizes %zu %zu\n", op, t, ma.size(), mb.size());
#endif
        bool full = ma.size() >= FUZZ_MAX_SIZE;
        switch (op)
        {
        case 0: { // insert
            int k = fuzz_int(in, R);
            if (full) break;
            FZ_F(insert)(a, FZ_MK(k));
            ma.insert(k);
            break;
        }
        case 1: { // insert_found
            int k = fuzz_int(in, R);
            if (full) break;
            int found = -1;
            FZ_IT it = FZ_F(insert_found)(a, FZ_MK(k), &found);
            FUZZ_ASSERT(found == !ma.insert(k).second);
            FUZZ_ASSERT(!FZ_F(it_done)(&it) && FZ_VAL(FZ_F(it_ref)(&it)) == k);
            break;
        }
        case 2: { // emplace
            int k = fuzz_int(in, R);
            if (full) break;
            FZ_T v = FZ_MK(k);
            FZ_IT it = FZ_F(emplace)(a, &v);
            ma.insert(k);
            FUZZ_ASSERT(FZ_VAL(it.ref) == k);
            break;
        }
        case 3: { // emplace_found
            int k = fuzz_int(in, R);
            if (full) break;
            FZ_T v = FZ_MK(k);
            int found = -1;
            FZ_IT it = FZ_F(emplace_found)(a, &v, &found);
            FUZZ_ASSERT(found == !ma.insert(k).second);
            FUZZ_ASSERT(FZ_VAL(it.ref) == k);
            break;
        }
        case 4: { // emplace_hint at find(k2), begin or end
            int k = fuzz_int(in, R), k2 = fuzz_int(in, R);
            unsigned how = fuzz_u8(in) % 3;
            if (full) break;
            FZ_IT pos;
            if (how == 0)
            {
                FZ_T key = FZ_MK(k2);
                pos = FZ_F(find)(a, key);
                FZ_DEL(key);
            }
            else if (how == 1)
                pos = FZ_F(begin)(a);
            else
                pos = FZ_F(end)(a);
            FZ_T v = FZ_MK(k);
            FZ_IT it = FZ_F(emplace_hint)(&pos, &v);
            ma.insert(k);
            FUZZ_ASSERT(FZ_VAL(it.ref) == k);
            break;
        }
        case 5: { // erase
            int k = fuzz_int(in, R);
            FZ_T key = FZ_MK(k);
            FZ_F(erase)(a, key);
            FZ_DEL(key);
            ma.erase(k);
            break;
        }
        case 6: { // extract
            int k = fuzz_int(in, R);
            FZ_T key = FZ_MK(k);
            bool found = false;
            FZ_T v = FZ_F(extract)(a, key, &found);
            FZ_DEL(key);
            FUZZ_ASSERT(found == (ma.erase(k) == 1));
            if (found)
            {
                FUZZ_ASSERT(FZ_VAL(&v) == k);
                FZ_DEL(v);
            }
            break;
        }
        case 7: { // find
            int k = fuzz_int(in, R);
            FZ_T key = FZ_MK(k);
            FZ_IT it = FZ_F(find)(a, key);
            FZ_DEL(key);
            if (ma.count(k))
            {
                FUZZ_ASSERT(!FZ_F(it_done)(&it) && FZ_VAL(it.ref) == k);
                FUZZ_ASSERT((size_t)(it.buckets - a->buckets) == FZ_F(bucket)(a, *it.ref));
            }
            else
                FUZZ_ASSERT(FZ_F(it_done)(&it));
            break;
        }
        case 8: { // count, contains (both consume the key)
            int k = fuzz_int(in, R);
            FUZZ_ASSERT(FZ_F(count)(a, FZ_MK(k)) == ma.count(k));
            FUZZ_ASSERT(FZ_F(contains)(a, FZ_MK(k)) == (ma.count(k) == 1));
            break;
        }
        case 9: { // equal_range
            int k = fuzz_int(in, R);
            FZ_T key = FZ_MK(k);
            FZ_IT lo, hi;
            FZ_F(equal_range)(a, key, &lo, &hi);
            FZ_DEL(key);
            size_t n = 0;
            for (FZ_IT it = lo; !FZ_F(it_done)(&it) && it.node != hi.node; FZ_F(it_next)(&it))
            {
                FUZZ_ASSERT(FZ_VAL(it.ref) == k);
                n++;
            }
            FUZZ_ASSERT(n == ma.count(k));
            break;
        }
        case 10: // clear
            FZ_F(clear)(a);
            ma.clear();
            break;
        case 11: { // erase_if / remove_if
            FZ_F(_fz_mod) = 1 + fuzz_u8(in) % 5;
            bool rem = fuzz_u8(in) & 1;
            size_t n = rem ? FZ_F(remove_if)(a, FZ_F(_fz_pred)) : FZ_F(erase_if)(a, FZ_F(_fz_pred));
            size_t e = std::erase_if(ma, FZ_F(_fz_pred_v));
            FUZZ_ASSERT(n == e);
            break;
        }
        case 12: { // rehash
            size_t n = fuzz_u8(in) % 100;
            FZ_F(rehash)(a, n);
            FUZZ_ASSERT(FZ_F(bucket_count)(a) >= 1);
            break;
        }
        case 13: { // reserve
            size_t n = fuzz_u8(in) % 100;
            size_t before = FZ_F(bucket_count)(a);
            FZ_F(reserve)(a, n);
            FUZZ_ASSERT(FZ_F(bucket_count)(a) >= before);
            FUZZ_ASSERT(FZ_F(bucket_count)(a) >= n);
            break;
        }
        case 14: { // max_load_factor
            float f = 0.25f * (float)(1 + fuzz_u8(in) % 8);
            FZ_F(max_load_factor)(a, f);
            FUZZ_ASSERT(a->max_load_factor == f);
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
        case 18: // equal
            FUZZ_ASSERT(FZ_F(equal)(a, b) == (ma == mb));
            break;
        case 19: { // union, merge
            bool mg = fuzz_u8(in) & 1;
            FZ_A c = mg ? FZ_F(merge)(a, b) : FZ_F(union)(a, b);
            std::unordered_set<int> mc = ma;
            mc.insert(mb.begin(), mb.end());
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 20: { // intersection
            FZ_A c = FZ_F(intersection)(a, b);
            std::unordered_set<int> mc;
            for (int v : ma)
                if (mb.count(v))
                    mc.insert(v);
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 21: { // difference
            FZ_A c = FZ_F(difference)(a, b);
            std::unordered_set<int> mc;
            for (int v : ma)
                if (!mb.count(v))
                    mc.insert(v);
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 22: { // symmetric_difference
            FZ_A c = FZ_F(symmetric_difference)(a, b);
            std::unordered_set<int> mc;
            for (int v : ma)
                if (!mb.count(v))
                    mc.insert(v);
            for (int v : mb)
                if (!ma.count(v))
                    mc.insert(v);
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 23: { // union_range / merge_range / intersection_range with advanced iterators
            unsigned which = fuzz_u8(in) % 3;
            size_t j1 = fuzz_index(in, ma.size() + 1), j2 = fuzz_index(in, mb.size() + 1);
            std::vector<int> o1 = FZ_F(_fz_order)(a), o2 = FZ_F(_fz_order)(b);
            FZ_IT r1 = FZ_F(begin)(a), r2 = FZ_F(begin)(b);
            if (which == 0)
                FZ_F(it_advance)(&r1, (long)j1);
            else
                j1 = 0; // merge_range copies r1's whole container, intersection_range needs it
            FZ_F(it_advance)(&r2, (long)j2);
            std::unordered_set<int> mc;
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
                    if (ma.count(o2[i]))
                        mc.insert(o2[i]);
            }
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 24: { // insert_range / insert_generic from b, from an advanced position
            if (ma.size() + mb.size() > FUZZ_MAX_SIZE) break;
            bool gen = fuzz_u8(in) & 1;
            size_t j = fuzz_index(in, mb.size() + 1);
            std::vector<int> o = FZ_F(_fz_order)(b);
            FZ_IT r = FZ_F(begin)(b);
            FZ_F(it_advance)(&r, (long)j);
            if (gen)
                FZ_F(insert_generic)(a, &r);
            else
                FZ_F(insert_range)(a, &r);
            ma.insert(o.begin() + j, o.end());
            break;
        }
        case 25: { // erase_generic with b's elements from an advanced position
            size_t j = fuzz_index(in, mb.size() + 1);
            std::vector<int> o = FZ_F(_fz_order)(b);
            FZ_IT r = FZ_F(begin)(b);
            FZ_F(it_advance)(&r, (long)j);
            FZ_F(erase_generic)(a, &r);
            for (size_t i = j; i < o.size(); i++)
                ma.erase(o[i]);
            break;
        }
        case 26: { // insert_range from itself is a no-op
            FZ_IT r = FZ_F(begin)(a);
            FZ_F(insert_range)(a, &r);
            break;
        }
        case 27: { // iteration: begin/next/advance (also negative)/end/done
            std::vector<int> o = FZ_F(_fz_order)(a);
            FUZZ_ASSERT(o.size() == ma.size());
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
                FZ_F(it_advance)(&it, j - (long)o.size()); // restarts at begin
            }
            else
                FZ_F(it_advance)(&it, j);
            FUZZ_ASSERT(!FZ_F(it_done)(&it) && FZ_VAL(it.ref) == o[j]);
            FZ_IT e = FZ_F(end)(a);
            FUZZ_ASSERT(FZ_F(it_done)(&e));
            FZ_F(it_set_done)(&it);
            FUZZ_ASSERT(FZ_F(it_done)(&it));
            break;
        }
        case 28: { // find_if / find_if_not
            FZ_F(_fz_mod) = 1 + fuzz_u8(in) % 5;
            bool nt = fuzz_u8(in) & 1;
            FZ_IT it = nt ? FZ_F(find_if_not)(a, FZ_F(_fz_pred)) : FZ_F(find_if)(a, FZ_F(_fz_pred));
            bool any = false;
            for (int v : ma)
                any |= FZ_F(_fz_pred_v)(v) != nt;
            FUZZ_ASSERT(FZ_F(it_done)(&it) == !any);
            if (any)
                FUZZ_ASSERT(FZ_F(_fz_pred_v)(FZ_VAL(it.ref)) != nt);
            break;
        }
        case 29: { // all_of / any_of / none_of / count_if
            FZ_F(_fz_mod) = 1 + fuzz_u8(in) % 5;
            size_t n = 0;
            for (int v : ma)
                n += FZ_F(_fz_pred_v)(v);
            FUZZ_ASSERT(FZ_F(count_if)(a, FZ_F(_fz_pred)) == n);
            FUZZ_ASSERT(FZ_F(all_of)(a, FZ_F(_fz_pred)) == (n == ma.size()));
            FUZZ_ASSERT(FZ_F(any_of)(a, FZ_F(_fz_pred)) == (n > 0));
            FUZZ_ASSERT(FZ_F(none_of)(a, FZ_F(_fz_pred)) == (n == 0));
            break;
        }
        case 30: { // copy_if, then use the result
            FZ_F(_fz_mod) = 1 + fuzz_u8(in) % 5;
            int k = fuzz_int(in, R);
            FZ_A c = FZ_F(copy_if)(a, FZ_F(_fz_pred));
            std::unordered_set<int> mc;
            for (int v : ma)
                if (FZ_F(_fz_pred_v)(v))
                    mc.insert(v);
            FZ_F(_fz_check)(&c, mc);
            FZ_T key = FZ_MK(k);
            FZ_F(erase)(&c, key);
            FZ_DEL(key);
            mc.erase(k);
            FZ_F(insert)(&c, FZ_MK(k));
            mc.insert(k);
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 31: { // generate
            int g = FZ_F(_fz_gen);
            FZ_F(generate)(a, FZ_F(_fz_genf));
            FZ_F(_fz_gen) = g;
            size_t n = ma.size();
            ma.clear();
            for (size_t i = 0; i < n; i++)
                ma.insert(FZ_F(_fz_gen_v)());
            break;
        }
        case 32: { // generate_n
            size_t n = fuzz_u8(in) % (FUZZ_MAX_SIZE + 1);
            int g = FZ_F(_fz_gen);
            FZ_F(generate_n)(a, n, FZ_F(_fz_genf));
            FZ_F(_fz_gen) = g;
            ma.clear();
            for (size_t i = 0; i < n; i++)
                ma.insert(FZ_F(_fz_gen_v)());
            break;
        }
        case 33: { // transform, then use the result
            int k = fuzz_int(in, R);
            FZ_A c = FZ_F(transform)(a, FZ_F(_fz_unop));
            std::unordered_set<int> mc;
            for (int v : ma)
                mc.insert(FZ_F(_fz_unop_v)(v));
            FZ_F(_fz_check)(&c, mc);
            FZ_T key = FZ_MK(k);
            FZ_F(erase)(&c, key);
            FZ_DEL(key);
            mc.erase(k);
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 34: { // init_from: empty with the same hash/equal, then use it
            int k = fuzz_int(in, R);
            FZ_A c = FZ_F(init_from)(a);
            std::unordered_set<int> mc;
            FZ_F(_fz_check)(&c, mc);
            FZ_T key = FZ_MK(k);
            FZ_IT f = FZ_F(find)(&c, key);
            FUZZ_ASSERT(FZ_F(it_done)(&f));
            FZ_F(erase)(&c, key);
            FZ_DEL(key);
            FZ_F(insert)(&c, FZ_MK(k));
            mc.insert(k);
            FZ_F(_fz_check_new)(&c, mc);
            break;
        }
        case 35: { // bucket / bucket_size of a key
            int k = fuzz_int(in, R);
            FZ_T key = FZ_MK(k);
            size_t bi = FZ_F(bucket)(a, key);
            FUZZ_ASSERT(bi < FZ_F(bucket_count)(a));
            size_t n = 0;
            for (JOIN(FZ_A, node) *node = a->buckets[bi]; node; node = node->next)
                n += FZ_VAL(&node->value) == k;
            FUZZ_ASSERT(n == ma.count(k));
            FUZZ_ASSERT(FZ_F(bucket_size)(a, bi) >= n);
            FZ_DEL(key);
            break;
        }
        case 36: // max_size
            FUZZ_ASSERT(FZ_F(max_size)() > FUZZ_MAX_SIZE);
            break;
        case 37: { // free and re-init
            FZ_F(free)(a);
            ma.clear();
            FZ_F(_fz_check)(a, ma);
            *a = FZ_F(_fz_init)(in);
            break;
        }
        case 38: { // inserter
            int k = fuzz_int(in, R);
            if (full) break;
            FZ_F(inserter)(a, FZ_MK(k));
            ma.insert(k);
            break;
        }
        default: { // erase every element via iteration order
            std::vector<int> o = FZ_F(_fz_order)(a);
            for (int v : o)
            {
                FZ_T key = FZ_MK(v);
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

#undef FZ_IT
#undef FZ_F
#undef FZ_T
#undef FZ_A
#undef FZ_MK
#undef FZ_VAL
#undef FZ_DEL
#undef FZ_RUN
