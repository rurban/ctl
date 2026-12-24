/* libFuzzer harness: ctl/bvector.h vs std::vector<bool>.
   SPDX-License-Identifier: MIT */
#include <assert.h>
#include <utility>
#include <vector>
/* bits: let sizes cross several 64-bit word boundaries */
#define FUZZ_MAX_SIZE 300
#include "fuzz.h"
#include <ctl/bvector.h>

typedef std::vector<bool> M;

static int is_set(bool b)
{
    return b;
}
static int is_clear(bool b)
{
    return !b;
}

static void check(bvec *c, const M &m)
{
    FUZZ_ASSERT(bvec_size(c) == m.size());
    FUZZ_ASSERT(bvec_empty(c) == m.empty());
    FUZZ_ASSERT(bvec_capacity(c) >= bvec_size(c));
    for (size_t i = 0; i < m.size(); i++)
        FUZZ_ASSERT(bvec_at(c, i) == m[i]);
}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    bvec a = bvec_init(), b = bvec_init();
    M ma, mb;
    while (fuzz_more(&in))
    {
        unsigned op = fuzz_op(&in, 21);
        uint8_t f = fuzz_u8(&in);
        bool sw = f & 1, v = f & 2, alt = f & 4;
        bvec *c = sw ? &b : &a;
        bvec *o = sw ? &a : &b;
        M &m = sw ? mb : ma;
        M &mo = sw ? ma : mb;
        switch (op)
        {
        case 0: /* push_back / emplace_back */
            if (m.size() >= FUZZ_MAX_SIZE)
                break;
            if (alt)
                bvec_emplace_back(c, v);
            else
                bvec_push_back(c, v);
            m.push_back(v);
            break;
        case 1: /* pop_back */
            if (m.empty())
                break;
            bvec_pop_back(c);
            m.pop_back();
            break;
        case 2: /* set / it_set */
        {
            if (m.empty())
                break;
            size_t i = fuzz_index(&in, m.size());
            if (alt)
            {
                bvec_it it = bvec_it_iter(c, i);
                bvec_it_set(&it, v);
            }
            else
                bvec_set(c, i, v);
            m[i] = v;
            break;
        }
        case 3: /* flip_at / it_flip */
        {
            if (m.empty())
                break;
            size_t i = fuzz_index(&in, m.size());
            if (alt)
            {
                bvec_it it = bvec_it_iter(c, i);
                bvec_it_flip(&it);
            }
            else
                bvec_flip_at(c, i);
            m[i] = !m[i];
            break;
        }
        case 4: /* flip all */
            bvec_flip(c);
            m.flip();
            break;
        case 5: /* assign */
        {
            size_t n = fuzz_index(&in, FUZZ_MAX_SIZE);
            bvec_assign(c, n, v);
            m.assign(n, v);
            break;
        }
        case 6: /* resize */
        {
            size_t n = fuzz_index(&in, FUZZ_MAX_SIZE);
            bvec_resize(c, n, v);
            m.resize(n, v);
            break;
        }
        case 7: /* insert / emplace */
        {
            if (m.size() >= FUZZ_MAX_SIZE)
                break;
            size_t i = fuzz_index(&in, m.size() + 1);
            if (alt)
                bvec_emplace(c, i, v);
            else
                bvec_insert(c, i, v);
            m.insert(m.begin() + (long)i, v);
            break;
        }
        case 8: /* erase */
        {
            if (m.empty())
                break;
            size_t i = fuzz_index(&in, m.size());
            bvec_erase(c, i);
            m.erase(m.begin() + (long)i);
            break;
        }
        case 9: /* assign_range */
        case 10: /* insert_range */
        {
            bool arr[130];
            size_t n = fuzz_index(&in, 130);
            for (size_t j = 0; j < n; j++)
                arr[j] = (fuzz_u8(&in) ^ f) & 1;
            if (op == 9)
            {
                bvec_assign_range(c, arr, arr + n);
                m.assign(arr, arr + n);
            }
            else
            {
                if (m.size() >= FUZZ_MAX_SIZE)
                    break;
                size_t i = fuzz_index(&in, m.size() + 1);
                bvec_insert_range(c, i, arr, arr + n);
                m.insert(m.begin() + (long)i, arr, arr + n);
            }
            break;
        }
        case 11: /* erase_if */
        {
            size_t n = bvec_erase_if(c, v ? is_set : is_clear);
            size_t before = m.size();
            std::erase(m, v);
            FUZZ_ASSERT(n == before - m.size());
            break;
        }
        case 12: /* clear */
            bvec_clear(c);
            m.clear();
            break;
        case 13: /* free and reuse */
            bvec_free(c);
            m.clear();
            FUZZ_ASSERT(bvec_capacity(c) == 0);
            break;
        case 14: /* swap */
            bvec_swap(c, o);
            std::swap(m, mo);
            break;
        case 15: /* copy, equal */
        {
            bvec cp = bvec_copy(c);
            FUZZ_ASSERT(bvec_equal(&cp, c));
            check(&cp, m);
            FUZZ_ASSERT(bvec_equal(c, o) == (m == mo));
            if (alt)
            {
                /* assign a copy to the other */
                bvec_free(o);
                *o = cp;
                mo = m;
            }
            else
                bvec_free(&cp);
            break;
        }
        case 16: /* reserve, shrink_to_fit */
        {
            size_t cap = bvec_capacity(c);
            size_t n = fuzz_index(&in, 2 * FUZZ_MAX_SIZE);
            bvec_reserve(c, n);
            FUZZ_ASSERT(bvec_capacity(c) >= n && bvec_capacity(c) >= cap);
            if (alt)
            {
                bvec_shrink_to_fit(c);
                FUZZ_ASSERT(bvec_capacity(c) == ((m.size() + 63) & ~(size_t)63));
            }
            FUZZ_ASSERT(bvec_max_size(c) >= FUZZ_MAX_SIZE);
            break;
        }
        case 17: /* element access */
        {
            if (m.empty())
                break;
            size_t i = fuzz_index(&in, m.size());
            FUZZ_ASSERT(bvec_at(c, i) == m[i]);
            FUZZ_ASSERT(bvec_front(c) == m.front());
            FUZZ_ASSERT(bvec_back(c) == m.back());
            break;
        }
        case 18: /* iterate a [first, last) range */
        {
            size_t i = fuzz_index(&in, m.size() + 1);
            size_t l = i + fuzz_index(&in, m.size() - i + 1);
            bvec_it first = bvec_it_iter(c, i), last = bvec_it_iter(c, l);
            FUZZ_ASSERT(bvec_it_distance(&first, &last) == (long)(l - i));
            bvec_it_range(&first, &last);
            size_t j = i;
            for (; !bvec_it_done(&first); bvec_it_next(&first), j++)
            {
                FUZZ_ASSERT(bvec_it_index(&first) == j);
                FUZZ_ASSERT(bvec_it_ref(&first) == m[j]);
            }
            FUZZ_ASSERT(j == l);
            bvec_it e = bvec_end(c), bg = bvec_begin(c);
            FUZZ_ASSERT(bvec_it_done(&e) && bvec_it_index(&e) == m.size());
            FUZZ_ASSERT(bvec_it_done(&bg) == m.empty());
            break;
        }
        case 19: /* advance */
        {
            size_t i = fuzz_index(&in, m.size() + 1);
            long d = fuzz_int(&in, (int)FUZZ_MAX_SIZE);
            bvec_it it = bvec_it_iter(c, i);
            bvec_it_advance(&it, d);
            /* out of [0, size] clamps to end */
            long t = (long)i + d;
            size_t want = (t < 0 || t > (long)m.size()) ? m.size() : (size_t)t;
            FUZZ_ASSERT(bvec_it_index(&it) == want);
            if (want < m.size())
                FUZZ_ASSERT(bvec_it_ref(&it) == m[want]);
            break;
        }
        default: /* init_from */
        {
            bvec e = bvec_init_from(c);
            FUZZ_ASSERT(bvec_empty(&e) && bvec_capacity(&e) == 0);
            bvec_free(&e);
            break;
        }
        }
        check(&a, ma);
        check(&b, mb);
    }
    bvec_free(&a);
    bvec_free(&b);
    return 0;
}
