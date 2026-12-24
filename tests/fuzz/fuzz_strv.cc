/* libFuzzer harness: strv (ctl/strv.h) against std::string_view, both
   viewing the same std::string buffers. Characters include NUL, which views
   made with strv_init_n keep.
   SPDX-License-Identifier: MIT */
#include "fuzz.h"
#include <string>
#include <string_view>

#include <ctl/strv.h>

static char ch(fuzz_in *in)
{
    static const char alpha[] = {'a', 'b', 'c', 'd', '\0'};
    return alpha[fuzz_index(in, sizeof alpha)];
}

static std::string text(fuzz_in *in, size_t max)
{
    size_t len = fuzz_index(in, max + 1);
    std::string s;
    for (size_t k = 0; k < len; k++)
        s.push_back(ch(in));
    return s;
}

static void check(strv *s, std::string_view m)
{
    FUZZ_ASSERT(strv_size(s) == m.size());
    FUZZ_ASSERT(strv_empty(s) == m.empty());
    FUZZ_ASSERT(strv_data(s) == m.data());
    FUZZ_ASSERT(strv_begin(s) == m.data() && strv_end(s) == m.data() + m.size());
    for (size_t k = 0; k < m.size(); k++)
        FUZZ_ASSERT(strv_at(s, k) == m[k]);
    if (!m.empty())
    {
        FUZZ_ASSERT(strv_front(s) == m.front());
        FUZZ_ASSERT(strv_back(s) == m.back());
    }
}

static int sign(int x)
{
    return (x > 0) - (x < 0);
}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    std::string buf = text(&in, FUZZ_MAX_SIZE), buf2 = text(&in, 8);
    strv a = strv_init_n(buf.data(), buf.size()), b = strv_init_n(buf2.data(), buf2.size());
    std::string_view ma(buf), mb(buf2);
    while (fuzz_more(&in))
    {
        const size_t n = ma.size();
        size_t pos = fuzz_index(&in, n + 1);
        size_t cnt = fuzz_index(&in, n + 2);
        unsigned op = fuzz_op(&in, 18);
        switch (op)
        {
        case 0:
            a = strv_substr(&a, pos, cnt);
            ma = ma.substr(pos, cnt);
            break;
        case 1:
            a = strv_substr(&a, pos, STRV_NPOS);
            ma = ma.substr(pos, std::string_view::npos);
            break;
        case 2: // the needle: a part of the other buffer
        {
            size_t o = fuzz_index(&in, buf2.size() + 1);
            size_t c = fuzz_index(&in, buf2.size() - o + 1);
            b = strv_init_n(buf2.data() + o, c);
            mb = std::string_view(buf2.data() + o, c);
            break;
        }
        case 3: // the needle: a part of the same buffer
        {
            size_t o = fuzz_index(&in, buf.size() + 1);
            size_t c = fuzz_index(&in, buf.size() - o + 1);
            b = strv_init_n(buf.data() + o, c);
            mb = std::string_view(buf.data() + o, c);
            break;
        }
        case 4: // NUL-terminated view: up to the first NUL
            a = strv_init(buf.c_str() + std::min(pos, buf.size()));
            ma = std::string_view(buf.c_str() + std::min(pos, buf.size()));
            break;
        case 5:
            FUZZ_ASSERT(sign(strv_compare(&a, &b)) == sign(ma.compare(mb)));
            FUZZ_ASSERT(strv_equal(&a, &b) == (ma == mb));
            break;
        case 6:
            FUZZ_ASSERT(strv_find(&a, &b) == ma.find(mb));
            break;
        case 7:
            FUZZ_ASSERT(strv_rfind(&a, &b) == ma.rfind(mb));
            break;
        case 8:
            FUZZ_ASSERT(strv_find_first_of(&a, &b) == ma.find_first_of(mb));
            break;
        case 9:
            FUZZ_ASSERT(strv_find_last_of(&a, &b) == ma.find_last_of(mb));
            break;
        case 10:
            FUZZ_ASSERT(strv_find_first_not_of(&a, &b) == ma.find_first_not_of(mb));
            break;
        case 11:
            FUZZ_ASSERT(strv_find_last_not_of(&a, &b) == ma.find_last_not_of(mb));
            break;
        case 12:
            FUZZ_ASSERT(strv_starts_with(&a, &b) == ma.starts_with(mb));
            FUZZ_ASSERT(strv_ends_with(&a, &b) == ma.ends_with(mb));
            break;
        case 13: {
            char d1[FUZZ_MAX_SIZE + 1], d2[FUZZ_MAX_SIZE + 1];
            size_t c = fuzz_index(&in, FUZZ_MAX_SIZE + 1);
            size_t r = strv_copy(&a, d1, c, pos);
            size_t e = ma.copy(d2, c, pos);
            FUZZ_ASSERT(r == e && std::string_view(d1, r) == std::string_view(d2, e));
            break;
        }
        case 14:
            strv_swap(&a, &b);
            std::swap(ma, mb);
            break;
        case 15: // shrink from the ends
            if (cnt > n)
                break;
            a = strv_substr(&a, 0, n - cnt);
            ma.remove_suffix(cnt);
            break;
        case 16:
            if (cnt > n)
                break;
            a = strv_substr(&a, cnt, STRV_NPOS);
            ma.remove_prefix(cnt);
            break;
        default: // back to the whole buffer
            a = strv_init_n(buf.data(), buf.size());
            ma = std::string_view(buf);
            break;
        }
        check(&a, ma);
        check(&b, mb);
    }
    return 0;
}
