/* libFuzzer harness: span_int (ctl/span.h) against std::span<int>, both over
   a std::vector<int> buffer (one buffer each, kept equal).
   A span does not own its values, so there is no owning element variant.
   SPDX-License-Identifier: MIT */
#include "fuzz.h"
#include <span>
#include <stdint.h>
#include <vector>

#define T int
#include <ctl/span.h>

static void check(span_int *s, std::span<int> m, const std::vector<int> &buf)
{
    FUZZ_ASSERT(span_int_size(s) == m.size());
    FUZZ_ASSERT(span_int_size_bytes(s) == m.size_bytes());
    FUZZ_ASSERT(span_int_empty(s) == m.empty());
    FUZZ_ASSERT((size_t)(span_int_end(s) - span_int_begin(s)) == m.size());
    FUZZ_ASSERT(span_int_data(s) == span_int_begin(s));
    for (size_t k = 0; k < m.size(); k++)
        FUZZ_ASSERT(*span_int_at(s, k) == m[k]);
    if (!m.empty())
    {
        FUZZ_ASSERT(*span_int_front(s) == m.front());
        FUZZ_ASSERT(*span_int_back(s) == m.back());
    }
    else
        FUZZ_ASSERT(span_int_back(s) == NULL);
    (void)buf;
}

extern "C" int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size)
{
    fuzz_in in = {data, size};
    size_t len = fuzz_index(&in, FUZZ_MAX_SIZE + 1);
    std::vector<int> b1(len), b2(len);
    for (size_t k = 0; k < len; k++)
        b1[k] = b2[k] = fuzz_int(&in, 8);
    span_int s = span_int_init(b1.data(), len);
    std::span<int> m(b2.data(), len);
    while (fuzz_more(&in))
    {
        const size_t n = m.size();
        size_t off = fuzz_index(&in, n + 1);
        size_t cnt = fuzz_index(&in, n + 2);
        int v = fuzz_int(&in, 8);
        unsigned op = fuzz_op(&in, 8);
        switch (op)
        {
        case 0: // subspan, count past the end clamps
            s = span_int_subspan(&s, off, cnt);
            m = m.subspan(off, std::min(cnt, n - off));
            break;
        case 1: // subspan to the end
            s = span_int_subspan(&s, off, SIZE_MAX);
            m = m.subspan(off);
            break;
        case 2:
            if (cnt > n)
                break;
            s = span_int_first(&s, cnt);
            m = m.first(cnt);
            break;
        case 3:
            if (cnt > n)
                break;
            s = span_int_last(&s, cnt);
            m = m.last(cnt);
            break;
        case 4: // writes go to the viewed buffer
            if (off >= n)
                break;
            *span_int_at(&s, off) = v;
            m[off] = v;
            break;
        case 5: // a new view over the whole buffer
            s = span_int_init(b1.data(), len);
            m = std::span<int>(b2.data(), len);
            break;
        case 6: // a view over a part of the buffer
        {
            size_t o = fuzz_index(&in, len + 1);
            size_t c = fuzz_index(&in, len - o + 1);
            s = span_int_init(b1.data() + o, c);
            m = std::span<int>(b2.data() + o, c);
            break;
        }
        default:
            if (!n)
                break;
            *span_int_front(&s) = v;
            *span_int_back(&s) += 1;
            m.front() = v;
            m.back() += 1;
            break;
        }
        // both views start at the same offset in their buffers
        FUZZ_ASSERT(span_int_data(&s) - b1.data() == m.data() - b2.data());
        check(&s, m, b1);
        FUZZ_ASSERT(b1 == b2);
    }
    return 0;
}
