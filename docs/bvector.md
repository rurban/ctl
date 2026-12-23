# bvector

`<ctl/bvector.h>` provides `bvec`, a packed dynamic boolean vector. Values occupy one bit each; capacity is rounded to 64-bit words.

```c
bvec flags = bvec_init();
bvec_push_back(&flags, true);
bvec_set(&flags, 0, false);
for (bvec_it it = bvec_begin(&flags); !bvec_it_done(&it); bvec_it_next(&it))
    bvec_it_flip(&it);
bvec_free(&flags);
```

API: `init`, `init_from`, `size`, `max_size`, `capacity`, `empty`, `at`, `front`, `back`, `set`, `flip_at`, `flip`, `reserve`, `shrink_to_fit`, `assign(count, value)`, `assign_range(from, last)`, `resize(count, value)`, `push_back`, `emplace_back`, `pop_back`, `insert(index, value)`, `insert_range(index, from, last)`, `emplace(index, value)`, `erase(index)`, `erase_if(match)` (returns the erased count), `clear`, `swap`, `copy`, `equal`, and `free`. `at`, `set`, `flip_at`, `front`, `back`, `erase`, and `pop_back` require valid indices/non-empty storage.

Iterators: `bvec_begin`/`bvec_end` return a `bvec_it` (`container`, `index`, `end`) with `bvec_it_iter`, `done`, `next`, `ref` (the bit value), `set`, `flip`, `index`, `range`, `advance`, and `distance`.