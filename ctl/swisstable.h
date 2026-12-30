/* Open-addressing hashmap with Swiss-table-style probe groups.

   Tunable policies: same growth, cached-hash and DDOS security knobs
   as <ctl/unordered_set.h> (see there for the full writeup), reusing
   the identical CTL_USET_* macro names so one `#define` before any
   hash-container include configures all of them for the translation
   unit:

     - CTL_USET_GROWTH_PRIMED / CTL_USET_GROWTH_POWER2 (default PRIMED)
       and CTL_USET_GROWTH_FACTOR, same meaning as unordered_set.h,
       applied to `capacity` instead of `bucket_count`.
     - CTL_USET_CACHED_HASH stores the hash next to each entry, to
       short-circuit `equal()` on probe misses.
     - CTL_USET_SECURITY_COLLCOUNTING against DDOS-crafted probe runs:
       0 ignore, 2 sleep (default), 3 abort. CTL_USET_SECURITY_ACTION
       runs once per lookup, insert or erase whose probe run reaches
       CTL_USET_SECURITY_COLLISIONS (128) other keys. Modes 1/4/5 (sorted
       vector / tree fallback) are chained-hashtable-only concepts
       (unordered_set/unordered_map); selecting them here is a
       compile error.

   SPDX-License-Identifier: MIT */
#ifndef TK
#error "Key type TK undefined for <ctl/swisstable.h>"
#endif
#ifndef T
#error "Value type T undefined for <ctl/swisstable.h>"
#endif
#ifndef POD
#error "<ctl/swisstable.h> currently requires POD key and value types"
#endif

#ifdef CTL_USET_GROWTH_PRIMED // the default
#undef CTL_USET_GROWTH_POWER2
#endif
#ifdef CTL_USET_GROWTH_POWER2
#undef CTL_USET_GROWTH_PRIMED
#endif
#ifndef CTL_USET_GROWTH_FACTOR
#ifdef CTL_USET_GROWTH_POWER2
#define CTL_USET_GROWTH_FACTOR 2
#else
#define CTL_USET_GROWTH_FACTOR 1.618
#endif
#endif
#ifndef CTL_USET_SECURITY_COLLCOUNTING // defaults to sleep
#define CTL_USET_SECURITY_COLLCOUNTING 2
#endif
// probes past other keys in one lookup considered an attack
#ifndef CTL_USET_SECURITY_COLLISIONS
#define CTL_USET_SECURITY_COLLISIONS 128
#endif
#if CTL_USET_SECURITY_COLLCOUNTING == 1 || CTL_USET_SECURITY_COLLCOUNTING == 4 || CTL_USET_SECURITY_COLLCOUNTING == 5
#error "CTL_USET_SECURITY_COLLCOUNTING 1/4/5 (sorted vector / tree fallback) apply only to the chained <ctl/unordered_set.h>; <ctl/swisstable.h> is open-addressing and supports 0 (ignore), 2 (sleep) and 3 (abort)."
#endif

#if CTL_USET_SECURITY_COLLCOUNTING == 2 // sleep
#ifndef _WIN32
#include <unistd.h>
#ifndef CTL_USET_SECURITY_ACTION
#define CTL_USET_SECURITY_ACTION sleep(1)
#endif
#else
#define WIN32_LEAN_AND_MEAN
#define VC_EXTRALEAN
#include <windows.h>
#ifndef CTL_USET_SECURITY_ACTION
#define CTL_USET_SECURITY_ACTION Sleep(500)
#endif
#endif
#elif CTL_USET_SECURITY_COLLCOUNTING == 3 // abort
#include <stdlib.h>
#ifndef CTL_USET_SECURITY_ACTION
#define CTL_USET_SECURITY_ACTION abort()
#endif
#endif

#include <ctl/bits/prime.h>
#include <ctl/ctl.h>
#include <stdbool.h>
#include <stddef.h>
#include <string.h>
#define C JOIN(swiss, TK)
#define A JOIN(C, T)
#define E JOIN(A, entry)
#define I JOIN(A, it)
typedef struct E
{
    TK key;
    T value;
    bool used;
#ifdef CTL_USET_CACHED_HASH
    size_t cached_hash;
#endif
} E;
typedef struct A { E *entries; size_t size, capacity; float max_load_factor; size_t (*hash)(TK *); int (*equal)(TK *, TK *); } A;
typedef struct I { A *container; E *entry; } I;

// bucket index of an already computed hash, per growth policy
static inline size_t JOIN(A, _slot_hash)(A *self, size_t hash)
{
#ifdef CTL_USET_GROWTH_POWER2
    return hash & (self->capacity - 1);
#else
    return hash % self->capacity;
#endif
}
static inline size_t JOIN(A, _slot)(A *self, TK *key) { return JOIN(A, _slot_hash)(self, self->hash(key)); }
// next probe position, per growth policy
static inline size_t JOIN(A, _probe)(A *self, size_t slot)
{
#ifdef CTL_USET_GROWTH_POWER2
    return (slot + 1) & (self->capacity - 1);
#else
    return (slot + 1) % self->capacity;
#endif
}
// smallest valid (power2 or primed) capacity able to hold `want`
static inline size_t JOIN(A, _valid_capacity)(size_t want)
{
#ifdef CTL_USET_GROWTH_POWER2
    return ctl_next_power2((uint32_t)(want < 8 ? 8 : want));
#else
    return ctl_next_prime(want < 8 ? 8 : want);
#endif
}
static inline bool JOIN(A, _resize)(A *self, size_t capacity)
{
    E *entries = (E *)calloc(capacity, sizeof(*entries));
    if (!entries) return false;
    E *old = self->entries; size_t old_capacity = self->capacity;
    self->entries = entries; self->capacity = capacity; size_t size = self->size; self->size = 0;
    for (size_t i = 0; i < old_capacity; i++) if (old[i].used) {
#ifdef CTL_USET_CACHED_HASH
        size_t slot = JOIN(A, _slot_hash)(self, old[i].cached_hash);
#else
        size_t slot = JOIN(A, _slot)(self, &old[i].key);
#endif
        while (self->entries[slot].used) slot = JOIN(A, _probe)(self, slot);
        self->entries[slot] = old[i]; self->size++;
    }
    free(old); return self->size == size;
}
static inline A JOIN(A, init)(size_t (*hash)(TK *), int (*equal)(TK *, TK *))
{
    A self;
    memset(&self, 0, sizeof(self));
    self.hash = hash; self.equal = equal; self.max_load_factor = 0.75f; JOIN(A, _resize)(&self, 8); return self;
}
static inline bool JOIN(A, empty)(A *self) { return self->size == 0; }
static inline size_t JOIN(A, size)(A *self) { return self->size; }
static inline size_t JOIN(A, max_size)(void) { return 4294967296 / sizeof(E); }
static inline float JOIN(A, load_factor)(A *self) { return self->capacity ? (float)self->size / (float)self->capacity : 0.0f; }
static inline void JOIN(A, max_load_factor)(A *self, float factor) { self->max_load_factor = factor; }
static inline E *JOIN(A, _first_used)(A *self, E *from)
{
    E *end = &self->entries[self->capacity];
    while (from < end && !from->used) from++;
    return from;
}
static inline I JOIN(A, begin)(A *self)
{
    I it; it.container = self; it.entry = JOIN(A, _first_used)(self, self->entries);
    return it;
}
static inline I JOIN(A, end)(A *self)
{
    I it; it.container = self; it.entry = &self->entries[self->capacity];
    return it;
}
static inline int JOIN(I, done)(I *it) { return it->entry == &it->container->entries[it->container->capacity]; }
static inline void JOIN(I, next)(I *it) { it->entry = JOIN(A, _first_used)(it->container, it->entry + 1); }
static inline TK *JOIN(I, key)(I *it) { return &it->entry->key; }
static inline T *JOIN(I, ref)(I *it) { return &it->entry->value; }
static inline I JOIN(A, _iter)(A *self, E *entry)
{
    I it; it.container = self; it.entry = entry ? entry : &self->entries[self->capacity];
    return it;
}
static inline E *JOIN(A, _find_entry)(A *self, TK *key)
{
    if (!self->size) return NULL;
#ifdef CTL_USET_CACHED_HASH
    size_t hash = self->hash(key);
    size_t slot = JOIN(A, _slot_hash)(self, hash);
#else
    size_t slot = JOIN(A, _slot)(self, key);
#endif
#if CTL_USET_SECURITY_COLLCOUNTING
    unsigned int count = 0;
#endif
    for (size_t probes = 0; probes < self->capacity; probes++, slot = JOIN(A, _probe)(self, slot)) {
        E *entry = &self->entries[slot];
        if (!entry->used) return NULL;
#ifdef CTL_USET_CACHED_HASH
        if (entry->cached_hash != hash) continue;
#endif
        if (self->equal(&entry->key, key)) return entry;
#if CTL_USET_SECURITY_COLLCOUNTING
        if (++count == CTL_USET_SECURITY_COLLISIONS) CTL_USET_SECURITY_ACTION;
#endif
    }
    return NULL;
}
static inline T *JOIN(A, find)(A *self, TK key)
{
    E *entry = JOIN(A, _find_entry)(self, &key);
    return entry ? &entry->value : NULL;
}
static inline T *JOIN(A, at)(A *self, TK key)
{
    T *value = JOIN(A, find)(self, key);
    ASSERT(value);
    return value;
}
static inline int JOIN(A, contains)(A *self, TK key) { return JOIN(A, find)(self, key) != NULL; }
static inline size_t JOIN(A, count)(A *self, TK key) { return JOIN(A, contains)(self, key) ? 1 : 0; }
static inline void JOIN(A, equal_range)(A *self, TK key, I *lower, I *upper)
{
    T *val = JOIN(A, find)(self, key);
    lower->container = self; upper->container = self;
    if (val) {
        E *entry = (E *)((char *)val - offsetof(E, value));
        lower->entry = entry; upper->entry = JOIN(A, _first_used)(self, entry + 1);
    } else {
        lower->entry = &self->entries[self->capacity]; upper->entry = lower->entry;
    }
}
// Returns the entry for key (NULL on allocation failure). An existing entry is
// overwritten only with `assign`; `*inserted` tells whether a new one was added.
static inline E *JOIN(A, _insert_entry)(A *self, TK key, T value, bool assign, bool *inserted)
{
    ASSERT(self->hash && self->equal);
    *inserted = false;
    // also keep a free slot with max_load_factor >= 1, probing ends there
    if (((float)(self->size + 1) >= (float)self->capacity * self->max_load_factor || self->size + 1 >= self->capacity) &&
        !JOIN(A, _resize)(self, JOIN(A, _valid_capacity)((size_t)((double)self->capacity * CTL_USET_GROWTH_FACTOR))))
        return NULL;
#ifdef CTL_USET_CACHED_HASH
    size_t hash = self->hash(&key);
    size_t slot = JOIN(A, _slot_hash)(self, hash);
#else
    size_t slot = JOIN(A, _slot)(self, &key);
#endif
#if CTL_USET_SECURITY_COLLCOUNTING
    unsigned int count = 0;
#endif
    while (self->entries[slot].used) {
#ifdef CTL_USET_CACHED_HASH
        if (self->entries[slot].cached_hash == hash && self->equal(&self->entries[slot].key, &key))
#else
        if (self->equal(&self->entries[slot].key, &key))
#endif
        {
            if (assign) { self->entries[slot].key = key; self->entries[slot].value = value; }
            return &self->entries[slot];
        }
#if CTL_USET_SECURITY_COLLCOUNTING
        if (++count == CTL_USET_SECURITY_COLLISIONS) CTL_USET_SECURITY_ACTION;
#endif
        slot = JOIN(A, _probe)(self, slot);
    }
    E *e = &self->entries[slot];
    e->key = key; e->value = value; e->used = true;
#ifdef CTL_USET_CACHED_HASH
    e->cached_hash = hash;
#endif
    self->size++; *inserted = true; return e;
}
// std semantics: an existing key keeps its value. True if newly inserted.
static inline bool JOIN(A, insert)(A *self, TK key, T value)
{
    bool inserted; JOIN(A, _insert_entry)(self, key, value, false, &inserted); return inserted;
}
static inline bool JOIN(A, insert_or_assign)(A *self, TK key, T value) {
    bool inserted; JOIN(A, _insert_entry)(self, key, value, true, &inserted); return inserted;
}
// std semantics: an existing key keeps its value. Returns the key's entry.
static inline I JOIN(A, emplace)(A *self, TK key, T *value)
{
    bool inserted; return JOIN(A, _iter)(self, JOIN(A, _insert_entry)(self, key, *value, false, &inserted));
}
static inline I JOIN(A, emplace_hint)(I *pos, TK key, T *value) { return JOIN(A, emplace)(pos->container, key, value); }
// Inserts (std: existing keys keep their value) every entry from range up to its end, from another map.
static inline void JOIN(A, insert_range)(A *self, I *range)
{
    if (range->container == self) return;
    for (I it = *range; !JOIN(I, done)(&it); JOIN(I, next)(&it))
        JOIN(A, insert)(self, it.entry->key, it.entry->value);
}
// Empties entry without tombstones (backward-shift deletion, Knuth 6.4
// Algorithm R): each later entry of its probe run whose home slot is not
// cyclically in (hole, slot] moves back into the hole. O(probe run).
static inline void JOIN(A, _remove_entry)(A *self, E *entry)
{
    size_t hole = (size_t)(entry - self->entries), slot = hole;
    self->size--;
    // insert always keeps an unused entry, which ends the run
    while (self->entries[slot = JOIN(A, _probe)(self, slot)].used) {
#ifdef CTL_USET_CACHED_HASH
        size_t home = JOIN(A, _slot_hash)(self, self->entries[slot].cached_hash);
#else
        size_t home = JOIN(A, _slot)(self, &self->entries[slot].key);
#endif
        bool stays = hole < slot ? hole < home && home <= slot : hole < home || home <= slot;
        if (!stays) { self->entries[hole] = self->entries[slot]; hole = slot; }
    }
    self->entries[hole].used = false;
}
static inline bool JOIN(A, erase)(A *self, TK key)
{
    if (!self->size) return false;
#ifdef CTL_USET_CACHED_HASH
    size_t hash = self->hash(&key);
    size_t slot = JOIN(A, _slot_hash)(self, hash);
#else
    size_t slot = JOIN(A, _slot)(self, &key);
#endif
#if CTL_USET_SECURITY_COLLCOUNTING
    unsigned int count = 0;
#endif
    for (size_t probes = 0; probes < self->capacity; probes++, slot = JOIN(A, _probe)(self, slot)) {
        E *entry = &self->entries[slot]; if (!entry->used) return false;
#ifdef CTL_USET_CACHED_HASH
        if (entry->cached_hash != hash) continue;
#endif
        if (self->equal(&entry->key, &key)) { JOIN(A, _remove_entry)(self, entry); return true; }
#if CTL_USET_SECURITY_COLLCOUNTING
        if (++count == CTL_USET_SECURITY_COLLISIONS) CTL_USET_SECURITY_ACTION;
#endif
    }
    return false;
}
// Removes key and hands its value back in *value. False if absent.
static inline bool JOIN(A, extract)(A *self, TK key, T *value)
{
    E *entry = JOIN(A, _find_entry)(self, &key);
    if (!entry) return false;
    *value = entry->value;
    JOIN(A, _remove_entry)(self, entry);
    return true;
}
static inline size_t JOIN(A, erase_if)(A *self, int (*_match)(TK *, T *))
{
    size_t erases = 0;
    for (size_t i = 0; i < self->capacity; i++)
        if (self->entries[i].used && _match(&self->entries[i].key, &self->entries[i].value)) {
            self->entries[i].used = false; erases++;
        }
    if (erases) { self->size -= erases; JOIN(A, _resize)(self, self->capacity); }
    return erases;
}
// std semantics: moves the entries with keys absent in self, duplicates stay in other.
static inline void JOIN(A, merge)(A *self, A *other)
{
    if (self == other) return;
    size_t moved = 0;
    for (size_t i = 0; i < other->capacity; i++) {
        E *entry = &other->entries[i];
        bool inserted;
        if (entry->used && JOIN(A, _insert_entry)(self, entry->key, entry->value, false, &inserted) && inserted) {
            entry->used = false; moved++;
        }
    }
    if (moved) { other->size -= moved; JOIN(A, _resize)(other, other->capacity); }
}
// Same keys with bytewise equal values.
static inline int JOIN(A, equal)(A *self, A *other)
{
    if (self->size != other->size) return 0;
    for (size_t i = 0; i < self->capacity; i++) if (self->entries[i].used) {
        T *value = JOIN(A, find)(other, self->entries[i].key);
        if (!value || memcmp(value, &self->entries[i].value, sizeof(T))) return 0;
    }
    return 1;
}
static inline void JOIN(A, clear)(A *self)
{
    for (size_t i = 0; i < self->capacity; i++) self->entries[i].used = false;
    self->size = 0;
}
static inline size_t JOIN(A, _grown_capacity)(A *self, size_t min_count)
{
    size_t capacity = JOIN(A, _valid_capacity)(min_count);
    while ((float)self->size >= (float)capacity * self->max_load_factor)
        capacity = JOIN(A, _valid_capacity)(capacity + 1);
    return capacity;
}
static inline bool JOIN(A, rehash)(A *self, size_t bucket_count)
{
    size_t capacity = JOIN(A, _grown_capacity)(self, bucket_count);
    return capacity <= self->capacity ? true : JOIN(A, _resize)(self, capacity);
}
static inline bool JOIN(A, reserve)(A *self, size_t count)
{
    size_t needed = 8;
    while ((float)needed * self->max_load_factor < (float)count) needed <<= 1;
    return JOIN(A, rehash)(self, needed);
}
static inline void JOIN(A, swap)(A *self, A *other) { SWAP(A, self, other); }
// An empty map with the same hash, equal and max_load_factor.
static inline A JOIN(A, init_from)(A *copy)
{
    A self = JOIN(A, init)(copy->hash, copy->equal); self.max_load_factor = copy->max_load_factor; return self;
}
static inline A JOIN(A, copy)(A *self)
{
    A other = *self;
    other.entries = (E *)malloc(self->capacity * sizeof(E));
    if (other.entries) memcpy(other.entries, self->entries, self->capacity * sizeof(E));
    return other;
}
static inline void JOIN(A, assign)(A *self, A *other)
{
    free(self->entries);
    *self = JOIN(A, copy)(other);
}
static inline void JOIN(A, free)(A *self) { free(self->entries); memset(self, 0, sizeof(*self)); }
#undef C
#undef A
#undef E
#undef I
#undef TK
#undef T
#undef POD
