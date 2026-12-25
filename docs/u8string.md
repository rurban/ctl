# u8string - CTL - C Container Template library

Defined in header **<ctl/u8string.h>**, CTL prefix **u8str**,
deriving from [vector](vector.md).

A Unicode string, stored as UTF-8. Unlike `std::u8string`, which is only a
container of `char8_t` code units, a `u8str` is always well-formed UTF-8,
cannot be cut inside a character, and compares by canonical equivalence.
Positions are byte offsets which must lie on a character boundary, as in
Rust's `String`: access stays 𝓞(1).

**Status: specification.** The implementation is being brought in line with
this document; `tests/func/test_u8string`, the `tests/verify/u8str-*` cases and
`tests/fuzz/fuzz_u8string` test against it.

# SYNOPSIS

    #include <ctl/u8string.h>

    u8str s = u8str_init (u8"Gru\u00df");   // "Gruß"
    u8str_push_back (&s, 0x1F600);           // one code point, 4 bytes
    assert (u8str_length (&s) == 5);         // code points
    assert (s.size == 9);                    // bytes
    assert (u8str_at (&s, 3) == 0xdf);       // the ß starts at byte 3
    assert (u8str_is_char_boundary (&s, 5)); // and ends before byte 5

    u8str a = u8str_init (u8"\u00c5");       // Å  LATIN CAPITAL A WITH RING
    u8str b = u8str_init (u8"A\u030a");      // A + COMBINING RING ABOVE
    assert (u8str_equal (&a, &b));           // canonically equivalent
    assert (!u8str_equal_bytes (&a, &b));    // but different bytes

    u8str_free (&s); u8str_free (&a); u8str_free (&b);

# DESCRIPTION

## Units

Three units are kept apart, and every method states which one it uses:

* **byte**, the UTF-8 code unit `char8_t`. The unit of `size`, `capacity`,
  and of every index, count and position, passed or returned.
* **code point**, a Unicode scalar value `char32_t`: U+0000..U+D7FF and
  U+E000..U+10FFFF. This is the *character* of this API: the unit of values
  (`at`, `push_back`, the iterator) and of `length`.
* **grapheme cluster**, the user-perceived character of UAX #29. Not
  supported, see [Not provided](#not-provided).

## Invariants

After every public method returns, a `u8str` holds:

1. **Well-formed UTF-8** in the sense of the Unicode Standard, Table 3-7: no
   overlong forms, no surrogates U+D800..U+DFFF, nothing above U+10FFFF, no
   truncated or stray continuation bytes.
2. A terminating NUL byte after `size` bytes, not counted in `size`.
3. No U+0000 inside the string. Input is taken as NUL-terminated C strings.
4. The stored bytes are exactly what the caller put in, apart from repair
   (below). Normalization never rewrites the stored bytes implicitly; only
   `normalize` does, explicitly.

## Positions

A position is a byte offset, 0 to `size`. It must be a **character
boundary**: 0, `size`, or the offset of the first byte of a code point.

Every method which takes a position asserts that it is a boundary and in
range. So no method can split a code point, and an offset computed wrongly is
caught at once, not turned into garbage. Without assertions (`NDEBUG`) a bad
position is undefined behaviour, as an out of range index is for `vector`.

Positions come from the searches, the iterator, `floor_char_boundary` and
`ceil_char_boundary`, or from adding the `size` of what was inserted.

## Invalid input

Every method which takes bytes (`init`, `append`, `insert_str`, `replace`,
`find` and the other searches) validates them.

Ill-formed input is **repaired**, not rejected: each maximal ill-formed
subsequence is replaced by one U+FFFD REPLACEMENT CHARACTER, as recommended by
the Unicode Standard (3.9, "U+FFFD Substitution of Maximal Subparts") and done
by the WHATWG decoder. So `u8str_init ("a\xff" "b")` holds `a`, U+FFFD, `b`.

Callers which must reject instead check first with `u8str_is_valid_utf8`.

Methods which take a code point (`push_back`, `insert`, `count`, `find_cp`)
use U+FFFD for a value which is not a scalar value (a surrogate, or above
U+10FFFF) and for U+0000.

## Normalization and comparison

Unicode has several byte sequences for the same text: `Å` is U+00C5, or
U+0041 U+030A, or U+212B. A proper string treats them as equal.

* `compare`, `equal`, `key_compare` and `hash` work on the **NFC** form of
  both operands, so they implement canonical equivalence. Canonically
  equivalent strings are equal and hash equal. Therefore `u8str` is usable
  as key of `set`, `map`, `unordered_set` and `unordered_map`.
* The order of `compare` is the code point order of the two NFC forms (which
  for UTF-8 is also their byte order). It is a stable, locale-independent
  total order. It is not a dictionary order, see [Not provided](#not-provided).
* The NFC form is computed on a temporary or cached copy. The stored bytes do
  not change.
* `compare_bytes` and `equal_bytes` compare the stored bytes: code point
  identity. Security-sensitive identifier comparison must use these, or
  [u8ident](u8ident.md).
* A string which is pure ASCII is in every normalization form; this case is
  detected and costs nothing.

Normalization forms:

    enum u8str_norm { NORM_NONE, NFD, NFC, NFKD, NFKC, FCD, FCC };

NFC is always available. The other forms need the libunistring backend, see
[Backends](#backends); without it requesting them fails with an assertion.

Compatibility forms (NFKC, NFKD) lose information (`ﬁ` becomes `fi`, `²`
becomes `2`) and are never applied implicitly.

## Search

Searches match **code point sequences exactly as stored**, without
normalization: `find (s, u8"A\u030a")` does not find U+00C5. Normalize both
sides first if equivalence is wanted. UTF-8 is self-synchronizing, so a match
always starts and ends at a code point boundary.

The `_of` searches take a set of *code points*, not a set of bytes.

All searches return a position, or `SIZE_MAX` if nothing is found.

## Complexity

With n bytes:

* `size`, `capacity`, `empty`, `c_str`, `data`, `at`, `front`, `back`,
  `is_char_boundary`, the iterator steps - constant 𝓞(1)
* `length` - 𝓞(n)
* `push_back`, `append`, `pop_back` - amortized constant in the bytes added
* `insert`, `erase`, `replace` - linear in the distance to the end 𝓞(n)
* `compare`, `equal`, `hash` - 𝓞(n); the NFC form is cached until the string
  is modified
* searches - 𝓞(n·m)

## Backends

Normalization needs Unicode data.

**Open, to be decided.** The shipped `ctl/u8ident-tr39.c` (libu8ident_c)
checks identifiers but contains no normalization code, so it cannot provide
NFC. Candidates:

* the normalization part of [libu8ident](https://github.com/rurban/libu8ident)
  (`u8idnorm.c` and its tables), shipped with the CTL: all forms, nothing to
  install.
* **libunistring**, with `-lunistring`: all forms, an external dependency.

`u8str_unicode_version ()` returns the major Unicode version of the backend.

# Member types

`T` being `char8_t`     the storage unit, a byte

`A` being `u8str`       container type

`I` being `u8str_it`    iterator type, iterates code points

`char32_t`              a code point

`enum u8str_norm`       normalization form

## Member functions

    u8str init (const char8_t* c_str)

constructs the string from a NUL-terminated UTF-8 string, repairing ill-formed
input. `u8str_init (u8"")` is the empty string.

    free (u8str* self)

destructs the string.

    u8str copy (u8str* self)

returns a copy with the same bytes.

    assign (u8str* self, const char8_t* c_str)

replaces the contents.

## Element access

    char32_t at (u8str* self, size_t pos)

returns the code point which starts at `pos`. Asserts `pos < size`.

    char32_t front (u8str* self)
    char32_t back (u8str* self)

the first and last code point. The string must not be empty.

    char8_t* data (u8str* self)
    char8_t* c_str (u8str* self)

the stored NUL-terminated UTF-8 bytes. Read-only: writing through the pointer
may break the invariants.

## Iterators

    u8str_it begin (u8str* self)
    u8str_it end (u8str* self)

iterate code points front to back. `foreach (u8str, &s, it)` visits each code
point once; `it.ref` points to its first byte.

    char32_t u8str_it_cp (u8str_it* it)

the code point at the iterator.

    u8str_it_next (u8str_it* it)
    u8str_it_prev (u8str_it* it)

step one code point forward or backward.

    size_t u8str_it_index (u8str_it* it)

the position of the iterator.

## Capacity

    int empty (u8str* self)

    size_t size (u8str* self)

the number of **bytes**, without the terminating NUL. The size needed to
store or transmit the string.

    size_t length (u8str* self)

the number of **code points**. 𝓞(n).

    size_t max_size ()
    size_t capacity (u8str* self)
    reserve (u8str* self, size_t capacity)
    shrink_to_fit (u8str* self)

in bytes, as for [string](string.md).

## Positions

    bool is_char_boundary (u8str* self, size_t pos)

true for 0, `size`, and the offset of the first byte of a code point. False
if `pos > size`.

    size_t floor_char_boundary (u8str* self, size_t pos)
    size_t ceil_char_boundary (u8str* self, size_t pos)

the nearest boundary at or before, resp. at or after `pos`. `pos` is clamped
to `size`. Use these to cut a string at a byte limit.

## Validation

    bool u8str_is_valid_utf8 (const char8_t* c_str)

true if the NUL-terminated bytes are well-formed UTF-8. Does not allocate.

    size_t u8str_utf8_length (const char8_t* c_str)

the number of code points the bytes would have after repair.

## Modifiers

    clear (u8str* self)

    push_back (u8str* self, char32_t cp)

appends one code point, 1 to 4 bytes.

    pop_back (u8str* self)

removes the last code point. The string must not be empty.

    append (u8str* self, const char8_t* c_str)

appends a UTF-8 string.

    str_push_back (u8str* self, u8str other)

appends another u8str and frees it.

    insert (u8str* self, size_t pos, char32_t cp)
    insert_str (u8str* self, size_t pos, const char8_t* c_str)

insert at `pos`. `pos == size` appends.

    erase (u8str* self, size_t pos)

removes the code point which starts at `pos`. Asserts `pos < size`.

    erase_n (u8str* self, size_t pos, size_t count)

removes `count` bytes starting at `pos`. `count` is clamped to the end; the
end `pos + count` must be a boundary.

    replace (u8str* self, size_t pos, size_t count, const char8_t* c_str)

replaces `count` bytes starting at `pos` by `c_str`, with `count` as for
`erase_n`.

    truncate (u8str* self, size_t size)

shortens to `size` bytes, which must be a boundary. Nothing if
`size >= self->size`.

    resize (u8str* self, size_t size, char32_t cp)

shortens as `truncate`, or grows by appending `cp`. When growing, the bytes
to add must be a multiple of the UTF-8 length of `cp`.

    swap (u8str* self, u8str* other)

    normalize (u8str* self, enum u8str_norm form)

rewrites the stored bytes into the normalization form. The only method which
changes the bytes of existing content.

## Normalization

    u8str normalized (u8str* self, enum u8str_norm form)

returns a new string in the normalization form.

    bool is_normalized (u8str* self, enum u8str_norm form)

true if the stored bytes already are in that form.

    int u8str_unicode_version ()

## Lookup

    size_t find (u8str* self, const char8_t* needle)
    size_t rfind (u8str* self, const char8_t* needle)

the position of the first or last occurrence of `needle`. The empty needle
is found at 0, resp. at `size`.

    size_t find_cp (u8str* self, char32_t cp)

the position of the first occurrence of a code point.

    size_t find_first_of (u8str* self, const char8_t* set)
    size_t find_last_of (u8str* self, const char8_t* set)
    size_t find_first_not_of (u8str* self, const char8_t* set)
    size_t find_last_not_of (u8str* self, const char8_t* set)

the position of the first or last code point which is, resp. is not, one of
the code points of `set`.

    size_t count (u8str* self, char32_t cp)

the number of occurrences of a code point.

    u8str substr (u8str* self, size_t pos, size_t count)

a new string of `count` bytes starting at `pos`. `count` is clamped to the
end; `pos` and `pos + count` must be boundaries.

## Observers

    int compare (u8str* self, const char8_t* c_str)
    int key_compare (u8str* self, u8str* other)

negative, 0 or positive, by the code point order of the NFC forms.

    int equal (u8str* self, u8str* other)

canonical equivalence.

    int compare_bytes (u8str* self, u8str* other)
    int equal_bytes (u8str* self, u8str* other)

by the stored bytes, without normalization.

    size_t hash (u8str* self)

a hash of the NFC form: `equal` strings have equal hashes.

# Not provided

* **Grapheme clusters** (UAX #29). A character boundary can still fall
  between a base letter and its combining mark, or inside an emoji sequence
  or a flag. `length` counts code points, not what the user sees as
  characters.
* **Case mapping and case folding**. `toupper`, `tolower` and caseless
  comparison are locale- and context-dependent and need more tables.
* **Collation** (UCA, UTS #10). `compare` is not a dictionary order, and not
  locale-aware.
* **Normalization-insensitive search**. Normalize both sides first.
* Word and line breaking, bidi, display width.
* Embedded U+0000, other encodings (`wstring`, `u16string`, `u32string`), and
  the [algorithm](algorithm.md) methods, which would work on bytes.

# Differences to std::u8string

| | std::u8string | u8str |
|---|---|---|
| contents | any `char8_t` sequence | always well-formed UTF-8 |
| ill-formed input | stored as is | repaired with U+FFFD |
| `size` | code units | bytes; `length` gives code points |
| positions | any code unit offset, can split a character | byte offsets, asserted to be character boundaries |
| `at`, `front`, `back`, iterator | one code unit | one code point |
| `find_first_of` set | code units | code points |
| `push_back`, `pop_back`, `erase` | one code unit | one code point |
| `==`, `<`, hash | code units | canonical equivalence (NFC) |
| normalization | none | `normalize`, `normalized`, `is_normalized` |
