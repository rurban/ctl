# u8string - CTL - C Container Template library

Defined in header **<ctl/u8string.h>**, CTL prefix **u8str**,
deriving from [vector](vector.md).

A Unicode string, stored as UTF-8. Unlike `std::u8string`, which is only a
container of `char8_t` code units, a `u8str` is always well-formed UTF-8, is
indexed by code point, cannot be cut inside a character, and compares by
canonical equivalence.

**Status: specification.** The implementation is being brought in line with
this document; `tests/func/test_u8string`, the `tests/verify/u8str-*` cases and
`tests/fuzz/fuzz_u8string` test against it.

# SYNOPSIS

    #include <ctl/u8string.h>

    u8str s = u8str_init (u8"Gru\u00df");   // "Gruß"
    u8str_push_back (&s, 0x1F600);           // one code point, 4 bytes
    assert (u8str_length (&s) == 5);         // code points
    assert (s.size == 9);                    // bytes

    u8str a = u8str_init (u8"\u00c5");       // Å  LATIN CAPITAL A WITH RING
    u8str b = u8str_init (u8"A\u030a");      // A + COMBINING RING ABOVE
    assert (u8str_equal (&a, &b));           // canonically equivalent
    assert (!u8str_equal_bytes (&a, &b));    // but different bytes

    u8str_free (&s); u8str_free (&a); u8str_free (&b);

# DESCRIPTION

## Units

Three units are kept apart, and every method states which one it uses:

* **byte**, the UTF-8 code unit `char8_t`. Storage only: `size`, `capacity`,
  `reserve`, `data`, `c_str`.
* **code point**, a Unicode scalar value `char32_t`: U+0000..U+D7FF and
  U+E000..U+10FFFF. This is the *character* of this API. Every index, count
  and position argument, and every position returned, is in code points.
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

No method can split a code point: there is no public method which takes a
byte offset.

## Invalid input

Every method which takes bytes (`init`, `append`, `insert_str`, `replace`,
`find` and the other searches) validates them.

Ill-formed input is **repaired**, not rejected: each maximal ill-formed
subsequence is replaced by one U+FFFD REPLACEMENT CHARACTER, as recommended by
the Unicode Standard (3.9, "U+FFFD Substitution of Maximal Subparts") and done
by the WHATWG decoder. So `u8str_init ("a\xff" "b")` holds `a`, U+FFFD, `b`.

Callers which must reject instead check first with `u8str_is_valid_utf8`.

Methods which take a code point (`push_back`, `insert`, `resize`, `count`,
`find_cp`) store U+FFFD for a value which is not a scalar value (a surrogate,
or above U+10FFFF) and for U+0000.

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

All searches return a code point index, or `SIZE_MAX` if nothing is found.

## Complexity

With n bytes and an index i in code points:

* `size`, `capacity`, `empty`, `c_str`, `data`, `back` - constant 𝓞(1)
* `length`, `at`, `front`..`at(i)`, any indexed access or modifier - 𝓞(n),
  as a code point index has to be converted to a byte offset by scanning.
  Iterate with the iterator instead of `at (i)` in a loop.
* `push_back`, `append`, `pop_back` - amortized constant in the bytes added
* `compare`, `equal`, `hash` - 𝓞(n); the NFC form is cached until the string
  is modified
* searches - 𝓞(n·m)

## Backends

Normalization needs Unicode data.

* **libu8ident_c**, the default: the single-file amalgam of
  [libu8ident](https://github.com/rurban/libu8ident), shipped with the CTL.
  Provides NFC. Nothing to install or link.
* **libunistring**, with `#define CTL_U8STR_UNISTRING` before the include and
  `-lunistring`: provides all forms.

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

    char32_t at (u8str* self, size_t index)

returns the code point at code point index `index`. Asserts
`index < length`. 𝓞(n).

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

the code point index of the iterator. 𝓞(n).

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

    insert (u8str* self, size_t index, char32_t cp)
    insert_str (u8str* self, size_t index, const char8_t* c_str)

insert before the code point at `index`. `index == length` appends. Asserts
`index <= length`.

    erase (u8str* self, size_t index)

removes the code point at `index`. Asserts `index < length`.

    erase_n (u8str* self, size_t index, size_t count)

removes up to `count` code points starting at `index`, clamped to the end.

    replace (u8str* self, size_t index, size_t count, const char8_t* c_str)

replaces up to `count` code points starting at `index` by `c_str`.

    resize (u8str* self, size_t length, char32_t cp)

sets the length in code points, cutting whole code points at the end or
appending `cp`.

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

the code point index of the first or last occurrence of `needle`. The empty
needle is found at 0, resp. at `length`.

    size_t find_cp (u8str* self, char32_t cp)

the index of the first occurrence of a code point.

    size_t find_first_of (u8str* self, const char8_t* set)
    size_t find_last_of (u8str* self, const char8_t* set)
    size_t find_first_not_of (u8str* self, const char8_t* set)
    size_t find_last_not_of (u8str* self, const char8_t* set)

the index of the first or last code point which is, resp. is not, one of the
code points of `set`.

    size_t count (u8str* self, char32_t cp)

the number of occurrences of a code point.

    u8str substr (u8str* self, size_t index, size_t count)

a new string of up to `count` code points starting at `index`, clamped to the
end. Asserts `index <= length`.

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

* **Grapheme clusters** (UAX #29). A code point index can still fall between
  a base letter and its combining mark, or inside an emoji sequence or a
  flag. `length` counts code points, not what the user sees as characters.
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
| index, `at`, `substr`, `erase`, `insert` | code units, can split a character | code points |
| `find` result | code unit offset | code point index |
| `find_first_of` set | code units | code points |
| `push_back` | one code unit | one code point |
| `==`, `<`, hash | code units | canonical equivalence (NFC) |
| normalization | none | `normalize`, `normalized`, `is_normalized` |
| random access | 𝓞(1) | 𝓞(n) |
