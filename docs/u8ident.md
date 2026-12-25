# u8ident - CTL - C Container Template library

Defined in header **<ctl/u8ident.h>**, CTL prefix **u8id**, built on
[u8string](u8string.md) and [libu8ident](https://github.com/rurban/libu8ident).
Not a template: there is no `T`.

A Unicode identifier which is safe to show to a user: a name in a programming
language, a user or file name. A `u8id` is either a valid identifier in the
sense of [UTS #39](http://unicode.org/reports/tr39/), Unicode Security
Mechanisms, or it is empty and tells why not.

# SYNOPSIS

    #include <ctl/u8ident.h>

    u8id a = u8id_init ("Caf\u00e9");          // Latin: valid
    assert (u8id_valid (&a));

    u8id b = u8id_init (U8STR ("p\u0430ypal")); // Latin with a Cyrillic а
    assert (!u8id_valid (&b));
    assert (u8id_error (&b) == U8ID_ERR_SCRIPTS);
    assert (u8id_empty (&b));

    u8id_free (&a); u8id_free (&b);

# DESCRIPTION

## What is a valid identifier

The check is done by libu8ident. With its default profile, **TR39 profile 4,
Moderately Restrictive**, a string is a valid identifier if all of this holds:

1. It is not empty and is well-formed UTF-8 without a NUL byte. Unlike
   [u8string](u8string.md), ill-formed input is **rejected**, not repaired:
   `U8ID_ERR_ENCODING`. u8ident checks this itself, before libu8ident.
2. It starts with an identifier start character or `_` and continues with
   identifier continue characters (UAX #31), and every character has the
   Identifier_Status *Allowed* of UTS #39 (libu8ident's `U8ID_TR31_ALLOWED`).
   Else `U8ID_ERR_XID`.

   The five *medial* characters `'` `-` `.` `:` and U+00B7 MIDDLE DOT are
   valid between two other characters only, as in UAX #31:

       <Start> <Continue>* (<Medial> <Continue>+)*

   `a:b:c`, `a-b`, `x.y'z` and `a-1` are valid. A medial at the start (`-a`,
   `:`), at the end (`a-`) or after another one (`a::b`, `a-.b`) is
   `U8ID_ERR_XID`. u8ident checks this itself, with every backend and
   profile: the libraries disagree here. A medial has no script and does not
   take part in the normalization.
3. All its characters are from Recommended scripts. Else `U8ID_ERR_SCRIPT`.
4. Its scripts may be mixed only as the profile allows. Else
   `U8ID_ERR_SCRIPTS`. Allowed are:
   * ASCII only, or a single script,
   * Latin + Han + Hiragana + Katakana, Latin + Han + Bopomofo,
     Latin + Han + Hangul,
   * Latin and one other Recommended script, except Cyrillic and Greek.
5. Combining marks follow a base they can combine with. Else
   `U8ID_ERR_COMBINE`.

Pure ASCII identifiers, `[A-Za-z_][A-Za-z0-9_]*`, are valid in every context
which has not seen a script that may not be mixed with Latin.

## Contexts: scripts are remembered

Mixed scripts are judged over a **context**, not over a single identifier: the
scripts of the identifiers accepted so far are remembered, and a later
identifier in a script which may not be mixed with them is rejected. A context
is a source file for a compiler, a directory for a filesystem.

So the result of a check can depend on the identifiers checked before in the
same context. There is one default context. `u8id_new_ctx` starts a fresh one,
`u8id_set_ctx` switches, `u8id_free_ctx` deletes one.

The context, the profile and the normalization form are global state of
libu8ident. u8ident is not thread-safe.

## Normalization and comparison

A valid `u8id` is stored **NFC-normalized**. If the input was valid but not
NFC, the stored identifier is its NFC form and `u8id_normalized` tells that the
bytes differ from the input.

Therefore two `u8id` are the same identifier exactly if their bytes are the
same. `compare`, `equal` and `hash` are **by bytes**: code point identity, as
security-sensitive comparison needs. This differs from
[u8string](u8string.md), where they are by canonical equivalence; for stored
identifiers both agree, as they are in NFC.

## Invalid input

There are no errors to catch. An invalid identifier is an **empty** `u8id`
with `u8id_error` set to the reason. `u8id_valid` is false, `c_str`, `data`,
`str`, `size`, `length` and the iterators work on the empty string. Nothing
asserts on bad input: rejecting it is the purpose of the type. Only `at`,
`front` and `back` need a character, as in [u8string](u8string.md).

A modifier which would make the identifier invalid leaves it unchanged and
returns false.

## Immutable characters

There are no methods to change single characters or bytes: every change goes
through the check. A `u8id` is built with `init`, replaced with `assign`, and
extended with `append`, each checking the whole result.

## Backends

u8ident needs libu8ident 0.6 or later, which fixed its normalization: either
the full library `-lu8ident`, or **libu8ident_c**, `-lu8ident_c`, its small
single-file variant with the fixed TR39 profile 4 and NFC, made for compilers.
Define `CTL_U8ID_LIBU8IDENT_C` before the include for the latter.

u8ident initializes libu8ident at its first use, with profile 4, NFC and
`U8ID_TR31_ALLOWED`. Do not call `u8ident_init` yourself, it deletes all
contexts: use `u8id_set_profile`.

With the full library another profile can be selected with `u8id_set_profile`,
see [libu8ident](https://github.com/rurban/libu8ident) for profiles 1 to 6 and
C11.

**libu8ident_c** differs:

* It has only its one profile, TR39 profile 4.
* It does not normalize. Its identifier characters are all stable under NFC,
  and it rejects the others with `U8ID_ERR_XID`: the decomposed `e` U+0301 is
  not normalized to `é`, it is invalid. `u8id_normalized` is never true.
* It rejects Greek letters which are confusable with Latin with
  `U8ID_ERR_CONFUS`.
* [u8string](u8string.md) cannot use it as normalization backend, and needs
  libunistring or a `CTL_U8STR_NORMALIZE` then.

The normalization backend of [u8string](u8string.md) is independent. If it is
libu8ident too (`CTL_U8STR_LIBU8IDENT`, the default without libunistring), then
a u8string method which normalizes to another form than NFC deletes all u8ident
contexts. The profile stays selected. The methods of u8ident itself only
normalize to NFC.

With `CTL_U8ID_CUSTOM` no library is needed: `<ctl/u8ident.h>` then declares
the types and the five functions `u8ident_init`, `u8ident_check_buf`,
`u8ident_new_ctx`, `u8ident_set_ctx` and `u8ident_free_ctx`, which you define.

# Member types

`u8id`                 the identifier

`u8id_it`              being `u8str_it`, iterates code points

`enum u8id_errors`     the result of a check, from libu8ident:

    U8ID_EOK = 0            valid
    U8ID_EOK_NORM = 1       valid, but was not normalized
    U8ID_ERR_XID = -1       a character is not allowed in identifiers
    U8ID_ERR_SCRIPT = -2    a script is not allowed
    U8ID_ERR_SCRIPTS = -3   scripts may not be mixed
    U8ID_ERR_ENCODING = -4  ill-formed UTF-8, or empty
    U8ID_ERR_COMBINE = -5   a combining mark without a matching base
    U8ID_ERR_CONFUS = -6    confusable, only with libu8ident_c

`u8id_ctx_t`           a context, from libu8ident

## Member functions

    u8id init (const char* c_str)

checks the NUL-terminated UTF-8 string in the current context and constructs
the identifier: its NFC form if valid, else the empty identifier with the
error.

    u8id init_n (const char* bytes, size_t n)

the same from `n` bytes. A NUL byte in them is ill-formed.

    free (u8id* self)

    u8id copy (u8id* self)

a copy, without checking again.

## Checking

    enum u8id_errors u8id_check (const char* c_str)

checks a string in the current context without constructing anything. The
scripts of a valid string are remembered in the context, as with `init`.

    bool valid (u8id* self)

true if it holds an identifier.

    enum u8id_errors error (u8id* self)

`U8ID_EOK` or `U8ID_EOK_NORM` if valid, else the reason.

    bool normalized (u8id* self)

true if the input was valid but not in NFC, so the stored bytes differ from
the input.

    const char* u8id_error_str (enum u8id_errors error)

a short English description.

## Contexts and profile

    u8id_ctx_t u8id_new_ctx ()

creates a fresh context without remembered scripts, and switches to it.

    bool u8id_set_ctx (u8id_ctx_t ctx)

switches to a context. False if there is no such context.

    bool u8id_free_ctx (u8id_ctx_t ctx)

deletes a context. False if there is no such context.

    bool u8id_set_profile (int profile)

selects the TR39 profile for all following checks, and deletes all contexts.
False and no change if the backend does not have it; libu8ident_c only has 4,
also as its `U8ID_PROFILE_TR39_4`.

## Element access

    const u8str* str (u8id* self)

the identifier as [u8string](u8string.md), read-only.

    const char* c_str (u8id* self)
    const char8_t* data (u8id* self)

the NUL-terminated UTF-8 bytes; the empty string if invalid.

    char32_t at (u8id* self, size_t pos)
    char32_t front (u8id* self)
    char32_t back (u8id* self)

code points, with positions as in [u8string](u8string.md): byte offsets on
character boundaries. Of a valid identifier only: out of range asserts.

## Iterators

    u8id_it begin (u8id* self)
    u8id_it end (u8id* self)

iterate code points, with the `u8str_it_*` functions.

## Capacity

    int empty (u8id* self)

true if invalid: a valid identifier is never empty.

    size_t size (u8id* self)

in bytes.

    size_t length (u8id* self)

in code points.

## Modifiers

    bool assign (u8id* self, const char* c_str)

replaces the identifier if `c_str` is valid. Else `self` is unchanged, false is
returned, and `u8id_error` keeps the state of the unchanged identifier.

    bool append (u8id* self, const char* c_str)

appends, if the whole result is a valid identifier. `c_str` alone need not be
one: digits and marks can be appended. Else unchanged and false.

    clear (u8id* self)

makes it the empty, invalid identifier with the error `U8ID_ERR_ENCODING`.

    swap (u8id* self, u8id* other)

## Observers

    int compare (u8id* self, const char* c_str)
    int key_compare (u8id* self, u8id* other)
    int equal (u8id* self, u8id* other)

by the stored bytes.

    size_t hash (u8id* self)

of the stored bytes: usable as key of `unordered_set` and `unordered_map`.

# Known deviations

libu8ident 0.6 does not yet do all of the above. The tests keep these cases
behind `SPEC_BUG` (tests/func/test_u8ident.c, assert them with
`-DTEST_U8ID_STRICT`) and `KNOWN_` (tests/fuzz/fuzz_u8ident.cc):

* Contexts are a stack: switching to or deleting a context forgets the ones
  created after it, a new context can start with the scripts of a deleted
  one, and `u8id_set_profile` only clears the default context.
* A rejected identifier can leave its scripts in the context.
* Which scripts may be mixed can depend on their order.
* At most 4 combining marks in the whole identifier, not in a row.
* Some combining marks are accepted alone. `U8ID_ERR_SCRIPT` is not returned
  with profile 4, such characters are `U8ID_ERR_XID`. Bopomofo is rejected.
* The characters are checked before normalization: the stored NFC form of a
  valid identifier can be invalid when checked again.
* libu8ident_c rejects all Hangul syllables and all combining marks.

# Not provided

* **Confusables.** Detecting identifiers which look alike (`paypal` with a
  Cyrillic `а` is rejected by the script rule, but two all-Latin look-alikes
  are not) needs libu8ident built with `--enable-confus`, which is optional
  there.
* Case-insensitive identifiers, and the other normalization forms: identifiers
  are NFC.
* Changing characters in place, searching, substrings: take `u8id_str` and use
  [u8string](u8string.md) on a copy.
