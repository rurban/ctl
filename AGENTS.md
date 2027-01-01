# CTL: rules for agents

Header-only C container library (`ctl/*.h`), templated by `#define T` before
the include. Tests compare against the C++ STL.

## Branches and commits

- Do feature and fix work on a topic branch, not on `master`, and open a PR
  to `master`; Full CI only runs on `master`, `smoke` and PRs into them,
  Minor CI on other branches.
- Only the release commit is signed (`git commit -S`); other commits are not.
- One logical change per commit (fix, tests, docs, perf graphs separately).
- Outdated branches go to `old/<name>` (local and remote), merged ones are
  deleted. Ask before deleting a branch.

## Build and checks

- `make check` builds and runs all tests (`TESTS` in GNUmakefile).
- CI also builds with `LONG=1`, which adds `-Werror -DLONG`: new code and tests
  must compile without any warning, with gcc and clang, `-std=c99/c11` and
  C++ (`-std=c++17` up to `c++26`, also `-stdlib=libc++`).
- `SANITIZE=1` (ASan+UBSan), `O0=1 ... Ofast=1`, `SRAND=0`, `SEED=n`
  reproduce CI jobs. A failing random test prints `SEED=`; rebuild with
  `make SEED=<n>` to reproduce.
- `-march=native` is only used for the tests and benchmarks, never for
  installed artifacts. Packages are header-only.
- Run single test binaries or narrow targets while iterating; the full
  `LONG=1` suite takes ~30 min (test_map, test_unordered_map are slow).

## Tests

- Container tests in `tests/func/test_<c>.cc` compare with the STL, including
  capacities: `TEST_FAIL` exits 1. Match libstdc++ *and* libc++ behavior.
- Every policy macro combination needs a test binary in `TESTS`, e.g.
  `test_unordered_set_{power2,cached,sleep}` and `test_uset_sec{0..5,1c,4c,5c}`
  for all `CTL_USET_SECURITY_COLLCOUNTING` modes.
- New tests must catch real bugs: check them by mutating the code once.

## Formal verification (`make verify`)

- `tests/verify/*.c`: native run, then esbmc with `--unwind 6
  --no-unwinding-assertions`. Loops longer than the unwind are silently cut,
  so keep models small (e.g. `uset__rehash(&a, 4)` instead of 8 buckets) and
  confirm a harness by a mutant assertion that must fail.
- `make verify-coverage` must stay >= 98% of the public methods
  (`api.lst`), also with `VERIFY_NO_SLOW=1`; a new public method needs a
  verify case that is not slow.
- Cases needing more than `VERIFY_TIMEOUT` (120 s) go into `VERIFY_SLOW`. CI
  runs `make verify VERIFY_NO_SLOW=1`: slow cases only run natively there,
  so model check them locally with a plain `make verify`.

## Fuzzing (`make fuzz`, `make fuzz-regress`)

- `tests/fuzz/fuzz_<c>.cc` libFuzzer harnesses (clang++) compare with the STL.
  New modes get their own harness (`fuzz_unordered_set_sec{1,4,5}.cc`).
- Corpora `tests/fuzz/corpus/` are not tracked. Inputs that found a bug go to
  `tests/fuzz/regress/<name>-<n>`.

## Benchmarks and docs

- Benchmarks are permanent: `tests/perf/<c>/perf_<c>_<op>.{c,cc}`, graphs via
  `PNG="<c>" ./gen_images.sh` into `docs/images/`, linked from README.md.
- `docs/index.md` is generated from README.md: run `./update-index.pl`, not
  `make docs/index.md` (that builds the whole test chain).
- Man pages `docs/man/*.3` are generated from `docs/*.md` (`make man`, needs
  ronn) and shipped in the release tarball.
- User-visible changes get an entry in `Changes` and the container's
  `docs/<c>.md`.

## Release

In this order:

1. Bump `CTL_VERSION` (YYYYNN, NN counts the releases of the year) and
   `CTL_VERSION_STRING` in `ctl/ctl.h`, `Changes`
   entry, `fedora/c-ctl.spec` (Version, %changelog), `debian/changelog`.
   Drop the `debian/patches` that are upstream now.
2. Signed release commit "Release X.Y (CTL_VERSION)" on master, dated the
   release day: `Changes` must carry today's date. Full tests.
3. `make release-check`: read-only checks, the SRPM, and the Debian
   packages built in a debian:sid container with lintian and autopkgtest
   (needs `sudo podman`). Fix and repeat until it passes.
4. `make release`: release-check, signed tag `X.Y`, push, waits for CI
   (a macOS job that never got a runner is ignored; failed macOS steps
   are not), signs the tarballs with the release key
   `38A4167B0DB69E49C5F7216CB8C28866AB27A7A2` (binary `.sig`), GitHub
   release `X.Y` with the tarballs, `.sig`, `c-ctl.spec` and the SRPM,
   then `make fedora-upload` (koji scratch builds rawhide and the two
   newest fNN, copr `rurban/ctl`) and `make debian-upload` (`debsign`
   with the key from `~/.devscripts`, not the release key, then
   mentors.debian.net).
5. Post the printed Spec and SRPM URLs to the Fedora review bug.
