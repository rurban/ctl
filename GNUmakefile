PREFIX = /usr/local
CC ?= gcc
CXX ?= g++
VERSION := $(shell grep 'define CTL_VERSION_STRING' ctl/ctl.h | cut -f2 -d'"')
VERSION ?= 4.0

.SUFFIXES: .cc .c .i .ii .o .md .3
.PHONY: all check man install clean doc images perf examples verify verify-coverage coverage gcov cppcheck asan \
        debug stress stress-long ALWAYS

TRY_CXX26 := $(shell $(CXX) -std=c++26 -I. tests/perf/lst/perf_list_push_back.cc -o /dev/null)
ifeq ($(.SHELLSTATUS),0)
CXX += -std=c++26
else
TRY_CXX23 := $(shell $(CXX) -std=c++23 -I. tests/perf/lst/perf_list_push_back.cc -o /dev/null)
ifeq ($(.SHELLSTATUS),0)
CXX += -std=c++23
else
TRY_CXX20 := $(shell $(CXX) -std=c++20 -I. tests/perf/lst/perf_list_push_back.cc -o /dev/null)
ifeq ($(.SHELLSTATUS),0)
CXX += -std=c++20
else
TRY_CXX2a := $(shell $(CXX) -std=c++2a -I. tests/perf/lst/perf_list_push_back.cc -o /dev/null)
ifeq ($(.SHELLSTATUS),0)
CXX += -std=c++2a
else
TRY_CXX17 := $(shell $(CXX) -std=c++17 -I. tests/perf/lst/perf_list_push_back.cc -o /dev/null)
ifeq ($(.SHELLSTATUS),0)
CXX += -std=c++17
else
TRY_CXX11 := $(shell $(CXX) -std=c++11 -I. tests/perf/lst/perf_list_push_back.cc -o /dev/null)
ifeq ($(.SHELLSTATUS),0)
CXX += -std=c++11
endif
endif
endif
endif
endif
endif
CC += -std=c11

LONG = 0
SANITIZE = 0
SRAND = 1
GCOV = 0

O0 = 0
O1 = 0
O2 = 0
O3 = 0
Og = 0
Ofast = 0
Os = 0

CFLAGS  = -I.
CFLAGS += -Wall -Wextra -Wpedantic -Wfatal-errors -Wshadow
CFLAGS += -g
# only targetting intel
TRY_MARCH_NATIVE := $(shell $(CC) $(CFLAGS) -march=native -mtune=native -c -o /dev/null tests/verify/vector-1.c)
ifeq ($(.SHELLSTATUS),0)
CFLAGS += -march=native -mtune=native
endif

ifeq (1, $(LONG))
CFLAGS += -Werror
CFLAGS += -DLONG
endif

ifeq (1, $(DEBUG))
O0 = 1
CFLAGS += -DDEBUG
endif

ifeq (1, $(SANITIZE))
CFLAGS += -fsanitize=address,undefined -fno-omit-frame-pointer -DHAVE_ASAN
endif

ifeq (1, $(GCOV))
Og = 1
# keep the unused and the inlined functions, to count them. libstdc++ inline
# functions kept this way may reference symbols it does not export.
CFLAGS += -fprofile-arcs -ftest-coverage -fno-inline -fkeep-inline-functions \
          -Wl,--unresolved-symbols=ignore-in-object-files -lgcov
endif

ifeq (1, $(Og))
CFLAGS += -Og
else
ifeq (1, $(O0))
CFLAGS += -O0
else
ifeq (1, $(O1))
CFLAGS += -O1
else
ifeq (1, $(O2))
CFLAGS += -O2
else
ifeq (1, $(O3))
CFLAGS += -O3
else
ifeq (1, $(Ofast))
CFLAGS += -Ofast
else
ifeq (1, $(Os))
CFLAGS += -Os
else
CFLAGS += -O3
endif
endif
endif
endif
endif
endif
endif

ifeq (1, $(SRAND))
CFLAGS += -DSRAND
ifneq ($(SEED),)
CFLAGS += -DSEED=$(SEED)
endif
else
ifneq ($(SEED),)
CFLAGS += -DSRAND -DSEED=$(SEED)
endif
endif

CXXFLAGS += $(CFLAGS)

H        = $(wildcard ctl/*.h) $(wildcard ctl/bits/*.h)
COMMON_H = ctl/ctl.h ctl/algorithm.h ctl/bits/container.h \
           ctl/bits/integral.h ctl/bits/iterators.h ctl/bits/iterator_vtable.h
USET_SECURITY = $(addprefix tests/func/test_uset_sec, 0 1 2 3 4 5 1c 4c 5c)
SWISS_SECURITY = $(addprefix tests/func/test_swiss_sec, 0 2 3 0c 2c 3c)
TESTS = \
	tests/func/test_vector \
	tests/func/test_vector_pointer_types \
	tests/func/test_string \
	tests/func/test_array \
	tests/func/test_deque \
	tests/func/test_deque_bucket \
	tests/func/test_list \
	tests/func/test_set \
	tests/func/test_set_join_split \
	tests/func/test_btree_set \
	tests/func/test_btree_set_algorithm \
	tests/func/test_unordered_set \
	tests/func/test_unordered_set_static_hash \
	tests/func/test_swisstable \
	tests/func/test_hashmap \
	tests/func/test_bvector \
	tests/func/test_span \
	tests/func/test_strv \
	tests/func/test_generic_dispatch \
	tests/func/test_priority_queue \
	tests/func/test_queue \
	tests/func/test_stack \
	tests/func/test_forward_list \
	tests/func/test_unordered_set_power2 \
	tests/func/test_unordered_set_cached \
	tests/func/test_unordered_set_sleep \
	$(USET_SECURITY) \
	$(SWISS_SECURITY) \
	tests/func/test_hashmap_power2 \
	tests/func/test_hashmap_cached \
	tests/func/test_hashmap_sleep \
	tests/func/test_swisstable_power2 \
	tests/func/test_swisstable_cached \
	tests/func/test_swisstable_sleep \
	tests/func/test_double_array \
	tests/func/test_int_vector \
	tests/func/test_numeric \
	tests/func/test_vec_capacity \
	tests/func/test_str_capacity \
	tests/func/test_integral \
	tests/func/test_integral_c11 \
	tests/func/test_c11 \
	tests/func/test_container_composing \
	tests/func/test_generic_iter \
	tests/func/test_generic_iter2 \
	tests/func/test_flat_set \
	tests/func/test_flat_map \
	tests/func/test_inplace_vector \
	tests/func/test_hive \
        tests/func/test_overload \
	tests/func/test_map \
	tests/func/test_unordered_map \
	tests/func/test_algorithm_cov \
	tests/func/test_hash_funcs \
	tests/func/test_list_c \
	tests/func/test_seq_coverage \
	tests/func/test_seq_noassert \
	tests/func/test_unordered_set_api

# u8string.h needs a normalization backend: libu8ident >= 0.7 or libunistring.
# Override with U8STR_BACKEND=u8ident or U8STR_BACKEND=unistring.
ifeq ($(U8STR_BACKEND),)
U8STR_BACKEND := $(shell { printf '\043include <uninorm.h>\n' | $(CC) -E -x c - >/dev/null 2>&1 && echo unistring; } || \
  { pkg-config --atleast-version=0.7 libu8ident 2>/dev/null && echo u8ident; })
endif
ifeq ($(U8STR_BACKEND),u8ident)
U8STR_CFLAGS := -DCTL_U8STR_LIBU8IDENT $(shell pkg-config --cflags libu8ident)
U8STR_LIBS := $(shell pkg-config --libs libu8ident)
endif
ifeq ($(U8STR_BACKEND),unistring)
U8STR_CFLAGS := -DCTL_U8STR_UNISTRING
U8STR_LIBS := -lunistring
endif
ifneq ($(U8STR_LIBS),)
TESTS += tests/func/test_u8string
endif

# u8ident.h needs libu8ident >= 0.7, or with U8ID_BACKEND=u8ident_c its
# libu8ident_c, which only has NFC, not enough for u8string.h: with
# libunistring only.
ifeq ($(U8ID_BACKEND),)
U8ID_BACKEND := $(shell pkg-config --atleast-version=0.7 libu8ident 2>/dev/null && echo u8ident)
endif
ifeq ($(U8ID_BACKEND),u8ident)
U8ID_CFLAGS := $(shell pkg-config --cflags libu8ident)
U8ID_LIBS := $(shell pkg-config --libs libu8ident)
endif
ifeq ($(U8ID_BACKEND)-$(U8STR_BACKEND),u8ident_c-unistring)
U8ID_CFLAGS := -DCTL_U8ID_LIBU8IDENT_C $(shell pkg-config --cflags libu8ident_c)
U8ID_LIBS := $(shell pkg-config --libs libu8ident_c)
endif
ifeq ($(U8STR_LIBS),)
U8ID_LIBS :=
endif
ifneq ($(U8ID_LIBS),)
TESTS += tests/func/test_u8ident
endif

EXAMPLES = \
	examples/astar \
	examples/postfix \
	examples/json \
	examples/snow \
	examples/6502

check: $(TESTS) docs/index.md
	$(foreach bin,$(TESTS),./$(bin) &&) exit 0
	@$(CC) --version | head -n2
	@echo $(CC) $(CFLAGS)
	@$(CXX) --version | head -n2
	@echo $(CXX) $(CXXFLAGS)

all: check perf examples api.lst compile_commands.json

api.lst: $(H) GNUmakefile
	perl -lne'/^static.*?JOIN\(A, (\w+)\)(\(.+\))$$/ && print "$$ARGV: $$1 $$2"' ctl/*.h > $@

.cflags: ALWAYS
	@echo "$(CC);$(CXX) $(CFLAGS)" >$@.tmp; cmp $@.tmp $@ >/dev/null || mv $@.tmp $@
images:
	./gen_images.sh

PERFS_C  = $(patsubst %.c,%, $(wildcard tests/perf/*/perf_*.c) \
           $(wildcard tests/perf/arr/gen_*.c) tests/perf/perf_compile_c11.c) \
           tests/perf/perf_compile_c11_algorithm
PERFS_CC = $(patsubst %.cc,%, $(wildcard tests/perf/*/perf_*.cc) \
	   $(wildcard tests/perf/arr/gen_*.cc) tests/perf/perf_compile_cc.cc) \
           tests/perf/perf_compile_cc_algorithm

tests/perf/arr/perf_arr_generate: tests/perf/arr/perf_arr_generate.c
	$(CC) $(CFLAGS) -o $@ $@.c
	tests/perf/arr/perf_arr_generate
perf: $(PERFS_C) $(PERFS_CC) tests/perf/arr/perf_arr_generate

$(wildcard tests/perf/lst/perf*.cc?) : $(COMMON_H) ctl/list.h
$(wildcard tests/perf/set/perf*.cc?) : $(COMMON_H) ctl/set.h
$(wildcard tests/perf/deq/perf*.cc?) : $(COMMON_H) ctl/deque.h
$(wildcard tests/perf/pqu/perf*.cc?) : $(COMMON_H) ctl/priority_queue.h
$(wildcard tests/perf/vec/perf*.cc?) : $(COMMON_H) ctl/vector.h
$(wildcard tests/perf/uset/perf*.cc?): $(COMMON_H) ctl/unordered_set.h
$(wildcard tests/perf/btset/perf*.cc?): $(COMMON_H) ctl/btree_set.h
$(wildcard tests/perf/swiss/perf*.cc?): $(COMMON_H) ctl/swisstable.h
$(wildcard tests/perf/str/perf*.cc?): $(COMMON_H) ctl/string.h ctl/vector.h
$(wildcard tests/perf/arr/gen*.cc?): $(COMMON_H) ctl/array.h

tests/perf/arr/gen_array0% : tests/perf/arr/gen_array0%.cc \
  tests/perf/arr/perf_arr_generate .cflags $(COMMON_H) ctl/array.h
	@$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/perf/arr/gen_arr0% : tests/perf/arr/gen_arr0%.c \
  tests/perf/arr/perf_arr_generate .cflags $(COMMON_H) ctl/array.h
	@$(CC) $(CFLAGS) -o $@ $@.c
tests/perf/perf_compile_c11_algorithm: $(H) tests/perf/perf_compile_c11.c
	$(CC) $(CFLAGS) -DALGORITHM -o $@ tests/perf/perf_compile_c11.c
tests/perf/perf_compile_cc_algorithm: tests/perf/perf_compile_cc.cc
	$(CXX) $(CXXFLAGS) -DALGORITHM -o $@ tests/perf/perf_compile_cc.cc

compile_commands.json : $(H) GNUmakefile
	-make clean
	bear -- make

examples: $(EXAMPLES)

# Each tests/verify/*.c is compiled and run natively with fixed values, then
# model checked with nondeterministic values (-DVERIFY_NONDET, see
# tests/verify/verify.h). Prefers esbmc (needs a build with a solver, e.g.
# the release binary), falls back to cbmc, else only runs natively.
# Override with VERIFIER=esbmc|cbmc|none, ESBMC=/path/to/esbmc.
VERIFY = $(patsubst %.c,%, $(wildcard tests/verify/*.c))
ESBMC ?= esbmc
VERIFY_UNWIND ?= 6
# seconds per model checker run, enforced by timeout(1): exit code 124
VERIFY_TIMEOUT ?= 120
# tests known to need more than VERIFY_TIMEOUT per checker run
VERIFY_SLOW = $(addprefix tests/verify/, uset-1 umap-1 uset-sec1 uset-sec4 uset-sec5 ivec-cov4 btst-1 btst-cov6 btst-iter btst-iter-prev \
  btst-iter-pos btst-iter-adv btst-iter-dist btst-iter-range btst-iter-range2 \
  u8id-append u8id-append-bad u8id-append4)
VERIFY_TIMEOUT_SLOW ?= 600
$(VERIFY_SLOW): VERIFY_TIMEOUT = $(VERIFY_TIMEOUT_SLOW)
# VERIFY_NO_SLOW=1 (CI): the slow tests are only built and run natively, not
# model checked, and verify-coverage does not count them. Run the complete
# make verify locally.
ifneq ($(VERIFY_NO_SLOW),)
$(VERIFY_SLOW): VERIFIER = slow
VERIFY_TIMEDOUT += $(notdir $(VERIFY_SLOW))
endif
# sorting 3 values recurses at most 3 deep: unwind 4 is complete (checked
# with unwinding assertions), the default 6 does not finish in 20 minutes
tests/verify/vec-sort: VERIFY_UNWIND = 4
$(addprefix tests/verify/uset-sec, 1 4 5): tests/verify/uset-sec.h
$(addprefix tests/verify/swiss-sec, 0 2): tests/verify/swiss-sec.h
ESBMC_CHECKS = --force-malloc-success --force-realloc-success           \
  --memory-leak-check --overflow-check --no-unwinding-assertions        \
  --smt-during-symex --smt-symex-guard                                  \
  --unwind $(VERIFY_UNWIND)
CBMC_CHECKS=--bounds-check --pointer-check --memory-leak-check            \
  --div-by-zero-check --signed-overflow-check --unsigned-overflow-check   \
  --pointer-overflow-check --conversion-check --undefined-shift-check     \
  --float-overflow-check --nan-check --enum-range-check                   \
  --depth 6 --unwind $(VERIFY_UNWIND)
# detected lazily, once, only when a verify target needs it
VERIFIER_DETECT = $(shell \
  if $(ESBMC) --list-solvers 2>&1 | grep -qE 'z3|boolector|bitwuzla|cvc5'; then echo esbmc; \
  elif command -v cbmc >/dev/null 2>&1; then echo cbmc; else echo none; fi)
VERIFIER ?= $(eval VERIFIER := $(VERIFIER_DETECT))$(VERIFIER)

# a failed or timed out model check must not leave an up-to-date target
.DELETE_ON_ERROR:

tests/verify/% : tests/verify/%.c tests/verify/verify.h $(H)
	$(CC) $(CFLAGS) $@.c -o $@ && ./$@
	@case "$(VERIFIER)" in \
	  esbmc) echo $(ESBMC) $(ESBMC_CHECKS) --quiet -I. -DVERIFY_NONDET $@.c; \
	         timeout $(VERIFY_TIMEOUT) $(ESBMC) $(ESBMC_CHECKS) --quiet -I. -DVERIFY_NONDET $@.c ;; \
	  cbmc)  echo cbmc $(CBMC_CHECKS) --compact-trace -I. -DVERIFY_NONDET $@.c; \
	         timeout $(VERIFY_TIMEOUT) cbmc $(CBMC_CHECKS) --compact-trace -I. -DVERIFY_NONDET $@.c ;; \
	  slow)  echo "VERIFY_NO_SLOW: $@ only run natively" ;; \
	  *)     echo "no esbmc (with a solver) or cbmc found: $@ only run natively" ;; \
	esac

verify: $(VERIFY)
	@echo "verified with $(VERIFIER)"

# fails below VERIFY_COVERAGE_MIN percent of the public methods verified
VERIFY_COVERAGE_MIN ?= 98
# cases that time out even with VERIFY_TIMEOUT_SLOW: not counted as verified
VERIFY_TIMEDOUT ?=
verify-coverage: api.lst
	perl tests/verify/coverage.pl --min=$(VERIFY_COVERAGE_MIN) --exclude="$(VERIFY_TIMEDOUT)"

# libFuzzer harnesses: each decodes the input into method calls on a CTL
# container and compares with the STL (tests/fuzz/fuzz.h). make fuzz builds
# and runs each for FUZZ_TIME seconds on its corpus tests/fuzz/corpus/<name>.
FUZZ = $(patsubst %.cc,%, $(wildcard tests/fuzz/fuzz_*.cc))
ifeq ($(U8STR_LIBS),)
FUZZ := $(filter-out tests/fuzz/fuzz_u8string, $(FUZZ))
endif
ifeq ($(U8ID_LIBS),)
FUZZ := $(filter-out tests/fuzz/fuzz_u8ident, $(FUZZ))
endif
FUZZ_CXX ?= clang++
FUZZ_TIME ?= 60
FUZZ_FLAGS = -std=c++20 -g -O1 -fno-omit-frame-pointer -fsanitize=fuzzer,address,undefined \
  -fno-sanitize-recover=undefined -I. -Itests/fuzz

tests/fuzz/fuzz_u8string : tests/fuzz/fuzz_u8string.cc $(wildcard tests/fuzz/*.h tests/fuzz/*.hh) $(H)
	$(FUZZ_CXX) $(FUZZ_FLAGS) $(U8STR_CFLAGS) $@.cc -o $@ $(U8STR_LIBS)
tests/fuzz/fuzz_u8ident : tests/fuzz/fuzz_u8ident.cc $(wildcard tests/fuzz/*.h tests/fuzz/*.hh) $(H)
	$(FUZZ_CXX) $(FUZZ_FLAGS) $(U8STR_CFLAGS) $(U8ID_CFLAGS) $@.cc -o $@ $(U8ID_LIBS) $(U8STR_LIBS)
tests/fuzz/fuzz_% : tests/fuzz/fuzz_%.cc $(wildcard tests/fuzz/*.h tests/fuzz/*.hh) $(H)
	$(FUZZ_CXX) $(FUZZ_FLAGS) $@.cc -o $@

# replay the inputs that found bugs: tests/fuzz/regress/<name>-<n> on fuzz_<name>
fuzz-regress: $(FUZZ)
	@fail=0; for r in tests/fuzz/regress/*; do n=$${r##*/}; n=$${n%-*}; \
	  ./tests/fuzz/fuzz_$$n $$r > /dev/null 2>&1 || { fail=1; echo "$$r: FAILED"; }; done; \
	  test $$fail = 0 && echo "fuzz-regress: all passed"; exit $$fail

fuzz-build: $(FUZZ)
fuzz: $(FUZZ)
	@fail=0; for f in $(FUZZ); do n=$${f#tests/fuzz/}; mkdir -p tests/fuzz/corpus/$$n; \
	  if ./$$f -max_total_time=$(FUZZ_TIME) -print_final_stats=1 \
	      -artifact_prefix=tests/fuzz/$$n- tests/fuzz/corpus/$$n > tests/fuzz/$$n.log 2>&1; \
	  then echo "$$n: ok $$(grep -E "DONE" tests/fuzz/$$n.log | tail -1)"; \
	  else fail=1; echo "$$n: FAILED, see tests/fuzz/$$n.log and tests/fuzz/$$n-*"; fi; \
	done; exit $$fail

cppcheck:
	cppcheck -j4 -I. --check-level=exhaustive tests/func/

# index.md, memory.md and numeric.md are not standalone man pages (index.md
# also drags in the whole README.md/test-binary chain via docs/index.md's
# own rule); exclude them instead of generating and immediately discarding.
MANPAGES = $(filter-out docs/man/index.h.3 docs/man/memory.h.3 docs/man/numeric.h.3, \
             $(patsubst docs/%.md,docs/man/%.h.3, $(wildcard docs/*.md)))

README.md: ./update-grid.pl tests/func/test_vector tests/func/test_string \
  tests/func/test_array tests/func/test_deque tests/func/test_list tests/func/test_set \
  tests/func/test_unordered_set	tests/func/test_priority_queue tests/func/test_queue \
  tests/func/test_stack
	./update-grid.pl

docs/index.md : README.md ./update-index.pl
	./update-index.pl

man: docs/man/ctl.h.3 $(MANPAGES)

RONN_ARGS=--manual "CTL Manual $(VERSION)" --organization=rurban/ctl
# man pages are best-effort: a broken/missing ronn (e.g. #24) must not
# block `make install` from installing the headers.
docs/man/ctl.h.3: docs/ctl.md
	@mkdir -p docs/man
	-ronn $(RONN_ARGS) < $< > $@

docs/man/%.h.3 : docs/%.md
	@mkdir -p docs/man
	-ronn $(RONN_ARGS) < $< > $@

clean:
	@rm -f .cflags .cflags.tmp
	@rm -f $(TESTS)
	@rm -f $(EXAMPLES)
	@rm -f $(PERFS_C) $(PERFS_CC) $(VERIFY)
	@rm -f *.gcov *.gcda *.gcno tests/*/*.gcda tests/*/*.gcno tests/perf/*/*.gcda tests/perf/*/*.gcno examples/*.gcda examples/*.gcno
	@rm -f tests/perf/arr/perf_arr_generate tests/perf/arr/gen_arr*
	@rm -f tests/perf/*.log
	@rm -f docs/man/ctl.h.3 docs/man/index.h.3 docs/man/memory.h.3 docs/man/numeric.h.3 $(MANPAGES)
	@if test -d docs/man; then rmdir docs/man; fi

help:
	@echo " make targets for the ctl, a header-only library for C"
	@echo " "
	@echo " all, check: run all tests"
	@echo " images:     generate the performance graphs"
	@echo " perf:       compile the performance binaries seperately"
	@echo " examples:   compile the examples"
	@echo " man:        create the manpages in docs/man"
	@echo " install:    copy to $(DESTDIR)$(PREFIX)/include/ctl"
	@echo "                     $(DESTDIR)$(PREFIX)/share/man/man3"
	@echo "                     $(DESTDIR)$(PREFIX)/share/doc/ctl"
	@echo " clean:      the tests, perf, examples and manpages"
	@echo " <file>.i:   expand the file with -DT=int for debugging"

ctl/string.i:
	$(call expand,$(subst .i,,$@))
ctl/map.i:
	$(call expand,$(subst .i,,$@),-DT=strint -DPOD)
ctl/unordered_map.i:
	$(call expand,$(subst .i,,$@),-DT=strint -DPOD)
ctl/array.i:
	$(call expand,$(subst .i,,$@),-DT=int -DN=128 -DPOD)
ctl/hashmap.i:
	$(call expand,$(subst .i,,$@),-DTK=int -DT=int -DPOD)

%.i : %.h
	@$(CC) $(CFLAGS) -DT=int -DPOD $< -E | clang-format -style=webkit
%.i : %.c
	@$(CC) $(CFLAGS) $< -E | clang-format -style=webkit
%.i : %.cc
	@$(CXX) $(CFLAGS) $< -E | clang-format -style=webkit
%.ii : %.cc
	@$(CXX) $(CFLAGS) $< -E -P | clang-format -style=webkit

examples/% : examples/%.c .cflags $(H)
	$(CC) $(CFLAGS) -o $@ $@.c

tests/func/test_deque:    .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/deque.h \
                          tests/func/test_deque.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_list:     .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/list.h \
                          tests/func/test_list.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_forward_list: .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/forward_list.h \
                          tests/func/test_forward_list.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_priority_queue: .cflags $(COMMON_H) tests/test.h \
                          tests/func/digi.hh ctl/priority_queue.h ctl/vector.h \
                          tests/func/test_priority_queue.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_queue:    .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/queue.h ctl/deque.h \
                          tests/func/test_queue.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_set:      .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/set.h \
                          tests/func/test_set.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_map:      .cflags $(H) tests/test.h tests/func/strint.hh ctl/set.h ctl/map.h tests/func/test_map.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_unordered_set: .cflags $(COMMON_H) ctl/unordered_set.h \
                          tests/func/test_unordered_set.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_unordered_set_power2: .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/unordered_set.h \
                          tests/func/test_unordered_set.cc
	$(CXX) $(CXXFLAGS) -DCTL_USET_GROWTH_POWER2 tests/func/test_unordered_set.cc -o $@
tests/func/test_unordered_set_cached: .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/unordered_set.h \
                          tests/func/test_unordered_set.cc
	$(CXX) $(CXXFLAGS) -DCTL_USET_CACHED_HASH tests/func/test_unordered_set.cc -o $@
tests/func/test_unordered_set_sleep: .cflags $(COMMON_H) tests/test.h ctl/unordered_set.h \
                          tests/func/test_unordered_set_sleep.c
	$(CC) $(CFLAGS) -O3 -finline tests/func/test_unordered_set_sleep.c -o $@
# every CTL_USET_SECURITY_COLLCOUNTING policy, the indexed ones also cached
$(USET_SECURITY): .cflags $(COMMON_H) tests/test.h ctl/unordered_set.h ctl/unordered_map.h \
                          ctl/flat_set.h ctl/set.h tests/func/test_unordered_set_security.c
	$(CC) $(CFLAGS) -DCTL_USET_SECURITY_COLLCOUNTING=$(word 1,$(subst c, ,$(subst tests/func/test_uset_sec,,$@))) \
	  $(if $(filter %c,$@),-DCTL_USET_CACHED_HASH) tests/func/test_unordered_set_security.c -o $@
tests/func/test_hashmap_power2: .cflags $(COMMON_H) tests/test.h ctl/hashmap.h ctl/bits/prime.h \
                          tests/func/test_hashmap.c
	$(CC) $(CFLAGS) -DCTL_USET_GROWTH_POWER2 tests/func/test_hashmap.c -o $@
tests/func/test_hashmap_cached: .cflags $(COMMON_H) tests/test.h ctl/hashmap.h ctl/bits/prime.h \
                          tests/func/test_hashmap.c
	$(CC) $(CFLAGS) -DCTL_USET_CACHED_HASH tests/func/test_hashmap.c -o $@
tests/func/test_hashmap_sleep: .cflags $(COMMON_H) tests/test.h ctl/hashmap.h ctl/bits/prime.h \
                          tests/func/test_hashmap_sleep.c
	$(CC) $(CFLAGS) -O3 -finline tests/func/test_hashmap_sleep.c -o $@
tests/func/test_swisstable_power2: .cflags $(COMMON_H) tests/test.h ctl/swisstable.h ctl/bits/prime.h \
                          tests/func/test_swisstable.c
	$(CC) $(CFLAGS) -DCTL_USET_GROWTH_POWER2 tests/func/test_swisstable.c -o $@
tests/func/test_swisstable_cached: .cflags $(COMMON_H) tests/test.h ctl/swisstable.h ctl/bits/prime.h \
                          tests/func/test_swisstable.c
	$(CC) $(CFLAGS) -DCTL_USET_CACHED_HASH tests/func/test_swisstable.c -o $@
tests/func/test_swisstable_sleep: .cflags $(COMMON_H) tests/test.h ctl/swisstable.h ctl/bits/prime.h \
                          tests/func/test_swisstable_sleep.c
	$(CC) $(CFLAGS) -O3 -finline tests/func/test_swisstable_sleep.c -o $@
# every swisstable CTL_USET_SECURITY_COLLCOUNTING policy, also cached
$(SWISS_SECURITY): .cflags $(COMMON_H) tests/test.h ctl/swisstable.h ctl/bits/prime.h \
                          tests/func/test_swisstable_security.c
	$(CC) $(CFLAGS) -DCTL_USET_SECURITY_COLLCOUNTING=$(word 1,$(subst c, ,$(subst tests/func/test_swiss_sec,,$@))) \
	  $(if $(filter %c,$@),-DCTL_USET_CACHED_HASH) tests/func/test_swisstable_security.c -o $@
tests/func/test_unordered_map: .cflags $(H) tests/test.h tests/func/strint.hh \
                          tests/func/test_unordered_map.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_stack:    .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/stack.h ctl/deque.h \
                          tests/func/test_stack.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_string:   .cflags $(COMMON_H) tests/test.h ctl/string.h ctl/vector.h \
                          tests/func/test_string.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_str_capacity: .cflags $(COMMON_H) tests/test.h ctl/string.h ctl/vector.h \
                          tests/func/test_str_capacity.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_vec_capacity: .cflags $(COMMON_H) tests/test.h ctl/vector.h \
                          tests/func/test_vec_capacity.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_vector:   .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/vector.h \
                          tests/func/test_vector.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_array:   .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/array.h \
                          tests/func/test_array.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_double_array:   .cflags $(COMMON_H) tests/test.h tests/func/digi.hh ctl/array.h \
                          tests/func/test_double_array.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_generic_iter: .cflags $(H) tests/test.h tests/func/test_generic_iter.h \
                          tests/func/test_generic_iter.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_generic_iter2: .cflags $(H) tests/test.h tests/func/test_generic_iter.h \
                          tests/func/test_generic_iter2.cc
	$(CXX) $(CXXFLAGS) -o $@ $@.cc
tests/func/test_u8string: tests/func/test_u8string.c .cflags $(H) tests/test.h
	$(CC) $(CFLAGS) $(U8STR_CFLAGS) -o $@ $@.c $(U8STR_LIBS)
tests/func/test_u8ident: tests/func/test_u8ident.c .cflags $(H) tests/test.h
	$(CC) $(CFLAGS) $(U8STR_CFLAGS) $(U8ID_CFLAGS) -o $@ $@.c $(U8ID_LIBS) $(U8STR_LIBS)
tests/func/%: tests/func/%.c .cflags $(H) tests/test.h
	$(CC) $(CFLAGS) -o $@ $@.c
tests/func/%: tests/func/%.cc .cflags $(H) tests/test.h
	$(CXX) $(CXXFLAGS) -o $@ $@.cc

asan:
	$(MAKE) SANITIZE=1
debug:
	$(MAKE) DEBUG=1
gcov: clean
	${MAKE} GCOV=1
# Line and function coverage of ctl/*.h by the tests/func tests, with gcov.
# Fails below COVERAGE_MIN percent of the lines.
COVERAGE_MIN ?= 0
COVERAGE_FLAGS ?=
coverage: clean
	$(MAKE) GCOV=1 check
	perl tests/coverage.pl --min=$(COVERAGE_MIN) $(COVERAGE_FLAGS)
stress:
	if test -n "$(CTL)"; then timeout 10m sh -c "while $(MAKE) -s SANITIZE=1 \
	        tests/func/test_$(CTL) && tests/func/test_$(CTL); do true; done"; \
	else timeout 20m sh -c "while $(MAKE) -s SANITIZE=1; do true; done"; fi

stress-long:
	if test -n "$(CTL)"; then timeout 20m sh -c "while $(MAKE) -s SANITIZE=1 LONG=1 \
                tests/func/test_$(CTL) && tests/func/test_$(CTL); do true; done"; \
	else timeout 30m sh -c "while $(MAKE) -s SANITIZE=1 LONG=1; do true; done"; fi

# no -std=gnu++NN extensions
.PHONY: test-c++ test-g++ test-clang++ test-icc test-pgc++
test-c++:
	for std in 26 23 20 17 14 11 03 98; do $(MAKE) CXX="c++ -std=c++$$std"; done
test-g++:
	for std in 26 23 20 17 14 11 03 98; do $(MAKE) CXX="g++ -std=c++$$std"; done
test-clang++:
	for std in 26 23 20 17 14 11 03 98; do $(MAKE) CXX="clang++ -std=c++$$std"; done
test-icc:
	for std in 17 14 11 0x; do $(MAKE) CXX="icc -static-intel -std=c++$$std"; done
test-pgc++:
	for std in 20 2a 17 14 11 03 98; do $(MAKE) CXX="pgc++ -std=c++$$std"; done

define expand
	@$(CC) $(CFLAGS) $(1).h -E $(2) | clang-format -style=webkit
endef

# the committed HEAD (see export-ignore in .gitattributes) plus the man pages
dist: man
	-rm docs/man/index.h.3
	-rm docs/man/memory.h.3
	-rm docs/man/numeric.h.3
	rm -rf ctl-${VERSION}
	git archive --prefix=ctl-${VERSION}/ HEAD | tar xf -
	mkdir -p ctl-${VERSION}/docs/man
	cp docs/man/*.3 ctl-${VERSION}/docs/man/
	tar cfz ctl-${VERSION}.tar.gz ctl-${VERSION}
	tar cfJ ctl-${VERSION}.tar.xz ctl-${VERSION}
	rm -rf ctl-${VERSION}

install: man
	-rm docs/man/index.h.3
	-rm docs/man/memory.h.3
	-rm docs/man/numeric.h.3
	mkdir -p $(DESTDIR)$(PREFIX)/include/ctl/bits
	cp ctl/*.h $(DESTDIR)$(PREFIX)/include/ctl/
	cp ctl/bits/*.h $(DESTDIR)$(PREFIX)/include/ctl/bits/
	mkdir -p $(DESTDIR)$(PREFIX)/share/man/man3
	-cp docs/man/* $(DESTDIR)$(PREFIX)/share/man/man3/ 2>/dev/null
	mkdir -p $(DESTDIR)$(PREFIX)/share/doc/ctl/images
	cp docs/*.md $(DESTDIR)$(PREFIX)/share/doc/ctl/
	cp docs/images/*.log.png $(DESTDIR)$(PREFIX)/share/doc/ctl/images/

# emacs flymake-mode
check-syntax:
	case "$(CHK_SOURCES)" in \
          ctl/bits/*.h) \
            nice $(CXX) $(CXXFLAGS) -O0 -c tests/func/test_vector ;; \
          ctl/*.h) \
            nice $(CXX) $(CXXFLAGS) -O0 -c tests/func/test_$(subst .h,.cc,$(subst ctl/,,${CHK_SOURCES})) ;; \
          *.c) \
            nice $(CC) $(CFLAGS) -O0 -c ${CHK_SOURCES} ;; \
          *.cc) \
            nice $(CXX) $(CXXFLAGS) -O0 -c ${CHK_SOURCES} ;; \
        esac

.PHONY: check-syntax

ALWAYS:
