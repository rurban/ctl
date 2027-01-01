# nmake guard: \
# https://stackoverflow.com/questions/8270391/use-the-same-makefile-for-make-linux-and-nmake-windows \
.ifndef 0 # \
.else
# bmake starts here
PREFIX ?= /usr/local
CC ?= gcc
CXX ?= g++
VERSION!=(grep 'define CTL_VERSION_STRING' ctl/ctl.h | cut -f2 -d'"')
VERSION ?= 4.0

# probe for -std=c++26, 23, 20, 17 or 11
TRY_CXX20!=(${CXX} -std=c++26 -I. tests/func/test_deque.cc -o /dev/null && echo -std=c++20) || true
.if ${TRY_CXX20} != ""
CXX += -std=c++26
.else
TRY_CXX20!=(${CXX} -std=c++23 -I. tests/func/test_deque.cc -o /dev/null && echo -std=c++20) || true
.if ${TRY_CXX20} != ""
CXX += -std=c++23
.else
TRY_CXX20!=(${CXX} -std=c++20 -I. tests/func/test_deque.cc -o /dev/null && echo -std=c++20) || true
.if ${TRY_CXX20} != ""
CXX += -std=c++20
.else
TRY_CXX17!=(${CXX} -std=c++17 -I. tests/func/test_deque.cc -o /dev/null && echo -std=c++17) || true
. if ${TRY_CXX17} != ""
CXX += -std=c++17
. else
TRY_CXX11!=(${CXX} -std=c++11 -I. tests/func/test_deque.cc -o /dev/null && echo -std=c++11) || true
.  if ${TRY_CXX11} != ""
CXX += -std=c++11
.  endif
.  endif
.  endif
. endif
.endif
CC  += -std=c11

.SUFFIXES: .o .i .3 .cc .c .md
.PHONY: all man install clean doc images perf examples verify coverage gcov cppcheck asan \
        debug stress stress-long ALWAYS

#LONG ?= 0
#SANITIZE ?= 0
SRAND ?= 1

CFLAGS  = -I.
CFLAGS += -Wall -Wextra -Wpedantic -Wfatal-errors -Wshadow
CFLAGS += -g
# only targetting intel
CAN_MARCH_NATIVE!=(${CC} ${CFLAGS} -march=native -mtune=native tests/func/test_c11.c) || true
.if ${CAN_MARCH_NATIVE} != ""
CFLAGS += -march=native -mtune=native
.endif

.ifdef LONG
CFLAGS += -Werror
CFLAGS += -DLONG
.endif

.ifdef DEBUG
O0 = 1
CFLAGS += -DDEBUG
.endif

.ifdef SANITIZE
CFLAGS += -fsanitize=address,undefined -fno-omit-frame-pointer -DHAVE_ASAN
.endif

.ifdef GCOV
Og = 1
# keep the unused and the inlined functions, to count them. libstdc++ inline
# functions kept this way may reference symbols it does not export.
CFLAGS += -fprofile-arcs -ftest-coverage -fno-inline -fkeep-inline-functions \
          -Wl,--unresolved-symbols=ignore-in-object-files -lgcov
.endif

.ifdef Og
CFLAGS += -Og
.elifdef O0
CFLAGS += -O0
.elifdef O1
CFLAGS += -O1
.elifdef O2
CFLAGS += -O2
.elifdef O3
CFLAGS += -O3
.elifdef Ofast
CFLAGS += -Ofast
.elifdef Os
CFLAGS += -Os
.else
CFLAGS += -O3
.endif

.if ${SRAND} > 0
CFLAGS += -DSRAND
. ifdef SEED
CFLAGS += -DSEED=${SEED}
. endif
.else
. if defined(SEED) && ${SEED} != ""
CFLAGS += -DSRAND -DSEED=${SEED}
. endif
.endif

# bmake sys.mk already has CXXFLAGS ?= ${CFLAGS}; += would duplicate them
CXXFLAGS ?= ${CFLAGS}

H       != echo ctl/*.h ctl/bits/*.h
COMMON_H = ctl/ctl.h ctl/algorithm.h ${H:Mctl/bits/*}
# bmake has no wildcard/patsubst/subst: glob via !=, convert with modifiers
SRCS_C  != ls examples/*.c tests/func/*.c 2>/dev/null || true
SRCS_CC != ls examples/*.cc tests/func/*.cc 2>/dev/null || true
PERF_SRCS_C  != ls tests/perf/*/perf_*.c tests/perf/arr/gen_*.c 2>/dev/null || true
PERF_SRCS_CC != ls tests/perf/*/perf_*.cc tests/perf/arr/gen_*.cc 2>/dev/null || true
TESTS = \
	tests/func/test_vector \
	tests/func/test_string \
	tests/func/test_array \
	tests/func/test_deque \
	tests/func/test_list \
	tests/func/test_set \
	tests/func/test_unordered_set \
	tests/func/test_priority_queue \
	tests/func/test_queue \
	tests/func/test_stack \
	tests/func/test_unordered_set_power2 \
	tests/func/test_unordered_set_cached \
	tests/func/test_unordered_set_sleep \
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
.ifndef U8STR_BACKEND
U8STR_BACKEND != { printf '\043include <uninorm.h>\n' | ${CC} -E -x c - >/dev/null 2>&1 && echo unistring; } || \
  { pkg-config --atleast-version=0.7 libu8ident 2>/dev/null && echo u8ident; } || true
.endif
.if ${U8STR_BACKEND} == "u8ident"
U8STR_CFLAGS != pkg-config --cflags libu8ident
U8STR_CFLAGS += -DCTL_U8STR_LIBU8IDENT
U8STR_LIBS != pkg-config --libs libu8ident
.elif ${U8STR_BACKEND} == "unistring"
U8STR_CFLAGS = -DCTL_U8STR_UNISTRING
U8STR_LIBS = -lunistring
.endif
.if ${U8STR_BACKEND} != ""
TESTS += tests/func/test_u8string
.endif
tests/func/test_u8string: tests/func/test_u8string.c .cflags ${H} tests/test.h
	${CC} ${CFLAGS} ${U8STR_CFLAGS} -o $@ $@.c ${U8STR_LIBS}

# u8ident.h needs libu8ident >= 0.7, or with U8ID_BACKEND=u8ident_c its
# libu8ident_c, which only has NFC, not enough for u8string.h: with
# libunistring only.
.ifndef U8ID_BACKEND
U8ID_BACKEND != { pkg-config --atleast-version=0.7 libu8ident 2>/dev/null && echo u8ident; } || true
.endif
U8ID_LIBS =
.if ${U8ID_BACKEND} == "u8ident" && ${U8STR_BACKEND} != ""
U8ID_CFLAGS != pkg-config --cflags libu8ident
U8ID_LIBS != pkg-config --libs libu8ident
.elif ${U8ID_BACKEND} == "u8ident_c" && ${U8STR_BACKEND} == "unistring"
U8ID_CFLAGS != pkg-config --cflags libu8ident_c
U8ID_CFLAGS += -DCTL_U8ID_LIBU8IDENT_C
U8ID_LIBS != pkg-config --libs libu8ident_c
.endif
.if ${U8ID_LIBS} != ""
TESTS += tests/func/test_u8ident
tests/func/test_u8ident: tests/func/test_u8ident.c .cflags ${H} tests/test.h
	${CC} ${CFLAGS} ${U8STR_CFLAGS} ${U8ID_CFLAGS} -o $@ $@.c ${U8ID_LIBS} ${U8STR_LIBS}
.endif

EXAMPLES = \
	examples/astar \
	examples/postfix \
	examples/json \
	examples/snow \
	examples/6502

# was GNU ${foreach bin,${TESTS},./${bin} &&}
check: ${TESTS} docs/index.md
.for t in ${TESTS}
	./${t}
.endfor
	@${CC} --version | head -n2
	@echo ${CC} ${CFLAGS}
	@${CXX} --version | head -n2
	@echo ${CXX} ${CXXFLAGS}

all: check perf examples api.lst compile_commands.json #verify

api.lst: $(H) makefile
	perl -lne'/^static.*JOIN\(A, (\w+)\)(.+\))$$/ && print "$$ARGV: $$1 $$2"' ctl/*.h > $@
.cflags: ALWAYS
	@echo "$(CC);$(CXX) $(CFLAGS)" >$@.tmp; cmp $@.tmp $@ >/dev/null || mv $@.tmp $@
images:
	./gen_images.sh

PERFS_C  = ${PERF_SRCS_C:R} tests/perf/perf_compile_c11 \
           tests/perf/perf_compile_c11_algorithm
PERFS_CC = ${PERF_SRCS_CC:R} tests/perf/perf_compile_cc \
           tests/perf/perf_compile_cc_algorithm

perf: ${PERFS_C} ${PERFS_CC} tests/perf/arr/perf_arr_generate

tests/perf/arr/perf_arr_generate: tests/perf/arr/perf_arr_generate.c
	$(CC) $(CFLAGS) -o $@ $@.c
	tests/perf/arr/perf_arr_generate
tests/perf/perf_compile_c11_algorithm: ${H} tests/perf/perf_compile_c11.c
	${CC} ${CFLAGS} -DALGORITHM -o $@ tests/perf/perf_compile_c11.c
tests/perf/perf_compile_cc_algorithm: tests/perf/perf_compile_cc.cc
	${CXX} ${CXXFLAGS} -DALGORITHM -o $@ tests/perf/perf_compile_cc.cc

# perf binaries are built by the .c/.cc suffix rules
${PERFS_C} ${PERFS_CC}: .cflags ${COMMON_H}
.for d h in lst list set set deq deque pqu priority_queue vec vector \
            uset unordered_set btset btree_set swiss swisstable str string
${PERFS_C:Mtests/perf/${d}/*} ${PERFS_CC:Mtests/perf/${d}/*}: ctl/${h}.h
.endfor
${PERFS_C:Mtests/perf/str/*} ${PERFS_CC:Mtests/perf/str/*}: ctl/vector.h

examples: ${EXAMPLES}

# bmake has no wildcard/patsubst: glob via !=, skip the same pages as GNUmakefile
MANSRCS != ls docs/*.md
MANSRCS := ${MANSRCS:Ndocs/index.md:Ndocs/memory.md:Ndocs/numeric.md:Ndocs/ctl.md}
MANPAGES = ${MANSRCS:S,^docs/,docs/man/,:S,.md$,.h.3,}

man: docs/man/ctl.h.3 ${MANPAGES}

README.md: ${SRCS_CC:Mtests/func/test_*}
	./update-grid.pl

docs/index.md : README.md
	./update-index.pl

RONN_ARGS=--manual "CTL Manual $(VERSION)" --organization=rurban/ctl
# man pages are best-effort: a broken/missing ronn (e.g. #24) must not
# block `make install` from installing the headers.
.for md in docs/ctl.md ${MANSRCS}
${md:S,^docs/,docs/man/,:S,.md$,.h.3,}: ${md}
	@mkdir -p docs/man
	-ronn ${RONN_ARGS} < ${md} > ${.TARGET}
.endfor

clean:
	@rm -f .cflags .cflags.tmp
	@rm -f *.gcov *.gcda *.gcno tests/*/*.gcda tests/*/*.gcno tests/perf/*/*.gcda tests/perf/*/*.gcno examples/*.gcda examples/*.gcno
	@rm -f ${TESTS}
	@rm -f ${EXAMPLES}
	@rm -f ${PERFS_C} ${PERFS_CC} ${VERIFIY}
	@rm -f tests/perf/arr/perf_arr_generate tests/perf/arr/gen_arr*
	@rm -f tests/perf/*.log
	@rm -f docs/man/ctl.h.3 ${MANPAGES}
	@if test -d docs/man; then rmdir docs/man; fi

help:
	@echo " make targets for the ctl, a header-only library for C"
	@echo " "
	@echo " all, check: run all tests"
	@echo " images:     generate the performance graphs"
	@echo " perf:       compile the performance binaries seperately"
	@echo " examples:   compile the examples"
	@echo " man:        create the manpages in docs/man"
	@echo " install:    copy to ${DESTDIR)${PREFIX)/include/ctl"
	@echo "                     ${DESTDIR)${PREFIX)/share/man/man3"
	@echo "                     ${DESTDIR)${PREFIX)/share/doc/ctl"
	@echo " clean:      the tests, perf, examples and manpages"
	@echo " <file>.i:   expand the file with -DT=int for debugging"

.h.i:
	@${CC} ${CFLAGS} -DT=int $< -E | clang-format -style=webkit
.c.i:
	@${CC} ${CFLAGS} -DT=int $< -E | clang-format -style=webkit
.cc.i:
	@${CXX} ${CFLAGS} -DT=int $< -P -E | clang-format -style=webkit
ctl/unordered_map.i ctl/map.i:
	@${CXX} ${CFLAGS} $< -DT=strint -P -E | clang-format -style=webkit

# only dependencies: built by the .c/.cc suffix rules or explicit rules above
${SRCS_C:R} ${SRCS_CC:R}: .cflags ${H}

VERIFY != echo tests/verify/*.c | sed 's/\.c//g'

ESBMC ?= esbmc
VERIFY_UNWIND ?= 6
VERIFY_TIMEOUT ?= 120
# tests known to need more than VERIFY_TIMEOUT per checker run
VERIFY_TIMEOUT_SLOW ?= 600
VERIFY_TIMEOUT_uset-1 = ${VERIFY_TIMEOUT_SLOW}
VERIFY_TIMEOUT_umap-1 = ${VERIFY_TIMEOUT_SLOW}
VERIFY_TIMEOUT_btst-1 = ${VERIFY_TIMEOUT_SLOW}
VERIFY_TIMEOUT_ivec-cov4 = ${VERIFY_TIMEOUT_SLOW}
VERIFY_TIMEOUT_btst-cov6 = ${VERIFY_TIMEOUT_SLOW}
VERIFY_TIMEOUT_u8id-append = ${VERIFY_TIMEOUT_SLOW}
VERIFY_TIMEOUT_u8id-append-bad = ${VERIFY_TIMEOUT_SLOW}
VERIFY_TIMEOUT_u8id-append4 = ${VERIFY_TIMEOUT_SLOW}
.for s in btst-iter btst-iter-prev btst-iter-pos btst-iter-adv btst-iter-dist \
  btst-iter-range btst-iter-range2
VERIFY_TIMEOUT_${s} = ${VERIFY_TIMEOUT_SLOW}
.endfor
# sorting 3 values recurses at most 3 deep: unwind 4 is complete (checked
# with unwinding assertions), the default 6 does not finish in 20 minutes
VERIFY_UNWIND_vec-sort = 4
ESBMC_CHECKS = --force-malloc-success --force-realloc-success \
  --memory-leak-check --overflow-check --no-unwinding-assertions \
  --smt-during-symex --smt-symex-guard

# see GNUmakefile: native run, then esbmc (with a solver), else cbmc
.for srcv in ${VERIFY}
${srcv} : ${srcv}.c tests/verify/verify.h .cflags ${H}
	${CC} ${CFLAGS} -o $@ $@.c && ./$@
	if ${ESBMC} --list-solvers 2>&1 | grep -qE 'z3|boolector|bitwuzla|cvc5'; then \
	  timeout ${VERIFY_TIMEOUT_${srcv:T}:U${VERIFY_TIMEOUT}} ${ESBMC} ${ESBMC_CHECKS} \
	    --unwind ${VERIFY_UNWIND_${srcv:T}:U${VERIFY_UNWIND}} \
	    --quiet -I. -DVERIFY_NONDET $@.c; \
	elif command -v cbmc >/dev/null 2>&1; then \
	  timeout ${VERIFY_TIMEOUT_${srcv:T}:U${VERIFY_TIMEOUT}} cbmc \
	    --unwind ${VERIFY_UNWIND_${srcv:T}:U${VERIFY_UNWIND}} \
	    --compact-trace -I. -DVERIFY_NONDET $@.c; \
	fi
.endfor

verify: ${VERIFY}

# fails below VERIFY_COVERAGE_MIN percent of the public methods verified
VERIFY_COVERAGE_MIN ?= 98
# cases that time out even with VERIFY_TIMEOUT_SLOW: not counted as verified
VERIFY_TIMEDOUT =
verify-coverage: api.lst
	perl tests/verify/coverage.pl --min=${VERIFY_COVERAGE_MIN} --exclude="${VERIFY_TIMEDOUT}"

# libFuzzer harnesses, see GNUmakefile
FUZZ != echo tests/fuzz/fuzz_*.cc | sed 's/\.cc//g'
FUZZ_CXX ?= clang++
FUZZ_TIME ?= 60
FUZZ_FLAGS = -std=c++20 -g -O1 -fno-omit-frame-pointer -fsanitize=fuzzer,address,undefined \
  -fno-sanitize-recover=undefined -I. -Itests/fuzz
FUZZ_H != echo tests/fuzz/*.h tests/fuzz/*.hh
.if ${U8ID_LIBS} == ""
FUZZ := ${FUZZ:Ntests/fuzz/fuzz_u8ident}
.endif

fuzz_u8string_CFLAGS = ${U8STR_CFLAGS}
fuzz_u8string_LIBS = ${U8STR_LIBS}
fuzz_u8ident_CFLAGS = ${U8STR_CFLAGS} ${U8ID_CFLAGS}
fuzz_u8ident_LIBS = ${U8ID_LIBS} ${U8STR_LIBS}
.for srcf in ${FUZZ}
${srcf} : ${srcf}.cc ${FUZZ_H} ${H}
	${FUZZ_CXX} ${FUZZ_FLAGS} ${${srcf:T}_CFLAGS} $@.cc -o $@ ${${srcf:T}_LIBS}
.endfor

fuzz-regress: ${FUZZ}
	@fail=0; for r in tests/fuzz/regress/*; do n=$${r##*/}; n=$${n%-*}; \
	  ./tests/fuzz/fuzz_$$n $$r > /dev/null 2>&1 || { fail=1; echo "$$r: FAILED"; }; done; \
	  test $$fail = 0 && echo "fuzz-regress: all passed"; exit $$fail

fuzz-build: ${FUZZ}
fuzz: ${FUZZ}
	@fail=0; for f in ${FUZZ}; do n=$${f#tests/fuzz/}; mkdir -p tests/fuzz/corpus/$$n; \
	  if ./$$f -max_total_time=${FUZZ_TIME} -print_final_stats=1 \
	      -artifact_prefix=tests/fuzz/$$n- tests/fuzz/corpus/$$n > tests/fuzz/$$n.log 2>&1; \
	  then echo "$$n: ok $$(grep -E "DONE" tests/fuzz/$$n.log | tail -1)"; \
	  else fail=1; echo "$$n: FAILED, see tests/fuzz/$$n.log and tests/fuzz/$$n-*"; fi; \
	done; exit $$fail

cppcheck:
	cppcheck -j4 -I. --check-level=exhaustive tests/func/

#tests/func/%: tests/func/%.cc .cflags ${H}
#	${CXX} ${CXXFLAGS} -o $@ $@.cc
#tests/func/test_integral_c11: .cflags ${H} tests/func/test_integral_c11.c
#	${CC} ${CFLAGS} -o $@ $@.c
#tests/func/test_integral: .cflags ${H} tests/func/test_integral.cc
#	${CXX} ${CXXFLAGS} -o $@ $@.cc
#tests/func/test_container_composing: .cflags ${H} \
#                          tests/func/test_container_composing.cc
#	${CXX} ${CXXFLAGS} -o $@ $@.cc
#tests/func/test_generic_iter: .cflags ${H} \
#                          tests/func/test_generic_iter.cc
#	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_deque:    .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/deque.h \
                          tests/func/test_deque.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_list:     .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/list.h \
                          tests/func/test_list.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_forward_list: .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/forward_list.h \
                          tests/func/test_forward_list.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_priority_queue: .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/priority_queue.h ctl/vector.h \
                          tests/func/test_priority_queue.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_queue:    .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/queue.h ctl/deque.h \
                          tests/func/test_queue.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_set:      .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/set.h \
                          tests/func/test_set.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_map:      .cflags ${COMMON_H} tests/test.h tests/func/strint.hh ctl/map.h ctl/set.h \
                          tests/func/test_map.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_unordered_set: .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/unordered_set.h \
                          tests/func/test_unordered_set.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_unordered_set_power2: .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/unordered_set.h \
                          tests/func/test_unordered_set.cc
	${CXX} ${CXXFLAGS} -DCTL_USET_GROWTH_POWER2 tests/func/test_unordered_set.cc -o $@
tests/func/test_unordered_set_cached: .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/unordered_set.h \
                          tests/func/test_unordered_set.cc
	${CXX} ${CXXFLAGS} -DCTL_USET_CACHED_HASH tests/func/test_unordered_set.cc -o $@
tests/func/test_unordered_set_sleep: .cflags ${COMMON_H} tests/test.h ctl/unordered_set.h \
                          tests/func/test_unordered_set_sleep.c
	${CC} ${CFLAGS} -O3 -finline tests/func/test_unordered_set_sleep.c -o $@
tests/func/test_unordered_map: .cflags ${COMMON_H} tests/test.h tests/func/strint.hh ctl/unordered_map.h ctl/unordered_set.h \
                          tests/func/test_unordered_map.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_stack:    .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/stack.h ctl/deque.h \
                          tests/func/test_stack.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_string:   .cflags ${COMMON_H} tests/test.h ctl/string.h ctl/vector.h \
                          tests/func/test_string.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_str_capacity: .cflags ${COMMON_H} tests/test.h ctl/string.h ctl/vector.h \
                          tests/func/test_str_capacity.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_vec_capacity: .cflags ${COMMON_H} tests/test.h ctl/vector.h \
                          tests/func/test_vec_capacity.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_vector:   .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/vector.h \
                          tests/func/test_vector.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_array:   .cflags ${COMMON_H} tests/test.h tests/func/digi.hh ctl/array.h \
                          tests/func/test_array.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_double_array:   .cflags ${COMMON_H} tests/test.h ctl/array.h \
                          tests/func/test_double_array.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_int_vector: .cflags ${COMMON_H} tests/test.h ctl/vector.h \
                          tests/func/test_int_vector.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc
tests/func/test_numeric: .cflags ${COMMON_H} tests/test.h ctl/vector.h ctl/list.h ctl/numeric.h \
                          tests/func/test_numeric.cc
	${CXX} ${CXXFLAGS} -o $@ $@.cc

compile_commands.json : $(H) makefile
	-$(MAKE) clean
	bear -- $(MAKE)

asan:
	$(MAKE) SANITIZE=1
gcov: clean
	${MAKE} GCOV=1
# Line and function coverage of ctl/*.h by the tests/func tests, with gcov.
# Fails below COVERAGE_MIN percent of the lines.
COVERAGE_MIN ?= 0
coverage: clean
	${MAKE} GCOV=1 check
	perl tests/coverage.pl --min=${COVERAGE_MIN}
debug:
	$(MAKE) DEBUG=1
stress:
	if test -n "$(CTL)"; then timeout 10m sh -c "while $(MAKE) -s SANITIZE=1 \
	        tests/func/test_$(CTL) && tests/func/test_$(CTL); do true; done"; \
	else timeout 20m sh -c "while $(MAKE) -s SANITIZE=1; do true; done"; fi

stress-long:
	if test -n "$(CTL)"; then timeout 20m sh -c "while $(MAKE) -s SANITIZE=1 LONG=1 \
                tests/func/test_$(CTL) && tests/func/test_$(CTL); do true; done"; \
	else timeout 30m sh -c "while $(MAKE) -s SANITIZE=1 LONG=1; do true; done"; fi

.PHONY: test-c++ test-g++ test-clang++ test-icc test-pgc++
test-c++:
	for std in 20 2a 17 14 11 03 98; do $(MAKE) CXX="c++ -std=c++$$std"; done
test-g++:
	for std in 20 2a 17 14 11 03 98; do $(MAKE) CXX="g++ -std=c++$$std"; done
test-clang++:
	for std in 20 2a 17 14 11 03 98; do $(MAKE) CXX="clang++ -std=c++$$std"; done
test-icc:
	for std in 17 14 11 0x; do $(MAKE) CXX="icc -static-intel -std=c++$$std"; done
test-pgc++:
	for std in 20 2a 17 14 11 03 98; do $(MAKE) CXX="pgc++ -std=c++$$std"; done

# the committed HEAD (see export-ignore in .gitattributes) plus the man pages
dist: man
	rm -f docs/man/index.h.3 docs/man/memory.h.3 docs/man/numeric.h.3
	rm -rf ctl-${VERSION}
	git archive --prefix=ctl-${VERSION}/ HEAD | tar xf -
	mkdir -p ctl-${VERSION}/docs/man
	cp docs/man/*.3 ctl-${VERSION}/docs/man/
	tar cfz ctl-${VERSION}.tar.gz ctl-${VERSION}
	tar cfJ ctl-${VERSION}.tar.xz ctl-${VERSION}
	rm -rf ctl-${VERSION}

install: man
	rm -f docs/man/index.h.3 docs/man/memory.h.3 docs/man/numeric.h.3
	mkdir -p $(DESTDIR)$(PREFIX)/include/ctl/bits
	cp ctl/*.h $(DESTDIR)$(PREFIX)/include/ctl/
	cp ctl/bits/*.h $(DESTDIR)$(PREFIX)/include/ctl/bits/
	mkdir -p ${DESTDIR)${PREFIX)/share/man/man3
	cp docs/man/* ${DESTDIR)${PREFIX)/share/man/man3/
	mkdir -p ${DESTDIR)${PREFIX)/share/doc/ctl/images
	cp docs/*.md ${DESTDIR)${PREFIX)/share/doc/ctl/
	cp docs/images/*.log.png ${DESTDIR)${PREFIX)/share/doc/ctl/images/

ALWAYS:

# \
.endif
