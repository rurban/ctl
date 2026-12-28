#include "../../test.h"

#define POD
#define TK int
#define T int
#include <ctl/swisstable.h>

#include <time.h>

// linear probing needs a mixing hash: identity clusters dense keys
static size_t int_hash(int* a) { return (size_t)(unsigned)*a * 2654435761u; }
static int int_equal(int* a, int* b) { return *a == *b; }

int main(void)
{
    puts(__FILE__);
    srand(0xbeef);
    for(int run = 0; run < TEST_PERF_RUNS; run++)
    {
        swiss_int_int c = swiss_int_int_init(int_hash, int_equal);
        int elems = TEST_PERF_CHUNKS * run;
        for(int elem = 0; elem < elems; elem++)
            swiss_int_int_insert(&c, rand() % elems, elem);
        volatile int found = 0;
        long t0 = TEST_TIME();
        for(int elem = 0; elem < elems; elem++)
            found = found + (swiss_int_int_find(&c, rand() % elems) != NULL);
        long t1 = TEST_TIME();
        printf("%10d %10ld\n", elems, t1 - t0);
        swiss_int_int_free(&c);
    }
}
