#include "../../test.h"

#define POD
#define T int
#include <ctl/btree_set.h>

#include <time.h>

static int compare(int* a, int* b) { return (*a > *b) - (*a < *b); }

int main(void)
{
    puts(__FILE__);
    srand(0xbeef);
    for(int run = 0; run < TEST_PERF_RUNS; run++)
    {
        btset_int c = btset_int_init(compare);
        int elems = TEST_PERF_CHUNKS * run;
        for(int elem = 0; elem < elems; elem++)
            btset_int_insert(&c, rand() % elems);
        volatile int found = 0;
        long t0 = TEST_TIME();
        for(int elem = 0; elem < elems; elem++)
        {
            btset_int_it it = btset_int_find(&c, rand() % elems);
            found = found + !btset_int_it_done(&it);
        }
        long t1 = TEST_TIME();
        printf("%10d %10ld\n", elems, t1 - t0);
        btset_int_free(&c);
    }
}
