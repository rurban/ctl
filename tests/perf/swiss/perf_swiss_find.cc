#include "../../test.h"

#include <unordered_map>
#include <time.h>

class int_hash { public:
    std::size_t operator()(const int& a) const { return (size_t)(unsigned)a * 2654435761u; }
};

int main(void)
{
    puts(__FILE__);
    srand(0xbeef);
    for(int run = 0; run < TEST_PERF_RUNS; run++)
    {
        std::unordered_map<int, int, int_hash> c;
        int elems = TEST_PERF_CHUNKS * run;
        for(int elem = 0; elem < elems; elem++)
            c.insert({rand() % elems, elem});
        volatile int found = 0;
        long t0 = TEST_TIME();
        for(int elem = 0; elem < elems; elem++)
            found = found + (c.find(rand() % elems) != c.end());
        long t1 = TEST_TIME();
        printf("%10d %10ld\n", elems, t1 - t0);
    }
}
