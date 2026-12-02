#define TERNARY_LIBRARY_ONLY
#include "shifted-ternary-shards-large.cpp"
#include <random>

Residue two_power(Word exponent) {
    Residue result{1,0}, base{2,0};
    while (exponent) {
        if (exponent & 1) {
            result = multiply(result,base);
        }
        exponent >>= 1;
        base = multiply(base,base);
    }
    return result;
}

int main() {
    constexpr Word bound = 10000000000000000000ULL;
    Search search(bound);
    const Word period = 2*search.powers[38];
    std::mt19937_64 generator(130729);
    for (unsigned i = 0; i < 10004; ++i) {
        const Word boundary[] = {0, bound-period, bound-period+1, period-1};
        const Word r = i < 4 ? boundary[i] : generator()%period;
        std::cout << "case\t" << r << '\n';
        search.children(39,r,two_power(r),[](unsigned k, Word exponent, Residue value) {
            if (k != 40) {
                throw std::runtime_error("wrong terminal depth");
            }
            std::cout << "child\t" << exponent << '\t' << value.low << '\t' << value.high << '\n';
        });
    }
    const Word finalPeriod = 2*search.powers[39];
    const Residue increment = search.period_powers[40];
    if (increment.low != 1 || increment.high == 0) {
        throw std::runtime_error("unexpected final period power");
    }
    const Residue inverse{1,radix-increment.high};
    for (Word r : {Word{0}, bound-finalPeriod, bound-finalPeriod+1, finalPeriod-1}) {
        std::cout << "terminal\t" << r << '\t' << inverse.low << '\t' << inverse.high << '\n';
        search.descend(40,r,inverse);
    }

}
