#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>

using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr unsigned split = 36;
constexpr Word radix = 150094635296999121ULL; // 3^36

struct Residue {
    Word low;
    Word high;
};

Residue multiply(Residue a, Residue b) {
    const Wide main = static_cast<Wide>(a.low)*b.low;
    const Wide crossing = main/radix + static_cast<Wide>(a.low)*b.high
        + static_cast<Wide>(a.high)*b.low;
    return {static_cast<Word>(main % radix), static_cast<Word>(crossing % radix)};
}

bool has_two(Word digits) {
    for (; digits; digits /= 3) {
        if (digits % 3 == 2) {
            return true;
        }
    }
    return false;
}

struct Search {
    Word limit;
    std::array<Word, split+1> powers{};
    std::array<Residue, split> period_powers{};
    std::array<Residue, split> period_squares{};
    std::array<Word, split> visited{};
    Word survivors = 0;

    explicit Search(Word bound) : limit(bound) {
        powers[0] = 1;
        for (unsigned k = 1; k <= split; ++k) {
            powers[k] = 3*powers[k-1];
        }
        if (powers[split] != radix) {
            throw std::runtime_error("unexpected radix");
        }
        period_powers[1] = {4,0};
        for (unsigned k = 1; k < split; ++k) {
            if (period_powers[k].low % powers[k+1] != 1+powers[k]) {
                throw std::runtime_error("unexpected period increment");
            }
            period_squares[k] = multiply(period_powers[k], period_powers[k]);
            if (k+1 < split) {
                period_powers[k+1] = multiply(period_squares[k], period_powers[k]);
            }
        }
    }

    void descend(unsigned k, Word r, Residue value) {
        ++visited[k];
        const Word period = 2*powers[k-1];
        if (period > limit) {
            if (!has_two((value.low-1)/powers[k]) && !has_two(value.high)) {
                std::cout << "survivor\t" << r << '\t' << value.low-1 << '\t' << value.high << '\n';
                ++survivors;
            }
            return;
        }
        if (k+1 >= split) {
            throw std::runtime_error("exponent period exceeds supported depth");
        }
        const Word current = ((value.low-1)/powers[k])%3;
        const Word slope = value.low%3;
        if (current != 2) {
            descend(k+1, r, value);
        }
        if (r+period <= limit && (current+slope)%3 != 2) {
            descend(k+1, r+period, multiply(value, period_powers[k]));
        }
        if (r+2*period <= limit && (current+2*slope)%3 != 2) {
            descend(k+1, r+2*period, multiply(value, period_squares[k]));
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2) {
        return 2;
    }
    const auto limit = std::stoull(argv[1]);
    if (limit == 0 || limit > 10000000000000000ULL) {
        return 2;
    }
    Search search(limit);
    search.descend(1, 0, {1,0});
    search.descend(1, 1, {2,0});
    for (unsigned k = 1; k < split; ++k) {
        if (search.visited[k]) {
            std::cout << "nodes\t" << k << '\t' << search.visited[k] << '\n';
        }
    }
    std::cout << "complete\t" << limit << '\t' << 2*split << '\t' << search.survivors << '\n';
}
