#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>

using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr unsigned digits = 40;

struct Search {
    Word limit;
    std::array<Word, digits+1> powers{};
    std::array<Word, digits+1> period_powers{};
    std::array<Word, digits+1> period_squares{};
    std::array<Word, digits+1> visited{};
    Word survivors = 0;

    Word multiply(Word a, Word b) const {
        return static_cast<Word>(static_cast<Wide>(a)*b % powers[digits]);
    }

    explicit Search(Word bound) : limit(bound) {
        powers[0] = 1;
        for (unsigned k = 1; k <= digits; ++k) {
            powers[k] = 3*powers[k-1];
        }
        period_powers[1] = 4;
        for (unsigned k = 1; k <= digits; ++k) {
            period_squares[k] = multiply(period_powers[k], period_powers[k]);
            if (period_powers[k] % powers[k] != 1 ||
                (k < digits && period_powers[k] % powers[k+1] == 1)) {
                throw std::runtime_error("period check failed");
            }
            if (k < digits) {
                period_powers[k+1] = multiply(period_squares[k], period_powers[k]);
            }
        }
    }

    // At level k, r is the least residue of its exponent modulo 2*3^(k-1).
    // Its lower k digits are admitted, and value records 2^r modulo 3^40.
    void descend(unsigned k, Word r, Word value) {
        ++visited[k];
        const Word period = 2*powers[k-1];
        if (period > limit || k == digits) {
            for (Word higher = (value-1)/powers[k]; higher; higher /= 3) {
                if (higher % 3 == 2) {
                    return;
                }
            }
            std::cout << "survivor\t" << r << '\t' << value-1 << '\n';
            ++survivors;
            return;
        }
        const std::array<Word,3> additions = {value, multiply(value, period_powers[k]),
            multiply(value, period_squares[k])};
        for (unsigned j = 0; j < additions.size(); ++j) {
            const Word candidate = r+j*period;
            if (candidate > limit) {
                break;
            }
            const Word child_value = additions[j];
            if (((child_value-1)/powers[k]) % 3 != 2) {
                descend(k+1, candidate, child_value);
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 2) {
        return 2;
    }
    const auto limit = std::stoull(argv[1]);
    if (limit == 0 || limit > 100000000000000ULL) {
        return 2;
    }
    Search search(limit);
    search.descend(1, 0, 1);
    search.descend(1, 1, 2);
    for (unsigned k = 1; k <= digits; ++k) {
        if (search.visited[k]) {
            std::cout << "nodes\t" << k << '\t' << search.visited[k] << '\n';
        }
    }
    std::cout << "complete\t" << limit << '\t' << digits << '\t' << search.survivors << '\n';
}
