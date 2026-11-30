#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;

unsigned power_mod(unsigned base, Word exponent, unsigned p) {
    unsigned value = 1;
    while (exponent != 0) {
        if (exponent % 2 == 1) {
            value = value * base % p;
        }
        base = base * base % p;
        exponent /= 2;
    }
    return value;
}

struct PrimeTest {
    unsigned prime;
    std::vector<std::uint8_t> square_allowed;
};

// Group the original sum by distance d = n+1-b. For a fixed n mod p the
// summand is periodic in d with period p(p-1). The affine shift gives the
// other p blocks from the first. The two evaluations are checked separately.
PrimeTest make_test(unsigned p) {
    const unsigned length = p * (p - 1);
    std::vector<unsigned> powers(length, 0);
    unsigned shift = 0;
    for (unsigned e = 0; e < p - 1; ++e) {
        const unsigned exponent = 2 * e * e % (p - 1);
        if (exponent == 0) {
            ++shift;
        }
        for (unsigned b = 1; b < p; ++b) {
            powers[(p - 1) * b + e] = power_mod(b, exponent, p);
        }
    }
    std::vector<unsigned> initial(length, 0);
    for (unsigned j = 0; j < p; ++j) {
        unsigned base_residue = j;
        unsigned exponent_residue = 1;
        unsigned partial = 0;
        for (unsigned d = 1; d <= length; ++d) {
            partial += powers[base_residue * (p - 1) + exponent_residue];
            partial %= p;
            // d = j (mod p) iff j+1-d = 1 (mod p).
            if (base_residue == 1 && d < length) {
                initial[d] = partial;
            }
            base_residue = base_residue == 0 ? p - 1 : base_residue - 1;
            exponent_residue = exponent_residue + 1 == p - 1 ? 0 : exponent_residue + 1;
        }
        if (partial != p - shift) {
            throw std::logic_error("block sum disagrees with affine shift");
        }
    }
    // Independently accumulate in increasing base order, now fixing n mod p-1.
    // This checks all first-block residues used by the lookup table.
    for (unsigned j = 0; j < p - 1; ++j) {
        unsigned base_residue = 1;
        unsigned exponent_residue = j;
        unsigned partial = 0;
        for (unsigned b = 1; b <= length; ++b) {
            partial += powers[base_residue * (p - 1) + exponent_residue];
            partial %= p;
            if (exponent_residue == 1 && b < length && partial != initial[b]) {
                throw std::logic_error("base-order and distance-order residues differ");
            }
            base_residue = base_residue + 1 == p ? 0 : base_residue + 1;
            exponent_residue = exponent_residue == 0 ? p - 2 : exponent_residue - 1;
        }
        if (partial != p - shift) {
            throw std::logic_error("base-order block sum disagrees with affine shift");
        }
    }
    std::vector<std::uint8_t> squares(p, 0);
    for (unsigned t = 0; t < p; ++t) {
        squares[t * t % p] = 1;
    }
    PrimeTest result{p, std::vector<std::uint8_t>(p * length, 0)};
    for (unsigned k = 0; k < p; ++k) {
        const unsigned offset = (p - k * shift % p) % p;
        for (unsigned r = 0; r < length; ++r) {
            result.square_allowed[k * length + r] = squares[(initial[r] + offset) % p];
        }
    }
    for (const Word n : {Word{2}, Word{19}, Word{105}, Word{113},
                         Word{length} - 1, Word{length} + 2, Word{p} * length + 43}) {
        // For the last case, evaluate its first two complete blocks and its
        // short remainder instead of iterating all p complete blocks.
        const Word checked = n >= Word{p} * length ? n % length + 2 * length : n;
        unsigned residue = 0;
        for (Word d = 1; d <= checked; ++d) {
            residue += power_mod((checked + 1 - d) % p, 2 * d * d, p);
            residue %= p;
        }
        const unsigned k = checked / length % p;
        const unsigned from_shift = (initial[checked % length] + p - k * shift % p) % p;
        if (from_shift != residue ||
            result.square_allowed[checked % result.square_allowed.size()] != squares[residue]) {
            throw std::logic_error("table disagrees with direct modular evaluation");
        }
    }
    return result;
}

bool passes(const PrimeTest& test, Word n) {
    return test.square_allowed[n % test.square_allowed.size()] != 0;
}

template<unsigned P>
bool passes_fixed(const PrimeTest& test, Word n) {
    return test.square_allowed[n % (P * P * (P - 1))] != 0;
}

int main(int argc, char** argv) {
    if (argc != 4) {
        std::cerr << "usage: square-wheel lower-inclusive upper-exclusive max-prime\n";
        return 2;
    }
    const Word first = std::stoull(argv[1]);
    const Word end = std::stoull(argv[2]);
    const unsigned cutoff = std::stoul(argv[3]);
    if (first < 2 || first >= end || end > 100'000'000'000'000ULL || cutoff < 37 || cutoff > 251) {
        return 2;
    }
    std::vector<PrimeTest> tests;
    for (unsigned p = 3; p <= cutoff; p += 2) {
        if (std::none_of(tests.begin(), tests.end(), [p](const PrimeTest& previous) {
                return p % previous.prime == 0;
            })) {
            tests.push_back(make_test(p));
        }
    }
    Word period = 32;
    std::vector<Word> offsets{0, 1, 7, 8, 10, 17, 26, 31};
    constexpr std::size_t wheel_tests = 4;  // 3, 5, 7, 11
    for (std::size_t i = 0; i < wheel_tests; ++i) {
        const auto& test = tests[i];
        const Word next_period = std::lcm(period, Word{test.square_allowed.size()});
        std::vector<Word> next_offsets;
        for (Word base = 0; base < next_period; base += period) {
            for (const Word offset : offsets) {
                if (passes(test, base + offset)) {
                    next_offsets.push_back(base + offset);
                }
            }
        }
        period = next_period;
        offsets = std::move(next_offsets);
        std::cout << "wheel\t" << test.prime << '\t' << period << '\t'
                  << offsets.size() << std::endl;
    }
    Word total_wheel = 0;
    Word total_37 = 0;
    Word total = 0;
    for (Word base = first - first % period; base < end; base += period) {
        const auto start = std::lower_bound(offsets.begin(), offsets.end(), first > base ? first - base : 0);
        const auto last = std::lower_bound(start, offsets.end(), end - base);
        total_wheel += last - start;
        for (auto it = start; it != last; ++it) {
            const Word n = base + *it;
            if (!passes_fixed<13>(tests[4], n) || !passes_fixed<17>(tests[5], n) ||
                !passes_fixed<19>(tests[6], n) || !passes_fixed<23>(tests[7], n) ||
                !passes_fixed<29>(tests[8], n) || !passes_fixed<31>(tests[9], n) ||
                !passes_fixed<37>(tests[10], n)) {
                continue;
            }
            ++total_37;
            if (std::all_of(tests.begin() + 11, tests.end(),
                            [n](const PrimeTest& test) { return passes(test, n); })) {
                ++total;
                std::cout << "survivor\t" << n << std::endl;
            }
        }
    }
    std::cout << "complete\t" << first << '\t' << end << '\t' << cutoff << '\t'
              << total_wheel << '\t' << total_37 << '\t' << total << std::endl;
}
