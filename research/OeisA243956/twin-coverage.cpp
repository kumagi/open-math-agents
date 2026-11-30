#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

namespace {

using Word = std::uint64_t;
using Bits = std::vector<Word>;
constexpr Word all_bits = ~Word{0};

bool test(const Bits& bits, std::size_t i) {
    return (bits[i / 64] >> (i % 64)) & 1;
}

bool small_prime(std::size_t n) {
    if (n < 2) {
        return false;
    }
    for (std::size_t d = 2; d <= n / d; ++d) {
        if (n % d == 0) {
            return false;
        }
    }
    return true;
}

void mark(std::vector<bool>& bad, std::size_t p, std::size_t residue, std::size_t first) {
    first += (residue + p - first % p) % p;
    for (; first < bad.size(); first += p) {
        bad[first] = true;
    }
}

Bits twin_bits(std::size_t n) {
    const std::size_t upper = 6 * n + 1;
    std::vector<bool> bad(n + 1);
    for (std::size_t p = 5; p <= upper / p; p += 2) {
        if (!small_prime(p)) {
            continue;
        }
        const auto inverse = p % 6 == 1 ? (5 * p + 1) / 6 : (p + 1) / 6;
        mark(bad, p, inverse, (p * p + 6) / 6);
        mark(bad, p, p - inverse, (p * p + 4) / 6);
    }
    Bits result(n / 64 + 1);
    for (std::size_t i = 1; i <= n; ++i) {
        if (!bad[i]) {
            result[i / 64] |= Word{1} << (i % 64);
        }
    }
    return result;
}

Word shifted_word(const Bits& bits, std::size_t word, std::size_t shift) {
    const auto source = word - shift / 64;
    const auto offset = shift % 64;
    Word result = bits[source] << offset;
    if (source && offset) {
        result |= bits[source - 1] >> (64 - offset);
    }
    return result;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        return 2;
    }
    const auto requested = std::stoull(argv[1]);
    constexpr std::size_t start = 702;
    if (requested < start || requested > (std::numeric_limits<std::size_t>::max()-1)/6) {
        return 2;
    }
    const auto limit = static_cast<std::size_t>(requested);
    const auto twin = twin_bits(limit);
    std::size_t pop = 0;
    for (Word word : twin) {
        pop += __builtin_popcountll(word);
    }
    std::cout << "setup\t" << limit << '\t' << pop << std::endl;
    Bits one(twin.size()), two(twin.size());
    const auto shift_limit = std::min<std::size_t>(20000, limit / 2);
    const Word end_mask = all_bits >> (63 - limit % 64);
    std::size_t remaining = limit - start + 1;
    std::size_t last_shift = 0;
    std::size_t shift_count = 0;

    for (std::size_t i = 1; i <= shift_limit && remaining; ++i) {
        if (!test(twin, i)) {
            continue;
        }
        last_shift = i;
        ++shift_count;
        const auto lo = std::max(start, 2 * i);
        for (std::size_t word = lo / 64; word < twin.size(); ++word) {
            auto candidates = shifted_word(twin, word, i);
            if (word == lo / 64) {
                candidates &= all_bits << (lo % 64);
            }
            if (word + 1 == twin.size()) {
                candidates &= end_mask;
            }
            const auto newly_two = one[word] & candidates & ~two[word];
            remaining -= __builtin_popcountll(newly_two);
            two[word] |= newly_two;
            one[word] |= candidates;
        }
    }
    std::cout << "shift_prefix\t" << last_shift << '\t' << shift_count << '\t'
              << remaining << std::endl;

    std::size_t failures = 0;
    if (remaining) {
        for (std::size_t n = start; n <= limit; ++n) {
            if (test(two, n)) {
                continue;
            }
            std::size_t count = test(one, n);
            for (std::size_t i = last_shift + 1; i <= n / 2 && count < 2; ++i) {
                if (test(twin, i) && test(twin, n - i)) {
                    ++count;
                }
            }
            if (count < 2) {
                ++failures;
                std::cout << "shortfall\t" << n << '\t' << count << '\n';
            }
        }
    }
    std::cout << "tail_with_fewer_than_two\t" << failures << '\n';
    for (std::size_t n = 1; n < start; ++n) {
        bool found = false;
        for (std::size_t i = 1; i <= n / 2 && !found; ++i) {
            found = test(twin, i) && test(twin, n - i);
        }
        if (!found) {
            std::cout << "exception\t" << n << '\n';
        }
    }
}
