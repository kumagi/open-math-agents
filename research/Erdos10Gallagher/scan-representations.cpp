#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Byte = std::uint8_t;
using Word = std::uint64_t;

std::vector<Byte> recurrence(const std::size_t limit) {
    std::vector<Byte> result(limit+1, 255);
    std::vector<bool> prime(limit+1, true);
    prime[0] = prime[1] = false;
    for (std::size_t p = 2; p <= limit/p; ++p) {
        if (prime[p]) {
            for (std::size_t j = p*p; j <= limit; j += p) {
                prime[j] = false;
            }
        }
    }
    for (std::size_t n = 2; n <= limit; ++n) {
        if (prime[n]) {
            result[n] = 0;
            continue;
        }
        unsigned best = 255;
        for (std::size_t power = 1; power <= n; power <<= 1) {
            best = std::min(best, 1u + result[n-power]);
            if (best == 1) {
                break;
            }
        }
        if (best == 255) {
            throw std::runtime_error("unreachable natural number >= 2");
        }
        result[n] = static_cast<Byte>(best);
    }
    return result;
}

void add_shift(std::vector<Word>& next, const std::vector<Word>& current, std::size_t amount) {
    const std::size_t offset = amount/64;
    const unsigned shift = amount%64;
    if (shift == 0) {
        for (std::size_t i = offset; i < next.size(); ++i) {
            next[i] |= current[i-offset];
        }
        return;
    }
    next[offset] |= current[0] << shift;
    for (std::size_t i = offset+1; i < next.size(); ++i) {
        next[i] |= (current[i-offset] << shift) | (current[i-offset-1] >> (64-shift));
    }
}

// Independently start with odd primes, then repeatedly dilate the bitset
// by all powers of two, recording the layer in which each bit first occurs.
std::vector<Byte> dilation(const std::size_t limit) {
    const std::size_t words = limit/64+1;
    std::vector<Word> current(words, 0xAAAAAAAAAAAAAAAAull);
    current[0] = (current[0] & ~2ull) | 4ull;
    for (std::size_t p = 3; p <= limit/p; p += 2) {
        if ((current[p/64] >> (p%64)) & 1ull) {
            for (std::size_t j = p*p; j <= limit; j += 2*p) {
                current[j/64] &= ~(1ull << (j%64));
            }
        }
    }
    const unsigned tail = limit%64;
    const Word final_mask = (~0ull) >> (63-tail);
    current.back() &= final_mask;
    std::vector<Byte> result(limit+1, 255);
    std::size_t reached = 0;
    for (std::size_t i = 0; i < words; ++i) {
        Word added = current[i];
        while (added) {
            const unsigned bit = static_cast<unsigned>(__builtin_ctzll(added));
            result[64*i+bit] = 0;
            ++reached;
            added &= added-1;
        }
    }
    for (unsigned k = 1; reached < limit-1; ++k) {
        auto next = current;
        for (std::size_t power = 1; power <= limit; power <<= 1) {
            add_shift(next, current, power);
        }
        next.back() &= final_mask;
        const auto before = reached;
        for (std::size_t i = 0; i < words; ++i) {
            Word added = next[i] & ~current[i];
            while (added) {
                const unsigned bit = static_cast<unsigned>(__builtin_ctzll(added));
                result[64*i+bit] = static_cast<Byte>(k);
                ++reached;
                added &= added-1;
            }
        }
        if (reached == before) {
            throw std::runtime_error("dilation ended before covering the interval");
        }
        current.swap(next);
    }
    return result;
}

int main(int argc, char** argv) {
    if (argc != 4) {
        return 2;
    }
    const auto limit = std::stoull(argv[1]);
    const std::string method = argv[2];
    if (limit < 2 || limit > 2000000000 || (method != "recurrence" && method != "dilation")) {
        return 2;
    }
    const auto values = method == "recurrence" ? recurrence(limit) : dilation(limit);
    std::ofstream output(argv[3], std::ios::binary);
    output.write(reinterpret_cast<const char*>(values.data()), static_cast<std::streamsize>(values.size()));
    return output ? 0 : 2;
}
