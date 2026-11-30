#include <algorithm>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = unsigned long;
static_assert(sizeof(Word) >= 8, "64-bit unsigned long required");

struct Candidate {
    unsigned index;
    mpz_class value;
    bool resolved = false;
};

mpz_class sequence_term(unsigned n) {
    mpz_class result = 0;
    for (unsigned b = 1; b <= n; ++b) {
        const Word e = n - b + 1;
        mpz_class power, base = b;
        mpz_pow_ui(power.get_mpz_t(), base.get_mpz_t(), 2 * e * e);
        result += power;
    }
    return result;
}

std::vector<Word> base_primes(Word end) {
    Word root = 1;
    while (root + 1 <= end / (root + 1)) {
        ++root;
    }
    std::vector<bool> prime(root + 1, true);
    std::vector<Word> result;
    for (Word p = 2; p <= root; ++p) {
        if (!prime[p]) {
            continue;
        }
        result.push_back(p);
        if (p <= root / p) {
            for (Word n = p * p; n <= root; n += p) {
                prime[n] = false;
            }
        }
    }
    return result;
}

// The endpoints are odd and included. The odd multiples p, p+2p, ... are
// marked only from p*p onward, so the prime p itself survives.
std::vector<Word> segment_primes(Word low, Word high, const std::vector<Word>& base) {
    const Word count = (high - low) / 2 + 1;
    std::vector<unsigned char> prime(count, 1);
    for (Word p : base) {
        if (p == 2) {
            continue;
        }
        if (p > high / p) {
            break;
        }
        Word start = std::max(p * p, ((low + p - 1) / p) * p);
        if (start % 2 == 0) {
            start += p;
        }
        for (Word offset = (start - low) / 2; offset < count; offset += p) {
            prime[offset] = 0;
        }
    }
    std::vector<Word> result;
    for (Word offset = 0; offset < count; ++offset) {
        if (prime[offset]) {
            result.push_back(low + 2 * offset);
        }
    }
    return result;
}

mpz_class balanced_product(const std::vector<Word>& primes, size_t begin, size_t end) {
    if (end - begin <= 32) {
        mpz_class result = 1;
        for (size_t i = begin; i < end; ++i) {
            result *= primes[i];
        }
        return result;
    }
    const size_t middle = begin + (end - begin) / 2;
    mpz_class left = balanced_product(primes, begin, middle);
    left *= balanced_product(primes, middle, end);
    return left;
}

// Verify both the gcd and the original term before recording a factor.
void check_block(std::vector<Candidate>& candidates, const std::vector<Word>& primes) {
    if (primes.empty()) {
        return;
    }
    const mpz_class product = balanced_product(primes, 0, primes.size());
    for (auto& candidate : candidates) {
        if (candidate.resolved) {
            continue;
        }
        mpz_class common;
        mpz_gcd(common.get_mpz_t(), candidate.value.get_mpz_t(), product.get_mpz_t());
        if (common == 1) {
            continue;
        }
        for (Word p : primes) {
            if (candidate.value > p && mpz_divisible_ui_p(common.get_mpz_t(), p) &&
                mpz_divisible_ui_p(candidate.value.get_mpz_t(), p)) {
                std::cout << "factor\t" << candidate.index << '\t' << p << std::endl;
                candidate.resolved = true;
                break;
            }
        }
        if (!candidate.resolved && candidate.value != common) {
            throw std::runtime_error("GCD found without a divisor in the segment");
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "usage: scan-segmented lower-exclusive upper-inclusive index...\n";
        return 2;
    }
    const Word first = std::stoul(argv[1]);
    const Word last = std::stoul(argv[2]);
    if (last <= first || last > 1'000'000'000'000UL) {
        std::cerr << "invalid range\n";
        return 2;
    }
    std::vector<Candidate> candidates;
    for (int i = 3; i < argc; ++i) {
        const Word n = std::stoul(argv[i]);
        if (n < 3 || n > 10000) {
            std::cerr << "unsupported sequence index\n";
            return 2;
        }
        candidates.push_back({static_cast<unsigned>(n), sequence_term(n)});
        std::cout << "bits\t" << n << '\t'
                  << mpz_sizeinbase(candidates.back().value.get_mpz_t(), 2) << std::endl;
    }
    Word total = 0;
    if (first < 2 && last >= 2) {
        check_block(candidates, {2});
        ++total;
    }
    const auto base = base_primes(last);
    constexpr Word odd_slots = 1UL << 19;
    Word low = std::max(3UL, (first + 1) | 1UL);
    for (Word segment = 0; low <= last; ++segment) {
        Word high = std::min(last, low + 2 * (odd_slots - 1));
        if (high % 2 == 0) {
            --high;
        }
        const auto block = segment_primes(low, high, base);
        check_block(candidates, block);
        total += block.size();
        low = high + 2;
        if ((segment + 1) % 128 == 0) {
            std::cout << "progress\t" << high << '\t' << total << std::endl;
        }
    }
    std::cout << "complete\t" << first << '\t' << last << '\t' << total << std::endl;
}
