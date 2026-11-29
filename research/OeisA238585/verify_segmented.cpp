// Recheck the same finite range with a segmented sieve and no large prime list.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>

using Word = std::uint64_t;

bool trial_prime(Word value) {
    if (value < 2) return false;
    for (Word divisor = 2; divisor <= value / divisor; ++divisor) {
        if (value % divisor == 0) return false;
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc != 4) {
        std::cerr << "usage: verify_segmented <last index> <last prime> <witness bound>\n";
        return 2;
    }
    const Word last_index = std::stoull(argv[1]);
    const Word last_prime = std::stoull(argv[2]);
    const Word witness_bound = std::stoull(argv[3]);
    if (last_index < 4 || last_prime < 7 || last_prime % 2 == 0 ||
        last_prime > 1'000'000'000'000 ||
        witness_bound < 2 || witness_bound > 100000) {
        std::cerr << "unsupported index, prime, or witness bound\n";
        return 2;
    }

    // Build the indexed shifts by division, independently of either sieve.
    std::vector<std::pair<Word, Word>> candidates;
    Word index = 0;
    for (Word value = 2; index < witness_bound; ++value) {
        if (!trial_prime(value)) continue;
        ++index;
        if (trial_prime(index)) candidates.emplace_back(index, value + 1);
    }
    const Word max_shift = candidates.back().second;
    std::vector<Word> base_primes;
    for (Word candidate = 3; candidate * candidate <= last_prime + max_shift; candidate += 2) {
        if (trial_prime(candidate)) base_primes.push_back(candidate);
    }

    constexpr Word block_size = 1 << 20;
    Word n = 3; // 2, 3, and 5 are the primes below the first admissible q.
    Word record = 0;
    Word tested = 0;
    Word final_q = 0;
    std::cout << "kind\tn\tprime(n)\tp\tprime(p)\tprime(p)+prime(n)+1\n";
    for (Word lo = 7; lo <= last_prime; lo += 2 * block_size) {
        const Word hi = std::min(lo + 2 * (block_size - 1), last_prime);
        const Word extended = hi + max_shift;
        std::vector<unsigned char> composite((extended - lo) / 2 + 1);
        for (const Word divisor : base_primes) {
            if (divisor * divisor > extended) break;
            Word first = std::max(divisor * divisor, ((lo + divisor - 1) / divisor) * divisor);
            if (first % 2 == 0) first += divisor;
            for (Word value = first; value <= extended; value += 2 * divisor) {
                composite[(value - lo) / 2] = 1;
            }
        }
        for (Word q = lo; q <= hi; q += 2) {
            if (composite[(q - lo) / 2] != 0) continue;
            ++n;
            final_q = q;
            bool found = false;
            for (const auto &[p, shift] : candidates) {
                if (p >= n) break;
                ++tested;
                if (composite[(q + shift - lo) / 2] != 0) continue;
                found = true;
                if (p > record) {
                    record = p;
                    std::cout << "record\t" << n << '\t' << q << '\t' << p
                              << '\t' << shift - 1 << '\t' << q + shift << '\n';
                }
                break;
            }
            if (!found) {
                std::cerr << "no eligible witness through its bound at n=" << n << '\n';
                return 1;
            }
        }
    }
    if (n != last_index || final_q != last_prime) {
        std::cerr << "index or final prime disagrees with the expected value\n";
        return 1;
    }
    std::cout << "verified\t" << n << '\t' << final_q << "\nindices_checked\t" << n - 3
              << "\nshifts_tested\t" << tested << '\n';
}
