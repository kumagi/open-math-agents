// Exact finite verification of the prime-indexed shift conjecture A238585(iii).
#include <cstdint>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

int main(int argc, char **argv) {
    if (argc != 3) {
        std::cerr << "usage: scan <last index> <upper bound for its prime>\n";
        return 2;
    }
    const std::uint64_t last_index = std::stoull(argv[1]);
    const std::uint64_t prime_bound = std::stoull(argv[2]);
    if (last_index < 4 || prime_bound < last_index ||
        prime_bound > std::numeric_limits<std::uint32_t>::max() / 2) {
        std::cerr << "unsupported index or bound\n";
        return 2;
    }

    const std::uint64_t limit = 2 * prime_bound;
    std::vector<bool> composite(limit / 2 + 1);
    composite[0] = true;
    for (std::uint64_t p = 3; p * p <= limit; p += 2) {
        if (composite[p / 2]) continue;
        for (std::uint64_t multiple = p * p; multiple <= limit; multiple += 2 * p) {
            composite[multiple / 2] = true;
        }
    }
    const auto is_prime = [&](std::uint64_t n) {
        return n == 2 || (n % 2 == 1 && !composite[n / 2]);
    };

    std::vector<std::uint32_t> primes;
    primes.reserve(last_index);
    primes.push_back(2);
    for (std::uint64_t q = 3; q <= prime_bound && primes.size() < last_index; q += 2) {
        if (is_prime(q)) primes.push_back(static_cast<std::uint32_t>(q));
    }
    if (primes.size() < last_index) {
        std::cerr << "upper bound contains only " << primes.size() << " primes\n";
        return 2;
    }

    std::uint32_t record = 0;
    std::uint64_t tested = 0;
    std::cout << "kind\tn\tprime(n)\tp\tprime(p)\tprime(p)+prime(n)+1\n";
    for (std::uint64_t n = 4; n <= last_index; ++n) {
        const std::uint64_t q = primes[n - 1];
        std::uint32_t witness = 0;
        for (const auto p : primes) {
            if (p >= n) break;
            const std::uint64_t r = primes[p - 1];
            // Here r < q, so q + r + 1 <= 2q <= limit.
            ++tested;
            if (is_prime(q + r + 1)) {
                witness = p;
                if (record < p) {
                    record = p;
                    std::cout << "record\t" << n << '\t' << q << '\t' << p
                              << '\t' << r << '\t' << q + r + 1 << '\n';
                }
                break;
            }
        }
        if (witness == 0) {
            std::cout << "counterexample\t" << n << '\t' << q << '\n';
            return 1;
        }
    }

    std::cout << "verified\t" << last_index << '\t' << primes.back()
              << "\nindices_checked\t" << last_index - 3
              << "\nshifts_tested\t" << tested << '\n';
}
