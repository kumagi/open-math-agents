#include <algorithm>
#include <gmpxx.h>
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    const unsigned limit = argc > 1 ? std::stoul(argv[1]) : 400;
    const unsigned bound = argc > 2 ? std::stoul(argv[2]) : 1'000'000;
    std::vector<bool> prime(bound + 1, true);
    std::vector<unsigned> primes;
    mpz_class primorial = 1;
    for (unsigned p = 2; p <= bound; ++p) {
        if (!prime[p]) continue;
        if (p <= bound / p)
            for (unsigned q = p * p; q <= bound; q += p) prime[q] = false;
        primes.push_back(p);
    }
    // Build the primorial in blocks so each prime is multiplied into a small operand.
    for (size_t start = 0; start < primes.size(); start += 512) {
        mpz_class block = 1;
        for (size_t k = start; k < std::min(start + 512, primes.size()); ++k) block *= primes[k];
        primorial *= block;
    }
    for (unsigned n = 3; n <= limit; ++n) {
        mpz_class a = 0;
        for (unsigned b = 1; b <= n; ++b) {
            const unsigned e = n - b + 1;
            mpz_class term, base = b;
            mpz_pow_ui(term.get_mpz_t(), base.get_mpz_t(), 2UL * e * e);
            a += term;
        }
        mpz_class common;
        mpz_gcd(common.get_mpz_t(), a.get_mpz_t(), primorial.get_mpz_t());
        unsigned factor = 0;
        if (common != 1) {
            for (unsigned p : primes) if (mpz_divisible_ui_p(common.get_mpz_t(), p)) {
                if (a > p) factor = p;
                break;
            }
        }
        std::cout << n << ' ' << factor << ' ' << mpz_sizeinbase(a.get_mpz_t(), 2) << std::endl;
    }
}
