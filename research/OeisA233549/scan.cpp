// Exact Pocklington verification for the totient-prime conjecture A233549(iii).
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmpxx.h>
#include <iostream>
#include <limits>
#include <numeric>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;

enum class Check { composite, prime, inconclusive };

Word power_mod(Word base, Word exponent, Word modulus) {
    Word value = 1;
    while (exponent != 0) {
        if (exponent % 2 != 0) value = (Wide(value) * base) % modulus;
        base = (Wide(base) * base) % modulus;
        exponent /= 2;
    }
    return value;
}

std::vector<unsigned> distinct_factors(unsigned left, unsigned right,
                                       const std::vector<unsigned> &spf) {
    std::vector<unsigned> factors;
    for (unsigned x : {left, right}) {
        while (x > 1) {
            const unsigned p = spf[x];
            if (std::find(factors.begin(), factors.end(), p) == factors.end()) {
                factors.push_back(p);
            }
            do {
                x /= p;
            } while (x % p == 0);
        }
    }
    return factors;
}

mpz_class as_integer(Word a) {
    mpz_class result;
    mpz_import(result.get_mpz_t(), 1, 1, sizeof(a), 0, 0, &a);
    return result;
}

Check classify_large(Word a, unsigned left, unsigned right, const std::vector<unsigned> &spf) {
    const mpz_class root = as_integer(a);
    const mpz_class exponent = root * root;
    const mpz_class modulus = exponent + 1;
    mpz_class power;
    mpz_class base = 2;
    mpz_powm(power.get_mpz_t(), base.get_mpz_t(), exponent.get_mpz_t(), modulus.get_mpz_t());
    if (power != 1) return Check::composite;
    auto factors = distinct_factors(left, right, spf);
    for (unsigned b = 2; b <= 127; ++b) {
        base = b;
        if (b != 2) {
            mpz_powm(power.get_mpz_t(), base.get_mpz_t(), exponent.get_mpz_t(), modulus.get_mpz_t());
            if (power != 1) return Check::composite;
        }
        for (unsigned &p : factors) {
            if (p == 0) continue;
            const mpz_class reduced_exponent = exponent / p;
            mpz_powm(power.get_mpz_t(), base.get_mpz_t(), reduced_exponent.get_mpz_t(), modulus.get_mpz_t());
            --power;
            mpz_gcd(power.get_mpz_t(), power.get_mpz_t(), modulus.get_mpz_t());
            if (power == 1) {
                p = 0;
            } else if (power != modulus) {
                return Check::composite;
            }
        }
        if (std::all_of(factors.begin(), factors.end(), [](unsigned p) { return p == 0; })) {
            return Check::prime;
        }
    }
    return Check::inconclusive;
}

Check classify(Word a, unsigned left, unsigned right, const std::vector<unsigned> &spf) {
    const Wide wide_value = Wide(a) * a + 1;
    constexpr std::array<Word, 12> small_primes{2, 5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97};
    for (const Word p : small_primes) {
        if (wide_value % p == 0) return wide_value == p ? Check::prime : Check::composite;
    }
    if (wide_value > std::numeric_limits<Word>::max()) {
        return classify_large(a, left, right, spf);
    }

    const Word value = static_cast<Word>(wide_value);
    if (power_mod(2, value - 1, value) != 1) return Check::composite;
    auto factors = distinct_factors(left, right, spf);

    // Pocklington with F = value - 1, whose known prime factors are those of a.
    unsigned remaining = static_cast<unsigned>(factors.size());
    for (Word base = 2; base < value && base <= 127; ++base) {
        if (base != 2 && power_mod(base, value - 1, value) != 1) return Check::composite;
        for (unsigned &p : factors) {
            if (p == 0) continue;
            // Fermat's equality above guarantees that this residue is nonzero.
            const Word residue = power_mod(base, (value - 1) / p, value);
            const Word common = std::gcd(residue - 1, value);
            if (common == 1) {
                p = 0;
                --remaining;
            } else if (common != value) {
                return Check::composite;
            }
        }
        if (remaining == 0) return Check::prime;
    }
    return Check::inconclusive;
}

int main(int argc, char **argv) {
    if (argc != 2) {
        std::cerr << "usage: scan <last n>\n";
        return 2;
    }
    const Word last_arg = std::stoull(argv[1]);
    if (last_arg < 16 || last_arg > 100000000) {
        std::cerr << "unsupported scan length\n";
        return 2;
    }
    const unsigned last = static_cast<unsigned>(last_arg);
    std::vector<unsigned> phi(last + 1), spf(last + 1), primes;
    phi[1] = 1;
    for (unsigned i = 2; i <= last; ++i) {
        if (spf[i] == 0) {
            spf[i] = i;
            phi[i] = i - 1;
            primes.push_back(i);
        }
        for (const unsigned p : primes) {
            const Word multiple = Word(i) * p;
            if (multiple > last) break;
            spf[multiple] = p;
            if (i % p == 0) {
                phi[multiple] = phi[i] * p;
                break;
            }
            phi[multiple] = phi[i] * (p - 1);
        }
    }

    Word tested = 0;
    Word inconclusive = 0;
    unsigned record = 0;
    std::cout << "kind\tn\tp\troot\troot_squared_plus_one\n";
    for (unsigned n = 4; n <= last; ++n) {
        const bool exception = n == 9 || n == 16;
        bool found = false;
        bool complete = true;
        for (const unsigned p : primes) {
            if (p >= n) break;
            const Word a = Word(p + 1) * phi[n - p];
            ++tested;
            const Check status = classify(a, p + 1, phi[n - p], spf);
            if (status == Check::inconclusive) {
                ++inconclusive;
                complete = false;
            }
            if (status != Check::prime) continue;
            found = true;
            if (exception || p > record) {
                record = p;
                const mpz_class root = as_integer(a);
                std::cout << "record\t" << n << '\t' << p << '\t' << a
                          << '\t' << root * root + 1 << '\n';
            }
            break;
        }
        if (exception && complete && !found) {
            std::cout << "excluded\t" << n << '\n';
        } else if (exception || !found) {
            std::cerr << "unverified index " << n << " (inconclusive so far: "
                      << inconclusive << ")\n";
            return 1;
        }
    }
    std::cout << "verified\t" << last << "\nindices_checked\t" << last - 5
              << "\ncandidates_tested\t" << tested << "\ninconclusive\t" << inconclusive << '\n';
}
