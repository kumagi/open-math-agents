#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = unsigned long;
static_assert(sizeof(Word) >= 8, "64-bit unsigned long is required");

std::vector<std::pair<Word, Word>> factor(Word n) {
    std::vector<std::pair<Word, Word>> result;
    for (Word p = 2; p <= n / p; ++p) {
        if (n % p != 0) {
            continue;
        }
        Word power = 1;
        while (n % p == 0) {
            n /= p;
            power *= p;
        }
        result.emplace_back(p, power);
    }
    if (n > 1) {
        result.emplace_back(n, n);
    }
    return result;
}

mpz_class binomial_term(Word n) {
    mpz_class value;
    mpz_bin_uiui(value.get_mpz_t(), 4 * n - 1, n - 1);
    return value;
}

mpz_class pow_unsigned(Word n, Word exponent) {
    mpz_class value;
    mpz_ui_pow_ui(value.get_mpz_t(), n, exponent);
    return value;
}

int main() {
    std::string tag;
    Word index, count, largest;
    Word seeds = 0, full = 0, unresolved = 0;
    while (std::cin >> tag >> index >> count >> largest) {
        if (tag != "candidate" || index < 4 || index > 1'000'000'000) {
            return 2;
        }
        const auto decomposition = factor(index);
        if (decomposition.empty() || decomposition.size() != count ||
            largest != decomposition.back().first || largest == index) {
            throw std::logic_error("candidate factorization disagrees with trial division");
        }
        if (decomposition.size() == 1) {
            const Word p = decomposition.front().first;
            const mpz_class modulus = p == 2 ? mpz_class(8) : pow_unsigned(p, 4);
            const mpz_class remainder = binomial_term(p) % modulus;
            if (remainder != 1) {
                ++seeds;
                std::cout << "seed\t" << index << '\t' << p << '\t' << modulus
                          << '\t' << remainder << std::endl;
                continue;
            }
        }
        const mpz_class term = binomial_term(index);
        bool all = true;
        for (const auto& [p, power] : decomposition) {
            const mpz_class modulus = pow_unsigned(power, 3);
            const mpz_class remainder = term % modulus;
            if (remainder != 1) {
                ++full;
                all = false;
                std::cout << "excluded\t" << index << '\t' << p << '\t' << modulus
                          << '\t' << remainder << std::endl;
                break;
            }
        }
        if (all) {
            ++unresolved;
            std::cout << "survivor\t" << index << std::endl;
        }
    }
    if (!std::cin.eof() || seeds + full + unresolved == 0) {
        return 2;
    }
    std::cout << "verified\t" << seeds << '\t' << full << '\t' << unresolved << std::endl;
}
