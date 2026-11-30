#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>

using Word = unsigned long;
static_assert(sizeof(Word) >= 8, "64-bit unsigned long is required");

int main() {
    Word n, prime, modulus, reported;
    Word count = 0;
    std::string flag;
    while (std::cin >> flag >> n >> prime >> modulus >> reported) {
        if (flag != "excluded" || n < 4 || n > 2'000'000 || prime < 2 || n % prime != 0) {
            return 2;
        }
        for (Word d = 2; d <= prime / d; ++d) {
            if (prime % d == 0) {
                throw std::logic_error("composite witness prime");
            }
        }
        Word power = 1;
        for (Word cofactor = n; cofactor % prime == 0; cofactor /= prime) {
            power *= prime;
        }
        if (modulus != power * power * power) {
            throw std::logic_error("incorrect witness modulus");
        }
        mpz_class term;
        mpz_bin_uiui(term.get_mpz_t(), 4 * n - 1, n - 1);
        const Word exact = mpz_tdiv_ui(term.get_mpz_t(), modulus);
        if (exact != reported || exact == 1) {
            throw std::logic_error("witness disagrees with exact binomial coefficient");
        }
        ++count;
    }
    if (!std::cin.eof() || count == 0) {
        return 2;
    }
    std::cout << "exact_binomial_checks\t" << count << std::endl;
}
