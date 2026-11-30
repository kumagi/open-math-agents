#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <string>

int main(int argc, char** argv) {
    if (argc != 3) {
        return 2;
    }
    const unsigned long index = std::stoul(argv[1]);
    const unsigned long last_k = std::stoul(argv[2]);
    if (index < 6 || index > 16 || index % 2 != 0 || last_k < 2) {
        return 2;
    }
    const unsigned long span = 1UL << index;
    const mpz_class initial = mpz_class(1) << (span - 1);
    std::string tag;
    unsigned long n, k, next = 2, divisors = 0, fermat = 0, unresolved = 0;
    while (next <= last_k && (std::cin >> tag >> n >> k)) {
        if (n != index || k != next) {
            throw std::logic_error("expected consecutive multipliers for one index");
        }
        ++next;
        if (tag == "divisor") {
            unsigned long divisor;
            if (!(std::cin >> divisor)) {
                return 2;
            }
            ++divisors;
            continue;
        }
        if (tag != "candidate") {
            return 2;
        }

        const mpz_class term = (mpz_class(1) << (span * k - 1)) + 1 - initial;
        const mpz_class exponent = term - 1;
        const mpz_class base = 2;
        mpz_class residue;
        mpz_powm(residue.get_mpz_t(), base.get_mpz_t(), exponent.get_mpz_t(), term.get_mpz_t());
        if (residue == 1) {
            ++unresolved;
            const int result = mpz_probab_prime_p(term.get_mpz_t(), 30);
            std::cout << "passes-base-2\t" << n << '\t' << k << '\t' << result << '\t'
                      << term << std::endl;
            continue;
        }
        ++fermat;
        std::cout << "fermat-2\t" << n << '\t' << k << '\t'
                  << mpz_fdiv_ui(residue.get_mpz_t(), 1'000'000'007) << '\t'
                  << mpz_fdiv_ui(residue.get_mpz_t(), 1'000'000'009) << std::endl;
    }
    if (next != last_k + 1) {
        return 2;
    }
    std::cout << "complete\t" << index << '\t' << last_k << '\t' << divisors << '\t'
              << fermat << '\t' << unresolved << std::endl;
}
