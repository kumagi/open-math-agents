#include <gmpxx.h>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    for (int index = 1; index < argc; ++index) {
        const unsigned n = std::stoul(argv[index]);
        mpz_class a = 0;
        for (unsigned b = 1; b <= n; ++b) {
            const unsigned e = n - b + 1;
            mpz_class term, base = b;
            mpz_pow_ui(term.get_mpz_t(), base.get_mpz_t(), 2UL * e * e);
            a += term;
        }
        mpz_class witness, base = 2, e = a - 1;
        mpz_powm(witness.get_mpz_t(), base.get_mpz_t(), e.get_mpz_t(), a.get_mpz_t());
        std::cout << n << '\t' << (witness != 1) << '\t'
                  << mpz_fdiv_ui(witness.get_mpz_t(), 1000000007) << '\t'
                  << mpz_fdiv_ui(a.get_mpz_t(), 1000000007) << std::endl;
    }
}
