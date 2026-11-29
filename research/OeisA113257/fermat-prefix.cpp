#include <gmpxx.h>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const unsigned n = std::stoul(argv[1]), digits = std::stoul(argv[2]);
    mpz_class a = 0;
    for (unsigned b = 1; b <= n; ++b) {
        const unsigned e = n - b + 1;
        mpz_class term, base = b;
        mpz_pow_ui(term.get_mpz_t(), base.get_mpz_t(), 2UL * e * e);
        a += term;
    }
    mpz_class witness, base = 2, ex = a - 1;
    mpz_fdiv_q_2exp(ex.get_mpz_t(), ex.get_mpz_t(), 16UL * digits);
    mpz_powm(witness.get_mpz_t(), base.get_mpz_t(), ex.get_mpz_t(), a.get_mpz_t());
    std::cout << "0x" << witness.get_str(16) << '\n';
}
