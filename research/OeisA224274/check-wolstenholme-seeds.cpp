#include <gmpxx.h>
#include <iostream>
#include <stdexcept>

int main() {
    for (unsigned long prime : {3UL, 16843UL, 2124679UL}) {
        mpz_class term, fourth, sixth;
        mpz_ui_pow_ui(fourth.get_mpz_t(), prime, 4);
        mpz_ui_pow_ui(sixth.get_mpz_t(), prime, 6);
        mpz_bin_uiui(term.get_mpz_t(), 4 * prime - 1, prime - 1);
        const mpz_class residue = term % sixth;
        if (residue == 1) {
            throw std::logic_error("seed passed the sixth-power test");
        }

        mpz_class numerator = 1, denominator = 1, inverse;
        for (unsigned long offset = 1; offset < prime; ++offset) {
            numerator = (numerator * (3 * prime + offset)) % sixth;
            denominator = (denominator * offset) % sixth;
        }
        if (!mpz_invert(inverse.get_mpz_t(), denominator.get_mpz_t(), sixth.get_mpz_t()) ||
            numerator * inverse % sixth != residue) {
            throw std::logic_error("binomial and modular-product calculations disagree");
        }

        std::cout << prime << '\t' << term % fourth << '\t' << sixth << '\t'
                  << residue << std::endl;
    }
}
