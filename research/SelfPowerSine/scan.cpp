#include <algorithm>
#include <cmath>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <mpfr.h>

int main(int argc, char** argv) {
    if (argc != 3) {
        return 2;
    }
    const unsigned long first = std::stoul(argv[1]);
    const unsigned long last = std::stoul(argv[2]);
    if (first < 2 || first > last || last > 1000000) {
        return 2;
    }
    const mpfr_prec_t max_precision =
        (last+1) * (std::numeric_limits<unsigned long>::digits - __builtin_clzl(last)) + 256;
    mpfr_t inv_lo, inv_hi, low, high, a, b;
    mpfr_inits2(max_precision, inv_lo, inv_hi, static_cast<mpfr_ptr>(nullptr));
    mpfr_inits2(64, low, high, a, b, static_cast<mpfr_ptr>(nullptr));
    mpfr_const_pi(inv_lo, MPFR_RNDU);
    mpfr_mul_2ui(inv_lo, inv_lo, 1, MPFR_RNDU);
    mpfr_ui_div(inv_lo, 1, inv_lo, MPFR_RNDD);
    mpfr_const_pi(inv_hi, MPFR_RNDD);
    mpfr_mul_2ui(inv_hi, inv_hi, 1, MPFR_RNDD);
    mpfr_ui_div(inv_hi, 1, inv_hi, MPFR_RNDU);

    mpz_t power, floor_lo, floor_hi;
    mpz_inits(power, floor_lo, floor_hi, nullptr);
    unsigned retries = 0, unresolved = 0;
    for (unsigned long n = first; n <= last; ++n) {
        mpz_ui_pow_ui(power, n, n+1);
        const mpfr_prec_t bits = mpz_sizeinbase(power, 2);
        bool checked = false;
        for (mpfr_prec_t guard : {24, 64, 128, 256}) {
            const mpfr_prec_t p = bits + guard;
            mpfr_set_prec(a, p);
            mpfr_set_prec(b, p);
            mpfr_set_prec(low, p);
            mpfr_set_prec(high, p);
            mpfr_set(a, inv_lo, MPFR_RNDD);
            mpfr_set(b, inv_hi, MPFR_RNDU);
            mpfr_mul_z(low, a, power, MPFR_RNDD);
            mpfr_mul_z(high, b, power, MPFR_RNDU);
            mpfr_get_z(floor_lo, low, MPFR_RNDD);
            mpfr_get_z(floor_hi, high, MPFR_RNDD);
            if (mpz_cmp(floor_lo, floor_hi) == 0) {
                const unsigned long digit = mpz_fdiv_ui(floor_lo, n);
                std::cout << "digit\t" << n << '\t' << digit << '\t'
                          << std::min(digit, n-1-digit) << '\t' << guard << '\n';
                retries += guard != 24;
                checked = true;
                break;
            }
        }
        if (!checked) {
            ++unresolved;
            std::cout << "unresolved\t" << n << '\n';
        }
    }
    std::cout << "complete\t" << first << '\t' << last << '\t'
              << retries << '\t' << unresolved << '\n';

    mpz_clears(power, floor_lo, floor_hi, nullptr);
    mpfr_clears(inv_lo, inv_hi, low, high, a, b, static_cast<mpfr_ptr>(nullptr));
    return unresolved ? 1 : 0;
}
