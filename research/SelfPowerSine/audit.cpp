#include <algorithm>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>

struct Split {
    mpz_class numerator, denominator, sum;
};

Split arctan_split(unsigned long base, unsigned long lo, unsigned long hi) {
    if (hi == lo+1) {
        const unsigned long denominator = (2*lo+3)*base*base;
        return {-mpz_class(2*lo+1), denominator, denominator};
    }
    const unsigned long mid = lo+(hi-lo)/2;
    const auto left = arctan_split(base, lo, mid);
    const auto right = arctan_split(base, mid, hi);
    return {left.numerator*right.numerator,
            left.denominator*right.denominator,
            left.sum*right.denominator+left.numerator*right.sum};
}

struct Bounds {
    mpz_class lower, upper;
};

Bounds arctan_bounds(unsigned long base, unsigned long terms, unsigned long bits) {
    const auto part = arctan_split(base, 0, terms);
    const mpz_class next = part.sum+part.numerator;
    const mpz_class denominator = base*part.denominator;
    const mpz_class numerator_lo = std::min(part.sum, next) << bits;
    const mpz_class numerator_hi = std::max(part.sum, next) << bits;
    Bounds result;
    mpz_fdiv_q(result.lower.get_mpz_t(), numerator_lo.get_mpz_t(), denominator.get_mpz_t());
    mpz_cdiv_q(result.upper.get_mpz_t(), numerator_hi.get_mpz_t(), denominator.get_mpz_t());
    return result;
}

int main(int argc, char** argv) {
    if (argc != 2) {
        return 2;
    }
    const unsigned long limit = std::stoul(argv[1]);
    if (limit < 2 || limit > 1000000) {
        return 2;
    }
    mpz_class power;
    mpz_ui_pow_ui(power.get_mpz_t(), limit, limit+1);
    const unsigned long bits = mpz_sizeinbase(power.get_mpz_t(), 2)+96;
    const auto a = arctan_bounds(5, bits/4+2, bits);
    const auto b = arctan_bounds(239, bits/14+2, bits);
    const Bounds pi{16*a.lower-4*b.upper, 16*a.upper-4*b.lower};
    unsigned long n = 0, digit = 0, margin = 0, checked = 0;
    while (std::cin >> n >> digit >> margin) {
        if (n < 2 || n > limit || digit >= n || margin != std::min(digit, n-1-digit)) {
            throw std::runtime_error("invalid input row");
        }
        mpz_ui_pow_ui(power.get_mpz_t(), n, n+1);
        const unsigned long p = mpz_sizeinbase(power.get_mpz_t(), 2)+64;
        const mpz_class numerator = power << p;
        mpz_class lo = pi.lower >> (bits-p);
        mpz_class hi;
        mpz_cdiv_q_2exp(hi.get_mpz_t(), pi.upper.get_mpz_t(), bits-p);
        const mpz_class floor_lo = numerator/(2*hi);
        const mpz_class floor_hi = numerator/(2*lo);
        if (floor_lo != floor_hi || mpz_fdiv_ui(floor_lo.get_mpz_t(), n) != digit) {
            throw std::runtime_error("Machin bounds do not verify the digit at n = " + std::to_string(n));
        }
        ++checked;
    }
    std::cout << "checked\t" << checked << '\n';
}
