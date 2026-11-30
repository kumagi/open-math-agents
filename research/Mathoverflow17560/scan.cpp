#include <mpfr.h>

#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>

static_assert(std::numeric_limits<unsigned long>::digits >= 64);

class Enclosure {
    mpfr_t exponent_low, exponent_high;
    mpfr_t base, lo, hi, gap0, gap1;

public:
    explicit Enclosure(mpfr_prec_t precision) {
        mpfr_inits2(precision, exponent_low, exponent_high, base, lo, hi, gap0, gap1,
                    static_cast<mpfr_ptr>(nullptr));
        mpfr_set_ui(base, 3, MPFR_RNDN);
        mpfr_log(lo, base, MPFR_RNDD);
        mpfr_log(hi, base, MPFR_RNDU);
        mpfr_set_ui(base, 2, MPFR_RNDN);
        mpfr_log(gap0, base, MPFR_RNDU);
        mpfr_log(gap1, base, MPFR_RNDD);
        mpfr_div(exponent_low, lo, gap0, MPFR_RNDD);
        mpfr_div(exponent_high, hi, gap1, MPFR_RNDU);
    }

    Enclosure(const Enclosure&) = delete;
    Enclosure& operator=(const Enclosure&) = delete;

    ~Enclosure() {
        mpfr_clears(exponent_low, exponent_high, base, lo, hi, gap0, gap1,
                    static_cast<mpfr_ptr>(nullptr));
    }

    void bounds(unsigned long m, mpfr_ptr lower, mpfr_ptr upper) {
        mpfr_set_ui(base, m, MPFR_RNDN);
        mpfr_pow(lower, base, exponent_low, MPFR_RNDD);
        mpfr_pow(upper, base, exponent_high, MPFR_RNDU);
    }

    bool exclude(unsigned long m, unsigned long& interval, double& margin) {
        bounds(m, lo, hi);
        if (!mpfr_fits_ulong_p(lo, MPFR_RNDD)) {
            throw std::overflow_error("the lower bound must fit unsigned long");
        }
        interval = mpfr_get_ui(lo, MPFR_RNDD);
        if (interval == std::numeric_limits<unsigned long>::max() ||
            mpfr_cmp_ui(lo, interval) <= 0 || mpfr_cmp_ui(hi, interval+1) >= 0) {
            return false;
        }
        mpfr_sub_ui(gap0, lo, interval, MPFR_RNDD);
        mpfr_ui_sub(gap1, interval+1, hi, MPFR_RNDD);
        margin = mpfr_get_d(mpfr_cmp(gap0, gap1) < 0 ? gap0 : gap1, MPFR_RNDD);
        return true;
    }
};

#ifndef TWO_BASES_ENCLOSURE_ONLY
int main(int argc, char** argv) {
    if (argc != 3) {
        return 2;
    }
    const unsigned long low = std::stoul(argv[1]), high = std::stoul(argv[2]);
    if (low == 0 || low > high || high > (1UL << 40)) {
        return 2;
    }
    Enclosure standard(96), refined(224);
    unsigned long powers = 0, exclusions = 0, retries = 0, unresolved = 0;
    unsigned long closest = 0, closest_floor = 0;
    double closest_margin = 1;
    for (unsigned long m = low; m <= high; ++m) {
        if ((m & (m-1)) == 0) {
            ++powers;
            continue;
        }
        unsigned long floor;
        double margin;
        bool checked = standard.exclude(m, floor, margin);
        if (!checked) {
            ++retries;
            checked = refined.exclude(m, floor, margin);
        }
        if (!checked) {
            ++unresolved;
            std::cout << "unresolved\t" << m << '\t' << floor << '\n';
            continue;
        }
        ++exclusions;
        if (margin < closest_margin) {
            closest = m;
            closest_floor = floor;
            closest_margin = margin;
        }
    }
    std::cout << "complete\t" << low << '\t' << high << '\t' << powers << '\t'
              << exclusions << '\t' << retries << '\t' << unresolved << '\n';
    if (closest != 0) {
        std::cout << "closest\t" << closest << '\t' << closest_floor << '\t'
                  << std::hexfloat << closest_margin << '\n';
    }
}
#endif
