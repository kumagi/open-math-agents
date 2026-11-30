#define TWO_BASES_ENCLOSURE_ONLY
#include "scan.cpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstring>
#include <string>

using i128 = __int128_t;
using u128 = __uint128_t;

#if defined(TWO_BASES_X41)
constexpr unsigned fraction_bits = 62;
constexpr unsigned block_bits = 16;
constexpr unsigned last_exponent = 41;
constexpr unsigned degree = 3;
using Floor = u128;
#elif defined(TWO_BASES_LONG)
constexpr unsigned fraction_bits = 63;
constexpr unsigned block_bits = 13;
constexpr unsigned last_exponent = 40;
#elif defined(TWO_BASES_EXTENDED)
constexpr unsigned fraction_bits = 62;
constexpr unsigned block_bits = 12;
constexpr unsigned last_exponent = 40;
#elif defined(TWO_BASES_WIDE)
constexpr unsigned fraction_bits = 66;
constexpr unsigned block_bits = 12;
constexpr unsigned last_exponent = 38;
#else
constexpr unsigned fraction_bits = 72;
constexpr unsigned block_bits = 10;
constexpr unsigned last_exponent = 34;
#endif
constexpr i128 unit = i128{1} << fraction_bits;
constexpr unsigned long block_size = 1UL << block_bits;
#ifndef TWO_BASES_X41
constexpr unsigned degree = 4;
using Floor = unsigned long;
using LabelEnclosure = Enclosure;

std::string decimal_floor(Floor n) { return std::to_string(n); }
#else
std::string decimal_floor(Floor n) {
    std::string result;
    do {
        result.push_back(char('0' + n % 10));
        n /= 10;
    } while (n);
    std::reverse(result.begin(), result.end());
    return result;
}

class LabelEnclosure {
    Enclosure power;
    mpfr_t lower, upper, gap;
    mpz_t left, right;

public:
    explicit LabelEnclosure(mpfr_prec_t precision) : power{precision} {
        mpfr_inits2(precision, lower, upper, gap, static_cast<mpfr_ptr>(nullptr));
        mpz_inits(left, right, nullptr);
    }

    LabelEnclosure(const LabelEnclosure&) = delete;
    LabelEnclosure& operator=(const LabelEnclosure&) = delete;

    ~LabelEnclosure() {
        mpfr_clears(lower, upper, gap, static_cast<mpfr_ptr>(nullptr));
        mpz_clears(left, right, nullptr);
    }

    bool exclude(unsigned long m, Floor& floor, double& margin) {
        power.bounds(m, lower, upper);
        mpfr_get_z(left, lower, MPFR_RNDD);
        mpz_add_ui(right, left, 1);
        if (mpfr_cmp_z(lower, left) <= 0 || mpfr_cmp_z(upper, right) >= 0) {
            return false;
        }
        if (mpz_sgn(left) < 0 || mpz_sizeinbase(left, 2) > 65) {
            throw std::overflow_error("wide integer endpoint");
        }
        floor = 0;
        mpz_export(&floor, nullptr, 1, sizeof(floor), 0, 0, left);
        mpfr_sub_z(gap, lower, left, MPFR_RNDD);
        const double lower_margin = mpfr_get_d(gap, MPFR_RNDD);
        mpfr_z_sub(gap, right, upper, MPFR_RNDD);
        margin = std::min(lower_margin, mpfr_get_d(gap, MPFR_RNDD));
        return true;
    }
};
#endif

i128 checked_add(i128 left, i128 right) {
    i128 sum;
    if (__builtin_add_overflow(left, right, &sum)) {
        throw std::overflow_error("fixed-point addition");
    }
    return sum;
}

i128 checked_subtract(i128 left, i128 right) {
    i128 result;
    if (__builtin_sub_overflow(left, right, &result)) {
        throw std::overflow_error("fixed-point subtraction");
    }
    return result;
}

class PolynomialEnclosure {
    Enclosure power{192};
    std::array<mpfr_t, degree + 1> lower_points, upper_points;
    mpfr_t next_lower, next_upper, scaled;
    mpz_t scaled_integer;
    std::array<i128, degree + 1> lower_differences, upper_differences;
    i128 remainder_bound;

    i128 fixed_endpoint(mpfr_srcptr bound, mpfr_rnd_t direction) {
        mpfr_mul_2ui(scaled, bound, fraction_bits, direction);
        mpfr_get_z(scaled_integer, scaled, direction);
        if (mpz_sizeinbase(scaled_integer, 2) > 127) {
            throw std::overflow_error("fixed-point initialization");
        }
        u128 magnitude = 0;
        mpz_export(&magnitude, nullptr, 1, sizeof(magnitude), 0, 0, scaled_integer);
        return mpz_sgn(scaled_integer) < 0 ? -static_cast<i128>(magnitude)
                                          : static_cast<i128>(magnitude);
    }

public:
    PolynomialEnclosure() {
        for (unsigned j = 0; j <= degree; ++j) {
            mpfr_inits2(192, lower_points[j], upper_points[j],
                        static_cast<mpfr_ptr>(nullptr));
        }
        mpfr_inits2(192, next_lower, next_upper, scaled, static_cast<mpfr_ptr>(nullptr));
        mpz_init(scaled_integer);
    }

    PolynomialEnclosure(const PolynomialEnclosure&) = delete;
    PolynomialEnclosure& operator=(const PolynomialEnclosure&) = delete;

    ~PolynomialEnclosure() {
        for (unsigned j = 0; j <= degree; ++j) {
            mpfr_clears(lower_points[j], upper_points[j], static_cast<mpfr_ptr>(nullptr));
        }
        mpfr_clears(next_lower, next_upper, scaled, static_cast<mpfr_ptr>(nullptr));
        mpz_clear(scaled_integer);
    }

    void initialize(unsigned long start) {
        for (unsigned i = 0; i <= degree; ++i) {
            power.bounds(start + i, lower_points[i], upper_points[i]);
        }
        for (unsigned k = 0; k <= degree; ++k) {
            lower_differences[k] = fixed_endpoint(lower_points[0], MPFR_RNDD);
            upper_differences[k] = fixed_endpoint(upper_points[0], MPFR_RNDU);
            for (unsigned i = 0; i < degree - k; ++i) {
                mpfr_sub(next_lower, lower_points[i + 1], upper_points[i], MPFR_RNDD);
                mpfr_sub(next_upper, upper_points[i + 1], lower_points[i], MPFR_RNDU);
                mpfr_swap(lower_points[i], next_lower);
                mpfr_swap(upper_points[i], next_upper);
            }
        }

        // For 1 < t < 2, the derivative of order degree+1 divided by its
        // factorial is at most start^(1-degree) in absolute value.
        // The remainder is at most block_size^(degree+1) / start^(degree-1).
#if defined(TWO_BASES_WIDE) || defined(TWO_BASES_EXTENDED) || defined(TWO_BASES_LONG) || defined(TWO_BASES_X41)
        const int magnitude = std::numeric_limits<unsigned long>::digits - 1 - __builtin_clzl(start);
        const int remainder_bits = int(fraction_bits + (degree+1) * block_bits) - int(degree-1) * magnitude;
        remainder_bound = remainder_bits <= 0 ? 1 : (i128{1} << remainder_bits);
#else
        const u128 numerator = u128{1} << (fraction_bits + 5 * block_bits);
        const u128 denominator = u128(start) * start * start;
        remainder_bound = static_cast<i128>((numerator + denominator - 1) / denominator);
#endif
    }

    bool exclude(Floor& floor, double& margin) const {
        const i128 lower = checked_subtract(lower_differences[0], remainder_bound);
        const i128 upper = checked_add(upper_differences[0], remainder_bound);
        if (lower <= 0 || lower > upper) {
            throw std::runtime_error("invalid interpolation enclosure");
        }
        const i128 integral = lower >> fraction_bits;
#ifndef TWO_BASES_X41
        if (integral > std::numeric_limits<Floor>::max()) {
            throw std::overflow_error("integral endpoint");
        }
#endif
        floor = static_cast<Floor>(integral);
        const i128 left = i128(floor) << fraction_bits;
        const i128 right = checked_add(left, unit);
        if (left == lower || upper >= right) {
            return false;
        }
        const i128 gap = std::min(lower - left, right - upper);
        const double rounded = std::ldexp(static_cast<double>(gap), -int(fraction_bits));
        margin = std::nextafter(rounded, 0.0);
        return true;
    }

    void advance() {
        for (unsigned k = 0; k < degree; ++k) {
            lower_differences[k] = checked_add(lower_differences[k], lower_differences[k + 1]);
            upper_differences[k] = checked_add(upper_differences[k], upper_differences[k + 1]);
        }
    }
};

int main(int argc, char** argv) {
    const bool compare = argc == 4 && std::strcmp(argv[3], "--compare") == 0;
    if (argc != 3 && !compare) {
        return 2;
    }
    const unsigned long low = std::stoul(argv[1]), high = std::stoul(argv[2]);
    if (low < (1UL << 31) || low > high || high > (1UL << last_exponent)) {
        return 2;
    }

    PolynomialEnclosure poly;
    LabelEnclosure standard(96), refined(224);
    unsigned long powers = 0, fast = 0, fallback = 0, retries = 0, unresolved = 0;
    unsigned long closest = 0;
    Floor closest_floor = 0;
    double closest_margin = 1;
    for (unsigned long start = low; start <= high; start += block_size) {
        poly.initialize(start);
        const unsigned long stop = std::min(high, start + block_size - 1);
        for (unsigned long m = start; m <= stop; ++m) {
            Floor floor = 0;
            double margin = 0;
            if ((m & (m-1)) == 0) {
                ++powers;
            } else {
                bool checked = poly.exclude(floor, margin);
                if (checked) {
                    ++fast;
                } else {
                    ++fallback;
                    checked = standard.exclude(m, floor, margin);
                    if (!checked) {
                        ++retries;
                        checked = refined.exclude(m, floor, margin);
                    }
                }
                if (!checked) {
                    ++unresolved;
                    std::cout << "unresolved\t" << m << '\t' << decimal_floor(floor) << '\n';
                } else {
                    if (compare) {
                        Floor reference_floor = 0;
                        double reference_gap = 0;
                        if (!refined.exclude(m, reference_floor, reference_gap) ||
                            floor != reference_floor || margin > reference_gap) {
                            throw std::runtime_error("direct and interpolated bounds disagree");
                        }
                    }
                    if (margin < closest_margin) {
                        closest = m;
                        closest_floor = floor;
                        closest_margin = margin;
                    }
                }
            }
            if (m < stop) {
                poly.advance();
            }
        }
    }
    std::cout << "complete\t" << low << '\t' << high << '\t' << powers << '\t'
              << fast + fallback - unresolved << '\t' << retries << '\t' << unresolved << '\n';
    std::cout << "interpolated\t" << fast << '\t' << fallback << '\n';
    if (closest) {
        std::cout << "closest\t" << closest << '\t' << decimal_floor(closest_floor) << '\t'
                  << std::hexfloat << closest_margin << '\n';
    }
    return unresolved ? 1 : 0;
}
