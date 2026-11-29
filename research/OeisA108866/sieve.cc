// Exact integer modular checks of the A108866 composite converse on a finite interval.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Wide = __int128_t;

static Wide multiply_mod(Wide a, Wide b, Wide modulus) {
    if (modulus < (Wide{1} << 63)) {
        return a * b % modulus;
    }
    Wide result = 0;
    for (; b; b >>= 1) {
        if (b & 1) {
            result = (result + a) % modulus;
        }
        a = (a + a) % modulus;
    }
    return result;
}

static Wide inverse(Wide a, Wide modulus) {
    Wide r = modulus;
    Wide s = a;
    Wide x = 0;
    Wide y = 1;
    while (s != 0) {
        const Wide quotient = r / s;
        const Wide next_remainder = r - quotient * s;
        const Wide next_coefficient = x - quotient * y;
        r = s;
        s = next_remainder;
        x = y;
        y = next_coefficient;
    }
    if (r != 1) {
        std::abort();
    }
    return (x % modulus + modulus) % modulus;
}

static int leading_place(int p, int n) {
    int place = 1;
    while (place <= n / p) {
        place *= p;
    }
    return place;
}

// If d = floor(log_p n), compute p^d F(n) modulo p^(d+precision).
// A nonzero residue proves p^precision cannot divide the reduced numerator.
static bool numerator_test(int p, int n, int precision) {
    const int place = leading_place(p, n);
    Wide modulus = place;
    for (int digit = 0; digit < precision; ++digit) {
        modulus *= p;
    }
    int remaining_n = n;
    int n_scale = place;
    while (remaining_n % p == 0) {
        remaining_n /= p;
        n_scale /= p;
    }
    Wide total = modulus - multiply_mod(2 * Wide(n_scale) % modulus,
        inverse(remaining_n, modulus), modulus);
    Wide power = 1;
    for (int k = 1; k <= n; ++k) {
        power = 2 * power % modulus;
        int unit = k;
        int scale = place;
        while (unit % p == 0) {
            unit /= p;
            scale /= p;
        }
        const Wide scaled_power = multiply_mod(scale % modulus, power, modulus);
        total = (total + multiply_mod(scaled_power, inverse(unit, modulus), modulus)) % modulus;
    }
    return total % modulus == 0;
}

static std::vector<int> leading_sums(int p, int last) {
    std::vector<int> inverses(last + 1);
    std::vector<int> sums(last + 1);
    if (last >= 1) {
        inverses[1] = 1;
    }
    for (int j = 2; j <= last; ++j) {
        inverses[j] = p - int(int64_t(p / j) * inverses[p % j] % p);
    }
    int power = 1;
    for (int j = 1; j <= last; ++j) {
        power = 2 * power % p;
        sums[j] = int((sums[j - 1] + int64_t(power) * inverses[j]) % p);
    }
    return sums;
}

// By reducing p^d F(n) modulo p, only indices divisible by p^d remain.
static bool first_digit(int p, int n, const std::vector<std::vector<int>>& tables) {
    const int place = leading_place(p, n);
    const int digit = n / place;
    const int sum = p < int(tables.size()) ? tables[p][digit] : leading_sums(p, digit)[digit];
    const int correction = n % place == 0 ? int(2 * inverse(digit, p) % p) : 0;
    return sum == correction;
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: sieve LIMIT (between 4 and 1000000000)\n";
        return 2;
    }
    const int limit = std::atoi(argv[1]);
    if (limit < 4 || limit > 1'000'000'000) {
        return 2;
    }
    int root = 1;
    while ((root + 1) <= limit / (root + 1)) {
        ++root;
    }
    std::vector<uint16_t> smallest(limit / 2 + 1);
    std::vector<std::vector<int>> tables(root + 1);
    for (int p = 3; p <= root; p += 2) {
        if (smallest[p / 2] != 0) {
            continue;
        }
        for (int k = p * p; k <= limit; k += 2 * p) {
            if (smallest[k / 2] == 0) {
                smallest[k / 2] = uint16_t(p);
            }
        }
        if (p > 3) {
            tables[p] = leading_sums(p, p - 1);
        }
    }
    std::vector<int8_t> power_risk(root + 1, -1);
    int checked = 0;
    int power_bases = 0;
    int power_base_survivors = 0;
    int first_survivors = 0;
    int cofactor_survivors = 0;
    int unresolved = 0;
    for (int n = 5; n <= limit; n += 2) {
        if (n % 3 == 0 || smallest[n / 2] == 0) {
            continue;
        }
        ++checked;
        const int p = smallest[n / 2];
        int remaining = n;
        int first_exponent = 0;
        do {
            remaining /= p;
            ++first_exponent;
        } while (remaining % p == 0);
        if (remaining == 1) {
            if (power_risk[p] < 0) {
                power_risk[p] = numerator_test(p, p, 5);
                ++power_bases;
                power_base_survivors += power_risk[p];
            }
            if (power_risk[p] && numerator_test(p, n, 2 * first_exponent)) {
                std::cout << "unresolved prime power\t" << n << '\n';
                ++unresolved;
            }
            continue;
        }
        if (!first_digit(p, n, tables)) {
            continue;
        }
        std::vector<int> factors = {p};
        bool survives = true;
        while (remaining > 1) {
            const int q = smallest[remaining / 2] == 0 ? remaining : smallest[remaining / 2];
            if (!first_digit(q, n, tables)) {
                survives = false;
                break;
            }
            factors.push_back(q);
            do {
                remaining /= q;
            } while (remaining % q == 0);
        }
        if (!survives) {
            continue;
        }
        ++first_survivors;
        for (const int q : factors) {
            int cofactor = n;
            do {
                cofactor /= q;
            } while (cofactor % q == 0);
            if (!numerator_test(q, cofactor, 3)) {
                std::cout << "failed cube-cofactor test\t" << n << '\t' << q
                          << '\t' << cofactor << '\n';
                survives = false;
                break;
            }
        }
        if (survives) {
            ++cofactor_survivors;
            for (const int q : factors) {
                int exponent = 0;
                for (int k = n; k % q == 0; k /= q) {
                    ++exponent;
                }
                if (!numerator_test(q, n, 2 * exponent)) {
                    survives = false;
                    break;
                }
            }
        }
        if (survives) {
            std::cout << "unresolved mixed case\t" << n << '\n';
            ++unresolved;
        }
    }
    std::cout << "limit\t" << limit << '\n'
              << "odd composites coprime to six\t" << checked << '\n'
              << "prime-power bases checked\t" << power_bases << '\n'
              << "prime-power bases surviving fifth-power test\t" << power_base_survivors << '\n'
              << "mixed composites surviving first-digit tests\t" << first_survivors << '\n'
              << "mixed composites surviving cube-cofactor tests\t" << cofactor_survivors << '\n'
              << "unresolved composites\t" << unresolved << '\n';
    return unresolved != 0;
}
