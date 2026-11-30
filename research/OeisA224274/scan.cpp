#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;

Word mul_mod(Word a, Word b, Word modulus) {
    return static_cast<Word>(static_cast<Wide>(a) * b % modulus);
}

Word pow_mod(Word base, Word exponent, Word modulus) {
    Word result = 1;
    while (exponent > 0) {
        if (exponent % 2 == 1) {
            result = mul_mod(result, base, modulus);
        }
        base = mul_mod(base, base, modulus);
        exponent /= 2;
    }
    return result;
}

Word choose_small_prime(Word n, Word k, Word p) {
    if (k > n) {
        return 0;
    }
    k = std::min(k, n - k);
    Word top = 1;
    Word bottom = 1;
    for (Word i = 1; i <= k; ++i) {
        top = top * (n - k + i) % p;
        bottom = bottom * i % p;
    }
    return top * pow_mod(bottom, p - 2, p) % p;
}

Word choose_lucas(Word top, Word bottom, Word p) {
    Word result = 1;
    while (bottom > 0) {
        result = result * choose_small_prime(top % p, bottom % p, p) % p;
        if (result == 0) {
            return 0;
        }
        top /= p;
        bottom /= p;
    }
    return result;
}

struct PrimePower {
    Word prime;
    Word power;
    Word cofactor;
};

std::vector<std::uint32_t> smallest_prime(Word end) {
    std::vector<std::uint32_t> spf(end + 1, 0);
    for (Word p = 2; p <= end; ++p) {
        if (spf[p] == 0) {
            for (Word k = p; k <= end; k += p) {
                if (spf[k] == 0) {
                    spf[k] = static_cast<std::uint32_t>(p);
                }
            }
        }
    }
    return spf;
}

std::vector<PrimePower> factors(Word n, const std::vector<std::uint32_t>& spf) {
    std::vector<PrimePower> result;
    for (Word q = n; q > 1;) {
        const Word p = spf[q];
        Word power = p;
        q /= p;
        while (q > 1 && spf[q] == p) {
            q /= p;
            power *= p;
        }
        result.push_back({p, power, n / power});
    }
    std::reverse(result.begin(), result.end());
    return result;
}

// Strip the tested prime before reducing the two products. Their quotient
// exists modulo p^(3e) because the denominator is coprime to this modulus.
Word residue_prime_power(Word n, const PrimePower& factor) {
    const Word p = factor.prime;
    const Word modulus = factor.power * factor.power * factor.power;
    Word top = 1, bottom = 1;
    int valuation = 0;
    for (Word j = 1; j < n; ++j) {
        Word numerator = 3 * n + j;
        Word denominator = j;
        while (numerator % p == 0) {
            numerator /= p;
            ++valuation;
        }
        while (denominator % p == 0) {
            denominator /= p;
            --valuation;
        }
        top = mul_mod(top, numerator, modulus);
        bottom = mul_mod(bottom, denominator, modulus);
    }
    if (valuation != 0) {
        throw std::logic_error("Lucas test disagrees with the valuation");
    }
    const Word inverse = pow_mod(bottom, modulus - modulus / p - 1, modulus);
    if (mul_mod(bottom, inverse, modulus) != 1) {
        throw std::logic_error("invalid unit inverse");
    }
    return mul_mod(top, inverse, modulus);
}

int main(int argc, char** argv) {
    const bool lucas_only = argc == 4 && std::string(argv[3]) == "--lucas-only";
    if (argc != 3 && !lucas_only) {
        std::cerr << "usage: scan lower-inclusive upper-inclusive [--lucas-only]\n";
        return 2;
    }
    const Word begin = std::stoull(argv[1]);
    const Word end = std::stoull(argv[2]);
    if (begin < 2 || end < begin || end > (lucas_only ? 100'000'000 : 2'000'000)) {
        return 2;
    }
    const auto spf = smallest_prime(end);
    Word composite = 0, lucas_pass = 0, survivor = 0;
    for (Word n = begin; n <= end; ++n) {
        if (spf[n] == n) {
            continue;
        }
        ++composite;
        const auto decomposition = factors(n, spf);
        if (!std::all_of(decomposition.begin(), decomposition.end(), [](const PrimePower& k) {
                return choose_lucas(4 * k.cofactor - 1, k.cofactor - 1, k.prime) == 1;
            })) {
            continue;
        }
        ++lucas_pass;
        if (lucas_only) {
            std::cout << "candidate\t" << n << '\t' << decomposition.size()
                      << '\t' << decomposition.front().prime << std::endl;
            continue;
        }
        bool all_match = true;
        for (const PrimePower& factor : decomposition) {
            const Word residue = residue_prime_power(n, factor);
            if (residue != 1) {
                all_match = false;
                const Word modulus = factor.power * factor.power * factor.power;
                std::cout << "excluded\t" << n << '\t' << factor.prime << '\t'
                          << modulus << '\t' << residue << std::endl;
                break;
            }
        }
        if (all_match) {
            ++survivor;
            std::cout << "survivor\t" << n << std::endl;
        }
    }
    std::cout << (lucas_only ? "scan_lucas" : "complete") << '\t' << begin << '\t' << end << '\t'
              << composite << '\t' << lucas_pass;
    if (!lucas_only) {
        std::cout << '\t' << survivor;
    }
    std::cout << std::endl;
}
