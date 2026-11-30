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


// Sieve each interval in increasing prime order. The quotient of a passing
// composite is either one or a prime larger than the primes already visited.
void scan_segmented_lucas(Word begin, Word end) {
    Word root = 1;
    while (root + 1 <= end / (root + 1)) {
        ++root;
    }
    const auto spf = smallest_prime(root);
    constexpr Word block_size = 1'000'000;
    Word composite = 0, passing = 0;
    for (Word low = begin; low <= end; low += block_size) {
        const Word high = std::min(end, low + block_size - 1);
        const Word size = high - low + 1;
        std::vector<std::uint32_t> remaining(size), largest(size, 0);
        std::vector<std::uint8_t> distinct(size, 0);
        for (Word i = 0; i < size; ++i) {
            remaining[i] = static_cast<std::uint32_t>(low + i);
        }
        for (Word p = 2; p <= high / p; ++p) {
            if (spf[p] != p) {
                continue;
            }
            const Word first = std::max(p * p, ((low + p - 1) / p) * p);
            for (Word n = first; n <= high; n += p) {
                const Word i = n - low;
                if (remaining[i] == 0) {
                    continue;
                }
                Word power = 1;
                do {
                    remaining[i] /= p;
                    power *= p;
                } while (remaining[i] % p == 0);
                const Word m = n / power;
                if (choose_lucas(4 * m - 1, m - 1, p) != 1) {
                    remaining[i] = 0;
                } else {
                    largest[i] = static_cast<std::uint32_t>(p);
                    ++distinct[i];
                }
            }
        }
        for (Word i = 0; i < size; ++i) {
            const Word n = low + i;
            const Word residue = remaining[i];
            if (residue == n) {
                continue;
            }
            ++composite;
            if (residue == 0) {
                continue;
            }
            if (residue > 1) {
                const Word p = residue;
                const Word m = n / p;
                if (choose_lucas(4 * m - 1, m - 1, p) != 1) {
                    continue;
                }
                largest[i] = static_cast<std::uint32_t>(p);
                ++distinct[i];
            }
            ++passing;
            std::cout << "candidate	" << n << '	' << static_cast<unsigned>(distinct[i])
                      << '	' << largest[i] << std::endl;
        }
    }
    std::cout << "scan_lucas	" << begin << '	' << end << '	'
              << composite << '	' << passing << std::endl;
}

int main(int argc, char** argv) {
    const std::string mode = argc == 4 ? argv[3] : "";
    const bool lucas_only = mode == "--lucas-only";
    const bool segmented = mode == "--segmented-lucas";
    if (argc != 3 && !lucas_only && !segmented) {
        std::cerr << "usage: scan lower-inclusive upper-inclusive [--lucas-only|--segmented-lucas]\n";
        return 2;
    }
    const Word begin = std::stoull(argv[1]);
    const Word end = std::stoull(argv[2]);
    const Word limit = segmented ? 4'294'967'295 : (lucas_only ? 100'000'000 : 2'000'000);
    if (begin < 2 || end < begin || end > limit) {
        return 2;
    }
    if (segmented) {
        scan_segmented_lucas(begin, end);
        return 0;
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
