#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

using Word = std::uint64_t;

using Wide = __uint128_t;

Word mul_mod(Word a, Word b, Word n) {
    return static_cast<Word>(static_cast<Wide>(a) * b % n);
}

Word pow_mod(Word a, Word e, Word n) {
    Word result = 1;
    for (; e != 0; e >>= 1) {
        if (e % 2 != 0) {
            result = mul_mod(result, a, n);
        }
        a = mul_mod(a, a, n);
    }
    return result;
}

// Sorenson and Webster prove that the first twelve prime bases suffice here.
bool is_prime(Word n) {
    if (n < 2) {
        return false;
    }
    constexpr Word bases[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (Word a : bases) {
        if (n % a == 0) {
            return n == a;
        }
    }
    Word odd_part = n - 1;
    unsigned twos = 0;
    for (; odd_part % 2 == 0; odd_part /= 2) {
        ++twos;
    }
    for (Word a : bases) {
        Word x = pow_mod(a, odd_part, n);
        if (x == 1 || x == n - 1) {
            continue;
        }
        for (unsigned j = 1; j < twos && x != n - 1; ++j) {
            x = mul_mod(x, x, n);
        }
        if (x != n - 1) {
            return false;
        }
    }
    return true;
}

std::vector<Word> first_primes(Word count) {
    for (Word limit = 2*count+3; ; limit *= 2) {
        std::vector<bool> composite(limit/2+1, false);
        for (Word p = 3; p*p <= limit; p += 2) {
            if (!composite[p/2]) {
                for (Word q = p*p; q <= limit; q += 2*p) {
                    composite[q/2] = true;
                }
            }
        }
        std::vector<Word> primes{0, 2};
        for (Word j = 3; j <= limit && primes.size() <= count; j += 2) {
            if (!composite[j/2]) {
                primes.push_back(j);
            }
        }
        if (primes.size() == count+1) {
            return primes;
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 2 || argc > 3 || (argc == 3 && std::string_view(argv[2]) != "--rows")) {
        return 2;
    }
    const Word bound = std::stoull(argv[1]);
    if (bound == 0 || bound > 10'000'000) {
        return 2;
    }
    const bool rows = argc == 3;
    const auto primes = first_primes(bound);
    constexpr std::array<Word, 12> singletons{4, 5, 7, 10, 11, 12, 19, 21, 22, 31, 42, 44};
    std::array<Word, 5> failures{};
    std::array<Word, 4> maximum_witness{};
    std::array<Word, 4> maximum_at{};
    std::array<Word, 4> tests{};
    for (Word n = 1; n <= bound; ++n) {
        const Word p = primes[n], pn_sq = p*p, pm_sq = (p-1)*(p-1);
        std::array<Word, 4> hits{}, last{};
        constexpr std::array<Word, 4> needed{2, 1, 1, 1};
        for (Word j = 1; j < primes.size() && primes[j] < n && hits != needed; ++j) {
            const Word i = primes[j], q = primes[i];
            const std::array<Word, 4> values{
                q*q+pm_sq, pn_sq+(q-1)*(q-1), q+p+1, q*q+pn_sq-1
            };
            for (std::size_t k = 0; k < values.size(); ++k) {
                if (hits[k] < needed[k]) {
                    ++tests[k];
                    if (is_prime(values[k])) {
                        ++hits[k];
                        last[k] = i;
                    }
                }
            }
        }
        for (std::size_t k = 0; k < hits.size(); ++k) {
            if (hits[k] == needed[k] && last[k] > maximum_witness[k]) {
                maximum_witness[k] = last[k];
                maximum_at[k] = n;
            }
        }
        const bool listed = std::binary_search(singletons.begin(), singletons.end(), n);
        const std::array<bool, 5> pass{
            (hits[0] > 0) == (6 % n != 0),
            (hits[0] == 1) == listed,
            n <= 2 || n == 9 || hits[1] > 0,
            n <= 3 || hits[2] > 0,
            n <= 9 || n == 18 || hits[3] > 0
        };
        for (std::size_t k = 0; k < pass.size(); ++k) {
            if (!pass[k]) {
                ++failures[k];
                std::cout << "failure\t" << k+1 << '\t' << n << '\t' << p << '\n';
            }
        }
        if (rows) {
            std::cout << "row\t" << n << '\t' << p;
            for (Word hit : hits) {
                std::cout << '\t' << hit;
            }
            std::cout << '\n';
        }
    }
    std::cout << "complete\t" << bound << '\t' << primes[bound];
    for (Word count : failures) {
        std::cout << '\t' << count;
    }
    std::cout << '\n';
    for (std::size_t k = 0; k < tests.size(); ++k) {
        std::cout << "search\t" << k+1 << '\t' << tests[k] << '\t'
                  << maximum_witness[k] << '\t' << maximum_at[k] << '\n';
    }
}
