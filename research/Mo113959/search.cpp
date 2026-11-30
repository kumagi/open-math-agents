#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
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

Word rho_split(Word n) {
    for (Word c = 1; ; ++c) {
        const auto step = [n, c](Word x) {
            return static_cast<Word>((static_cast<Wide>(mul_mod(x, x, n)) + c) % n);
        };
        Word x = 2, y = 2;
        for (unsigned j = 0; j < 300000; ++j) {
            x = step(x);
            y = step(step(y));
            const Word factor = std::gcd(x >= y ? x - y : y - x, n);
            if (factor == n) {
                break;
            }
            if (factor > 1) {
                return factor;
            }
        }
    }
}

Word minimum_prime_factor(Word n) {
    if (is_prime(n)) {
        return n;
    }
    const Word d = rho_split(n);
    return std::min(minimum_prime_factor(d), minimum_prime_factor(n / d));
}

struct FactorTable {
    std::vector<std::uint32_t> smallest;
    std::vector<std::uint32_t> primes;

    explicit FactorTable(std::uint32_t bound) : smallest((bound + 1) / 2) {
        for (Word p = 3; p <= bound; p += 2) {
            if (smallest[p / 2] != 0) {
                continue;
            }
            smallest[p / 2] = static_cast<std::uint32_t>(p);
            primes.push_back(static_cast<std::uint32_t>(p));
            if (p <= bound / p) {
                for (Word k = p * p; k <= bound; k += 2 * p) {
                    if (smallest[k / 2] == 0) {
                        smallest[k / 2] = static_cast<std::uint32_t>(p);
                    }
                }
            }
        }
    }

    Word min_factor(Word n) const {
        if (n % 2 == 0) {
            return 2;
        }
        if (n / 2 < smallest.size()) {
            return smallest[n / 2];
        }
        for (Word p : primes) {
            if (p > n / p) {
                return n;
            }
            if (p > 997) {
                break;
            }
            if (n % p == 0) {
                return p;
            }
        }
        return minimum_prime_factor(n);
    }
};

int main(int argc, char** argv) {
    const bool all_starts = argc == 3 && std::string_view(argv[2]) == "--all";
    if (argc != 2 && !all_starts) {
        return 2;
    }
    const Word bound = std::stoull(argv[1]);
    if (bound < 3 || bound > 100'000'000) {
        return 2;
    }
    const FactorTable factor_table(static_cast<std::uint32_t>(std::max(bound, Word(1000))));
    const auto unknown = std::numeric_limits<std::uint16_t>::max();
    const auto index = [all_starts](Word n) { return all_starts ? n : n / 2; };
    std::vector<std::uint16_t> lengths(index(bound) + 1, unknown);
    std::vector<Word> destinations(index(bound) + 1);
    std::vector<Word> histogram(1);
    Word completed = 0, unresolved = 0, maximum = 0, maximum_start = 0, longest_start = 0;
    unsigned longest = 0;

    const Word first = all_starts || bound % 2 != 0 ? bound : bound - 1;
    const Word last = all_starts ? 2 : 3;
    const Word stride = all_starts ? 1 : 2;
    for (Word start = first; start >= last; start -= stride) {
        Word n = start;
        unsigned length = 0;
        bool escaped = false;
        while (length < unknown) {
            if (n != start && n <= bound) {
                const auto cached = lengths[index(n)];
                if (cached == unknown) {
                    break;
                }
                length += cached;
                n = destinations[index(n)];
                break;
            }
            const Word p = factor_table.min_factor(n);
            if (p == n) {
                break;
            }
            if (p < 2 || n % p != 0 || n / p < p) {
                throw std::logic_error("invalid smallest factor");
            }
            const Word increment = n / p - 1;
            if (increment > std::numeric_limits<Word>::max() - n) {
                escaped = true;
                break;
            }
            n += increment;
            ++length;
        }
        if (escaped || length >= unknown || (n != start && n <= bound && lengths[index(n)] == unknown)) {
            ++unresolved;
            std::cout << "unresolved\t" << start << '\t' << n << '\t' << length << '\n';
            continue;
        }
        lengths[index(start)] = static_cast<std::uint16_t>(length);
        destinations[index(start)] = n;
        if (n >= maximum) {
            maximum = n;
            maximum_start = start;
        }
        if (length >= longest) {
            longest = length;
            longest_start = start;
        }
        if (histogram.size() <= length) {
            histogram.resize(length + 1);
        }
        ++histogram[length];
        ++completed;
    }

    for (unsigned j = 0; j < histogram.size(); ++j) {
        std::cout << "length\t" << j << '\t' << histogram[j] << '\n';
    }
    std::cout << "complete\t" << bound << '\t' << completed << '\t' << unresolved << '\t'
              << longest << '\t' << longest_start << '\t' << destinations[index(longest_start)]
              << '\t' << maximum << '\t' << maximum_start << '\n';
}
