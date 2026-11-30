#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string_view>
#include <unordered_map>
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

void factor(Word n, std::vector<Word>& factors) {
    if (n == 1) {
        return;
    }
    for (Word p : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}) {
        if (n % p == 0) {
            factors.push_back(p);
            do {
                n /= p;
            } while (n % p == 0);
        }
    }
    if (n == 1) {
        return;
    }
    if (is_prime(n)) {
        factors.push_back(n);
        return;
    }
    const Word divisor = rho_split(n);
    factor(divisor, factors);
    factor(n / divisor, factors);
}

class Factors {
    std::unordered_map<Word, std::vector<Word>> cache;

public:
    const std::vector<Word>& of(Word n) {
        auto [it, fresh] = cache.try_emplace(n);
        if (fresh) {
            auto& list = it->second;
            factor(n, list);
            std::sort(list.begin(), list.end());
            list.erase(std::unique(list.begin(), list.end()), list.end());
            for (Word p : list) {
                if (n % p != 0 || !is_prime(p)) {
                    throw std::logic_error("invalid prime factor");
                }
                do {
                    n /= p;
                } while (n % p == 0);
            }
            if (n != 1) {
                throw std::logic_error("factorization did not cover the offset");
            }
        }
        return it->second;
    }
};

Word next_hit(Word index, Word prime, bool odd) {
    const Word modulus = 2 * prime;
    const Word residue = odd ? prime + 2 : 0;
    const Word current = index % modulus;
    const Word gap = residue > current ? residue - current : modulus - (current - residue);
    return index + gap;
}

struct Statistics {
    Word horizon;
    Word events = 1;
    Word records = 1;
    Word highest = 2;
    Word unaligned = 0;
    Word non_twins = 0;

    void jump(Word index, Word previous, Word difference) {
        ++events;
        if (difference <= highest) {
            return;
        }
        highest = difference;
        ++records;
        const bool aligned = index == difference + 2 && previous == 2 * difference;
        const bool twin = is_prime(difference) && is_prime(difference - 2);
        if (difference > 5) {
            unaligned += !aligned;
            non_twins += !twin;
        }
        std::cout << "record\t" << index << '\t' << difference << '\t' << previous << '\t'
                  << previous + difference << '\t' << aligned << '\t' << twin << '\n';
    }

    void finish(Word term) const {
        std::cout << "complete\t" << horizon << '\t' << term << '\t' << events << '\t'
                  << records << '\t' << highest << '\t' << unaligned << '\t' << non_twins << '\n';
    }
};

int main(int argc, char** argv) {
    const bool direct = argc == 3 && std::string_view(argv[2]) == "--direct";
    if (argc != 2 && !direct) {
        return 2;
    }
    const Word horizon = std::stoull(argv[1]);
    if (horizon < 2 || horizon > 2'000'000'000'000'000'000ULL) {
        return 2;
    }
    Statistics stats{horizon};
    Word a = 4;
    std::cout << "record\t2\t2\t2\t4\t0\t0\n";
    if (direct) {
        for (Word n = 3; n <= horizon; ++n) {
            const Word difference = std::gcd(n % 2 == 0 ? n : n - 2, a);
            if (difference > 1) {
                stats.jump(n, a, difference);
            }
            a += difference;
        }
        stats.finish(a);
        return 0;
    }

    Word index = 2;
    Factors factors;
    while (index < horizon) {
        const Word offset = a - index - 1;
        if (offset == 0 || offset % 2 == 0 || a > 3 * index) {
            throw std::logic_error("recurrence left its parity or size bound");
        }
        Word next = horizon + 1;
        for (Word p : factors.of(offset)) {
            next = std::min(next, next_hit(index, p, false));
        }
        for (Word p : factors.of(offset + 2)) {
            next = std::min(next, next_hit(index, p, true));
        }
        if (next > horizon) {
            a += horizon - index;
            break;
        }
        const Word previous = a + next - index - 1;
        const Word difference = std::gcd(next % 2 == 0 ? next : next - 2, previous);
        if (difference < 2) {
            throw std::logic_error("next-hit calculation disagrees with the unshifted gcd");
        }
        stats.jump(next, previous, difference);
        a = previous + difference;
        index = next;
    }
    stats.finish(a);
}
