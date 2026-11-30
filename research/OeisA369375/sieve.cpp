#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Word = std::uint64_t;

Word power(Word base, Word exponent, Word modulus) {
    Word result = 1;
    while (exponent != 0) {
        if (exponent % 2 != 0) {
            result = result * base % modulus;
        }
        base = base * base % modulus;
        exponent /= 2;
    }
    return result;
}

std::vector<Word> smallest_prime_factors(Word limit) {
    std::vector<Word> smallest(limit + 1);
    for (Word p = 2; p <= limit; ++p) {
        if (smallest[p] != 0) {
            continue;
        }
        smallest[p] = p;
        for (Word multiple = p * p; multiple <= limit; multiple += p) {
            if (smallest[multiple] == 0) {
                smallest[multiple] = p;
            }
        }
    }
    return smallest;
}

Word order(Word base, Word p, const std::vector<Word>& smallest) {
    Word result = p - 1;
    for (Word remaining = p - 1; remaining > 1;) {
        const Word q = smallest[remaining];
        while (result % q == 0 && power(base, result / q, p) == 1) {
            result /= q;
        }
        do {
            remaining /= q;
        } while (remaining % q == 0);
    }
    return result;
}

Word logarithm(Word base, Word target, Word p, Word period) {
    if (target == 0 || power(target, period, p) != 1) {
        return period;
    }
    const Word block = static_cast<Word>(std::sqrt(static_cast<double>(period))) + 1;
    std::unordered_map<Word, Word> powers;
    powers.reserve(block);
    Word value = 1;
    for (Word step = 0; step < block && step < period; ++step) {
        powers.emplace(value, step);
        value = value * base % p;
    }
    const Word inverse_block = power(base, (period - block % period) % period, p);
    for (Word step = 0; step * block < period; ++step) {
        const auto it = powers.find(target);
        if (it != powers.end()) {
            return (step * block + it->second) % period;
        }
        target = target * inverse_block % p;
    }
    throw std::logic_error("no logarithm found for a subgroup member");
}

int main(int argc, char** argv) {
    if (argc != 4) {
        return 2;
    }
    const Word n = std::stoull(argv[1]);
    const Word last_k = std::stoull(argv[2]);
    const Word bound = std::stoull(argv[3]);
    if (n < 6 || n > 32 || n % 2 != 0 || last_k < 2 || last_k > 10'000'000 ||
        bound < 3 || bound > 10'000'000) {
        return 2;
    }

    const Word span = Word(1) << n;
    const auto smallest = smallest_prime_factors(bound);
    std::vector<Word> divisors(last_k + 1);
    Word rules = 0;
    for (Word p = 3; p <= bound; p += 2) {
        if (smallest[p] != p) {
            continue;
        }
        const Word base = power(2, span, p);
        const Word target = (base + p - 2) % p;
        const Word period = order(base, p, smallest);
        const Word residue = logarithm(base, target, p, period);
        if (residue == period) {
            continue;
        }
        if (power(base, residue, p) != target) {
            throw std::logic_error("logarithm verification failed");
        }
        ++rules;
        const Word start = residue >= 2 ? residue : residue + period;
        for (Word k = start; k <= last_k; k += period) {
            if (divisors[k] == 0) {
                divisors[k] = p;
            }
        }
    }

    Word survivor_count = 0;
    for (Word k = 2; k <= last_k; ++k) {
        if (divisors[k] == 0) {
            ++survivor_count;
            std::cout << "candidate\t" << n << '\t' << k << '\n';
        } else {
            std::cout << "divisor\t" << n << '\t' << k << '\t' << divisors[k] << '\n';
        }
    }
    std::cout << "complete\t" << n << '\t' << last_k << '\t' << bound << '\t'
              << rules << '\t' << survivor_count << '\n';
}
