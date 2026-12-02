#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;
#ifndef TERNARY_LIMB_DIGITS
#define TERNARY_LIMB_DIGITS 40
#endif
constexpr unsigned split = TERNARY_LIMB_DIGITS;
constexpr unsigned frontier_depth = 8;
static_assert(split == 36 || split == 40);

constexpr Word power_of_three(unsigned power) {
    Word value = 1;
    for (unsigned i = 0; i < power; ++i) {
        value *= 3;
    }
    return value;
}
constexpr Word radix = power_of_three(split);
constexpr Wide reciprocal = ~Wide{0}/radix;

// Compute the upper 128 bits of the full 256-bit product of a and b.
Wide high_product(Wide a, Wide b) {
    const Word al = static_cast<Word>(a), ah = static_cast<Word>(a >> 64);
    const Word bl = static_cast<Word>(b), bh = static_cast<Word>(b >> 64);
    const Wide p00 = Wide{al}*bl, p01 = Wide{al}*bh;
    const Wide p10 = Wide{ah}*bl, p11 = Wide{ah}*bh;
    const Wide carry = (p00 >> 64) + static_cast<Word>(p01) + Wide{static_cast<Word>(p10)};
    return p11 + (p01 >> 64) + (p10 >> 64) + (carry >> 64);
}

struct DivMod {
    Wide quotient;
    Word remainder;
};

// reciprocal = floor(2^128/radix). The estimated quotient is exact or one low.
DivMod divmod(Wide x) {
    Wide quotient = high_product(x, reciprocal);
    Wide remainder = x-quotient*radix;
    if (remainder >= radix) {
        ++quotient;
        remainder -= radix;
    }
    return {quotient, static_cast<Word>(remainder)};
}

struct Residue {
    Word low;
    Word high;
};

Residue multiply(Residue a, Residue b) {
    const DivMod main = divmod(Wide{a.low}*b.low);
    const Wide crossing = main.quotient + Wide{a.low}*b.high + Wide{a.high}*b.low;
    return {main.remainder, divmod(crossing).remainder};
}

bool has_two(Word digits) {
    for (; digits; digits /= 3) {
        if (digits % 3 == 2) {
            return true;
        }
    }
    return false;
}

struct Search {
    Word limit;
    std::array<Word, split+1> powers{};
    std::array<Residue, split+1> period_powers{};
    std::array<Residue, split> period_squares{};
    std::array<Word, split+1> visited{};
    Word survivors = 0;

    explicit Search(Word bound) : limit(bound) {
        powers[0] = 1;
        for (unsigned k = 1; k <= split; ++k) {
            powers[k] = 3*powers[k-1];
        }
        if (powers[split] != radix) {
            throw std::runtime_error("unexpected radix");
        }
        period_powers[1] = {4,0};
        for (unsigned k = 1; k < split; ++k) {
            if (period_powers[k].low % powers[k+1] != 1+powers[k]) {
                throw std::runtime_error("unexpected period increment");
            }
            period_squares[k] = multiply(period_powers[k], period_powers[k]);
            period_powers[k+1] = multiply(period_squares[k], period_powers[k]);
        }
    }

    template<class Visitor>
    void children(unsigned k, Word r, Residue value, Visitor visit) {
        const Word period = 2*powers[k-1];
        const Word current = ((value.low-1)/powers[k])%3;
        const Word slope = value.low%3;
        if (current != 2) {
            visit(k+1, r, value);
        }
        if (period <= limit-r && (current+slope)%3 != 2) {
            visit(k+1, r+period, multiply(value, period_powers[k]));
        }
        if (period <= (limit-r)/2 && (current+2*slope)%3 != 2) {
            visit(k+1, r+2*period, multiply(value, period_squares[k]));
        }
    }

    void check_leaf(unsigned k, Word exponent, Residue value) {
        if (!has_two((value.low-1)/powers[k]) && !has_two(value.high)) {
            std::cout << "survivor\t" << exponent << '\t' << value.low-1 << '\t' << value.high << '\n';
            ++survivors;
        }
    }

    void descend(unsigned k, Word r, Residue value) {
        ++visited[k];
        const Word period = 2*powers[k-1];
        if (k == split || period > limit) {
            check_leaf(k, r, value);
            // At depth 40 the next threefold period exceeds the bound. At most
            // one further exponent of the present class fits in the interval.
            if (period <= limit-r) {
                check_leaf(k, r+period, multiply(value, period_powers[k]));
            }
            return;
        }
        children(k, r, value, [&](unsigned depth, Word child, Residue child_value) {
            descend(depth, child, child_value);
        });
    }

    struct Seed {
        Word exponent;
        Residue value;
    };

    void collect_frontier(unsigned k, Word r, Residue value, std::vector<Seed>& frontier) {
        if (k == frontier_depth) {
            frontier.push_back({r,value});
            return;
        }
        children(k, r, value, [&](unsigned depth, Word child, Residue child_value) {
            collect_frontier(depth, child, child_value, frontier);
        });
    }

    void run_shard(unsigned shard, unsigned shards) {
        if (shards == 1) {
            descend(1,0,{1,0});
            descend(1,1,{2,0});
            return;
        }
        std::vector<Seed> frontier;
        collect_frontier(1,0,{1,0},frontier);
        collect_frontier(1,1,{2,0},frontier);
        if (frontier.size() != (1U << frontier_depth)) {
            throw std::runtime_error("incomplete shared frontier");
        }
        const std::size_t first = shard*frontier.size()/shards;
        const std::size_t last = (shard+1)*frontier.size()/shards;
        std::cout << "shard\t" << shard << '\t' << shards << '\t' << frontier_depth << '\n';
        for (auto i = first; i < last; ++i) {
            const Seed seed = frontier[i];
            descend(frontier_depth, seed.exponent, seed.value);
        }
    }
};

#ifndef TERNARY_LIBRARY_ONLY
int main(int argc, char** argv) {
    if (argc != 2 && argc != 4) {
        return 2;
    }
    const auto limit = std::stoull(argv[1]);
    const auto shard = argc == 4 ? std::stoul(argv[2]) : 0;
    const auto shards = argc == 4 ? std::stoul(argv[3]) : 1;
    const Word maximum = split == 40 ? 10000000000000000000ULL : 10000000000000000ULL;
    if (limit == 0 || limit > maximum || shards < 1 || shards > (1U << frontier_depth)
        || shard >= shards || ((1U << frontier_depth)%shards != 0)
        || (shards > 1 && limit < 2*power_of_three(frontier_depth-1)-1)) {
        return 2;
    }
    Search search(limit);
    search.run_shard(static_cast<unsigned>(shard), static_cast<unsigned>(shards));
    for (unsigned k = 1; k <= split; ++k) {
        if (search.visited[k]) {
            std::cout << "nodes\t" << k << '\t' << search.visited[k] << '\n';
        }
    }
    std::cout << "complete\t" << limit << '\t' << 2*split << '\t' << search.survivors << '\n';
}
#endif
