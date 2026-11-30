#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

#ifdef LUCKY_USE_WORDS
#include "block-rank.hpp"
using RankTree = BlockRankTree;
#else
// Positions index the odd integers. The tree stores counts of live positions.
class RankTree {
    std::vector<uint32_t> counts;
    uint32_t highest;

public:
    explicit RankTree(uint32_t size)
        : counts(static_cast<std::size_t>(size)+1), highest(1) {
        for (uint32_t i = 1; i <= size; ++i) {
            counts[i] = i & -i;
        }
        while (highest <= size/2) {
            highest *= 2;
        }
    }

    uint32_t select(uint32_t rank) const {
        uint32_t i = 0;
        for (uint32_t jump = highest; jump; jump >>= 1) {
            const uint32_t next = i+jump;
            if (next < counts.size() && counts[next] < rank) {
                rank -= counts[next];
                i = next;
            }
        }
        return i+1;
    }

    void erase_every(uint32_t stride, uint32_t size) {
        for (uint32_t rank = size/stride*stride; rank; rank -= stride) {
            erase(rank);
        }
    }

    void append_rest(std::vector<uint32_t>& output, uint32_t requested) const {
        for (auto rank = static_cast<uint32_t>(output.size())+1; rank <= requested; ++rank) {
            output.push_back(2*(select(rank)-1)+1);
        }
    }

private:
    void erase(uint32_t rank) {
        for (uint32_t i = select(rank); i < counts.size(); i += i & -i) {
            --counts[i];
        }
    }
};
#endif

std::vector<uint32_t> lucky_prefix(uint32_t odd_count, uint32_t requested) {
    RankTree tree(odd_count);
    std::vector<uint32_t> lucky;
    lucky.reserve(requested);
    lucky.push_back(1);
    uint32_t live = odd_count;
    while (lucky.size() < requested) {
        if (lucky.size() >= live) {
            throw std::runtime_error("the odd prefix is too short");
        }
        const uint32_t pivot = 2*(tree.select(static_cast<uint32_t>(lucky.size())+1)-1)+1;
        lucky.push_back(pivot);
        if (pivot > live) {
            if (requested > live) {
                throw std::runtime_error("the odd prefix is too short");
            }
            tree.append_rest(lucky, requested);
            break;
        }
        tree.erase_every(pivot, live);
        live -= live/pivot;
    }
    return lucky;
}

uint32_t inverse_rank(const std::vector<uint32_t>& values, uint32_t index) {
    // Steps whose stride is initially larger than index+1 act trivially.
    auto it = std::upper_bound(values.begin()+1, values.end(), index+1);
    while (it != values.begin()+1) {
        const uint32_t stride = *--it;
        index += index/(stride-1);
    }
    return 2*index+1;
}

int check_dyadic(const std::vector<uint32_t>& values, unsigned max_power) {
    const auto last = static_cast<uint32_t>(values.size()-1);
    const std::array<uint32_t,9> expected{1,3,7,9,13,15,21,25,31};
    if (!std::equal(expected.begin(), expected.end(), values.begin())) {
        throw std::runtime_error("lucky prefix does not match the controls");
    }
    uint32_t inverse_checks = 0;
    for (uint32_t index = 0; index <= last; index += std::max<uint32_t>(1,last/256)) {
        if (inverse_rank(values,index) != values[index]) {
            throw std::runtime_error("inverse-rank verification failed");
        }
        ++inverse_checks;
    }
    std::cout << "lucky-prefix\t" << last+1 << '\t' << values.back() << '\t'
              << inverse_checks << '\n';
    const auto modified = [&](uint32_t i) { return i == 2 ? 5U : values[i]; };
    for (uint32_t stride = 2; stride <= (1U<<max_power); stride *= 2) {
        uint32_t equal_run = 0, max_run = 0, start = 0, mismatches = 0;
        for (uint32_t i = 1; i <= 3*stride; ++i) {
            if (modified(i+stride)%4 == modified(i)%4) {
                ++equal_run;
                if (equal_run > max_run) {
                    max_run = equal_run;
                    start = i+1-equal_run;
                }
            } else {
                ++mismatches;
                equal_run = 0;
            }
        }
        std::cout << "stride\t" << stride << '\t' << max_run << '\t' << start << '\t'
                  << mismatches << '\n';
        if (max_run > stride) {
            return 1;
        }
    }
    return 0;
}

#ifndef LUCKY_SIEVE_LIBRARY_ONLY
int main(int argc, char** argv) {
    if (argc != 3) {
        return 2;
    }
    const unsigned long odd_count = std::stoul(argv[1]), max_power = std::stoul(argv[2]);
    if (max_power < 1 || max_power > 25 || odd_count < 4*(1UL<<max_power)+1 ||
        odd_count > (1UL<<31)) {
        return 2;
    }
    const uint32_t last = 4U*(1U<<max_power);
    auto values = lucky_prefix(static_cast<uint32_t>(odd_count), last+1);
    return check_dyadic(values, static_cast<unsigned>(max_power));
}
#endif
