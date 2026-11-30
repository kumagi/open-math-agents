#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <numeric>
#include <vector>

using u64 = std::uint64_t;
using u128 = __uint128_t;
constexpr unsigned part_bits = 14;
constexpr u64 part_mask = (u64{1} << part_bits) - 1;

u64 capped_power(u64 base, unsigned exponent, u64 limit) {
    u64 value = 1;
    for (unsigned i = 0; i < exponent; ++i) {
        if (value > limit / base) {
            return limit + 1;
        }
        value *= base;
    }
    return value;
}

u64 integer_root(u64 limit, unsigned exponent) {
    u64 lo = 1;
    u64 hi = limit;
    while (lo < hi) {
        const u64 mid = lo + (hi - lo + 1) / 2;
        if (capped_power(mid, exponent, limit) <= limit) {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    return lo;
}

u64 square_root(u64 n) {
    u64 root = std::sqrt(static_cast<long double>(n));
    while (u128(root + 1) * (root + 1) <= n) {
        ++root;
    }
    while (u128(root) * root > n) {
        --root;
    }
    return root;
}

std::vector<bool> squarefree_table(u64 limit) {
    std::vector<bool> squarefree(limit + 1, true);
    for (u64 i = 2; i * i <= limit; ++i) {
        for (u64 multiple = i * i; multiple <= limit; multiple += i * i) {
            squarefree[multiple] = false;
        }
    }
    return squarefree;
}

struct WidthSummary {
    u64 count = 0;
    u64 first = 0;
    u64 last = 0;
};

int main(int argc, char** argv) {
    if (argc != 4) {
        std::fputs("usage: scan OFFSET_LIMIT EXPONENT MAX_WIDTH\n", stderr);
        return 2;
    }
    const u64 limit = std::strtoull(argv[1], nullptr, 10);
    const unsigned exponent = std::strtoul(argv[2], nullptr, 10);
    const unsigned max_width = std::strtoul(argv[3], nullptr, 10);
    if (limit < 1 || limit > 1000000000000000ULL || exponent < 2 ||
        exponent > 64 || max_width < 1 || max_width > 32) {
        std::fputs("limit, exponent, or width outside supported range\n", stderr);
        return 2;
    }

    const u64 ceiling = limit + max_width;
    const u64 max_d = integer_root(limit, exponent);
    if (max_d > part_mask) {
        std::fputs("simple-part range exceeds the packed representation\n", stderr);
        return 2;
    }
    const u64 max_b = integer_root(ceiling, 3);
    const auto squarefree = squarefree_table(std::max(max_d, max_b));
    std::vector<u64> minimum_offset(max_d + 1);
    std::vector<u64> candidates;
    for (u64 d = 1; d <= max_d; ++d) {
        if (!squarefree[d]) {
            continue;
        }
        minimum_offset[d] = capped_power(d, exponent, limit);
        for (u64 b = 1; b <= max_b; ++b) {
            const u64 coefficient = d * b * b * b;
            if (coefficient > ceiling) {
                break;
            }
            if (!squarefree[b] || std::gcd(d, b) != 1) {
                continue;
            }
            const u64 first_a = square_root(minimum_offset[d] / coefficient) + 1;
            const u64 last_a = square_root(ceiling / coefficient);
            for (u64 a = first_a; a <= last_a; ++a) {
                if (std::gcd(d, a) == 1) {
                    const u64 n = coefficient * a * a;
                    candidates.push_back((n << part_bits) | d);
                }
            }
        }
    }

    std::sort(candidates.begin(), candidates.end());
    std::vector<WidthSummary> summaries(max_width + 1);
    std::array<u64, 32> recent{};
    u64 previous = 0;
    unsigned run_length = 0;
    for (const u64 entry : candidates) {
        const u64 n = entry >> part_bits;
        const u64 d = entry & part_mask;
        if (n == previous) {
            std::fputs("duplicate squarefull decomposition\n", stderr);
            return 1;
        }
        if (n != previous + 1) {
            run_length = 0;
        }
        recent[n % recent.size()] = minimum_offset[d];
        run_length = std::min(run_length + 1, max_width);
        u64 threshold = 0;
        for (unsigned width = 1; width <= run_length; ++width) {
            threshold = std::max(threshold, recent[(n + 1 - width) % recent.size()]);
            const u64 offset = n - width;
            if (offset < threshold || offset > limit) {
                continue;
            }
            auto& summary = summaries[width];
            if (summary.count == 0) {
                summary.first = offset;
            }
            ++summary.count;
            summary.last = offset;
            if (width >= 3) {
                std::printf("exception\t%u\t%llu\n", width, (unsigned long long)offset);
            }
        }
        previous = n;
    }
    std::printf("complete\t%llu\t%u\t%u\t%llu\n",
                (unsigned long long)limit, exponent, max_width,
                (unsigned long long)candidates.size());
    for (unsigned width = 1; width <= max_width; ++width) {
        const auto& row = summaries[width];
        std::printf("width\t%u\t%llu\t%llu\t%llu\n", width,
                    (unsigned long long)row.count, (unsigned long long)row.first,
                    (unsigned long long)row.last);
    }
}
