#define LUCKY_SIEVE_LIBRARY_ONLY
#define LUCKY_USE_WORDS
#include "sieve.cpp"

#include <cstdlib>

uint16_t difference(uint16_t a, uint16_t b) {
    return static_cast<uint16_t>(std::abs(int(a)-int(b)));
}

int main(int argc, char** argv) {
    if (argc != 4) {
        return 2;
    }
    const auto odd_count = std::stoul(argv[1]);
    const auto length = std::stoul(argv[2]);
    const auto work_limit = std::stoul(argv[3]);
    if (length < 4 || odd_count < length || odd_count > (1UL<<31)
        || work_limit < 1 || work_limit >= length) {
        return 2;
    }
    auto lucky = lucky_prefix(static_cast<uint32_t>(odd_count), static_cast<uint32_t>(length));
#ifdef LUCKY_REPORT_DYADIC
    const auto max_stride = (length-1)/4;
    if ((length-1)%4 || max_stride < 2 || max_stride > (1UL<<25)
        || (max_stride & (max_stride-1)) != 0) {
        return 2;
    }
    const unsigned power = static_cast<unsigned>(
        std::numeric_limits<unsigned long>::digits-1-__builtin_clzl(max_stride));
    if (check_dyadic(lucky, power) != 0) {
        return 1;
    }
#endif
    std::cout << "input\t" << length << '\t' << lucky.back() << std::endl;
    lucky[0] = 2;
    lucky[2] = 5;
    std::vector<uint16_t> row(length-1);
    for (std::size_t j = 0; j < row.size(); ++j) {
        if (lucky[j+1] < lucky[j] || lucky[j+1]-lucky[j] > UINT16_MAX) {
            throw std::runtime_error("invalid first difference");
        }
        row[j] = static_cast<uint16_t>(lucky[j+1]-lucky[j]);
        if (j > 0 && row[j]%2 != 0) {
            throw std::runtime_error("positive column expected an even first difference");
        }
    }
    std::vector<uint32_t>().swap(lucky);
    for (std::size_t depth = 1; depth <= work_limit; ++depth) {
        if (row[0] != 1) {
            std::cout << "counterexample\t" << depth << '\t' << row[0] << std::endl;
            return 1;
        }
        if (depth >= 2 && (depth & (depth-1)) == 0 && 3*depth < row.size()) {
            auto end = row.begin()+static_cast<std::ptrdiff_t>(3*depth+1);
            auto max = std::max_element(row.begin()+1, end);
            std::cout << "dyadic-height\t" << depth << '\t' << (max-row.begin())
                      << '\t' << *max << std::endl;
        }
        const auto tail = std::max_element(row.begin()+1, row.end());
        if (tail != row.end() && (depth == 1 || depth % 32 == 0)) {
            std::cout << "tail-height\t" << depth << '\t' << (tail-row.begin())
                      << '\t' << *tail << std::endl;
        }
        if (tail == row.end() || *tail <= 2) {
            std::cout << "converged\t" << depth << '\t' << row.size() << '\t'
                      << length-1 << std::endl;
            return 0;
        }
        for (std::size_t j = 0; j+1 < row.size(); ++j) {
            row[j] = difference(row[j], row[j+1]);
        }
        row.pop_back();
    }
    std::cout << "partial\t" << work_limit << '\n';
}
