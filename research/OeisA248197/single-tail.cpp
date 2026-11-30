#define A248197_ANCHORED_LIBRARY_ONLY
#include "anchored-tail.cpp"

// Each block starts at a certified rank pair. Obtaining its right endpoint by
// exact nth-prime advancement permits skipping blocks whose endpoint interval
// cannot contain the required integer quotient.
int main(int argc, char** argv) {
    if (argc != 6) {
        return 2;
    }
    const auto table = read_table(argv[1]);
    const u64 n = std::stoull(argv[2]), start = std::stoull(argv[3]);
    const u64 limit = std::stoull(argv[4]), block_size = std::stoull(argv[5]);
    if (n <= 2 || n >= table.size() || start < 2 || limit < start ||
        limit >= n*(n-1) || limit > 1000000000000) {
        return 2;
    }
    primesieve::set_num_threads(1);
    const u64 qn = table[n];
    u64 m = start-1;
    u64 inner = prime_anchor(m), outer = prime_anchor(inner);
    std::cout << "anchor\t" << m << '\t' << inner << '\t' << outer << std::endl;
    while (m < limit) {
        const u64 denominator = m+n;
        const u64 remainder = (outer+qn) % denominator;
        const u64 margin = std::min(remainder, denominator-remainder);
        // The margin only selects the trial block size. The exact endpoints
        // certify whether it is safe to omit the interior.
        const u64 step = block_size ? block_size :
            std::clamp<u64>(margin/1600, 100000, 10000000);
        const u64 right = m + std::min(step, limit-m);
        const u64 next_inner = primesieve::nth_prime(static_cast<std::int64_t>(right-m), inner);
        const u64 next_outer = primesieve::nth_prime(static_cast<std::int64_t>(next_inner-inner), outer);
        const u64 min_quotient = (outer+1+qn+right+n-1)/(right+n);
        const u64 max_quotient = (next_outer+qn)/(m+1+n);
        const bool maybe = min_quotient <= max_quotient;
        std::cout << "block\t" << m << '\t' << right << '\t' << inner << '\t'
                  << outer << '\t' << next_inner << '\t' << next_outer << '\t'
                  << int(maybe) << std::endl;
        if (maybe) {
            primesieve::iterator indices(inner+1), values(outer+1);
            u64 j = inner, qm = outer;
            for (u64 k = m+1; k <= right; ++k) {
                const u64 target = indices.next_prime();
                while (j < target) {
                    qm = values.next_prime();
                    ++j;
                }
                if ((qm+qn) % (k+n) == 0) {
                    std::cout << "witness\t" << n << '\t' << k << '\t'
                              << (qm+qn)/(k+n) << '\n';
                    std::cout << "complete\t" << start << '\t' << k << '\t'
                              << j << '\t' << qm << '\n';
                    return 0;
                }
            }
            if (j != next_inner || qm != next_outer) {
                throw std::runtime_error("nth prime and iterator endpoints disagree");
            }
        }
        m = right;
        inner = next_inner;
        outer = next_outer;
    }
    std::cout << "unresolved\t" << n << '\t' << limit << '\n';
    std::cout << "complete\t" << start << '\t' << m << '\t' << inner << '\t'
              << outer << '\n';
}
