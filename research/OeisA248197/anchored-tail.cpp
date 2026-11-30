#define A248197_RANK_LIBRARY_ONLY
#include "audit-ranks.cpp"

#include <primesieve.hpp>

struct Pending {
    u64 n, value, cap;
};

// The estimate only chooses the argument of an exact prime count.
u64 prime_anchor(u64 rank) {
    if (rank < 6) {
        return primesieve::nth_prime(rank);
    }
    const long double log_rank = std::log(static_cast<long double>(rank));
    const long double log_log_rank = std::log(log_rank);
    const auto guess = static_cast<u64>(rank *
        (log_rank + log_log_rank - 1 + (log_log_rank - 2)/log_rank));
    const u64 count = prime_count(guess);
    const auto difference = static_cast<std::int64_t>(rank) - static_cast<std::int64_t>(count);
    const u64 value = difference > 0 ? primesieve::nth_prime(difference, guess)
                                    : primesieve::nth_prime(difference-1, guess+1);
    if (prime_count(value) != rank || !prime_test(value)) {
        throw std::runtime_error("exact anchor check failed");
    }
    return value;
}

#ifndef A248197_ANCHORED_LIBRARY_ONLY
int main(int argc, char** argv) {
    if (argc != 5) {
        return 2;
    }
    primesieve::set_num_threads(1);
    const auto table = read_table(argv[1]);
    std::ifstream input(argv[2]);
    const u64 start = std::stoull(argv[3]), limit = std::stoull(argv[4]);
    if (!input || start < 2 || limit < start || limit > 1000000000000) {
        return 2;
    }
    std::vector<Pending> pending;
    for (u64 n; input >> n;) {
        if (n <= 2 || n >= table.size() || n*(n-1) <= start) {
            return 2;
        }
        pending.push_back({n, table[n], std::min(limit, n*(n-1)-1)});
    }
    if (!input.eof() || pending.empty()) {
        return 2;
    }
    u64 rank = prime_anchor(start-1);
    u64 value = prime_anchor(rank);
    std::cout << "anchor\t" << start-1 << '\t' << rank << '\t' << value << std::endl;
    primesieve::iterator indices(rank+1), values(value+1);
    std::vector<u64> block(4096);
    u64 last = start-1, next_progress = start;
    for (u64 first = start; first <= limit && !pending.empty(); first += block.size()) {
        last = std::min(limit, first + block.size() - 1);
        for (u64 m = first; m <= last; ++m) {
            const auto needed = indices.next_prime();
            while (rank < needed) {
                value = values.next_prime();
                ++rank;
            }
            block[m-first] = value;
        }
        auto it = pending.begin();
        while (it != pending.end()) {
            if (it->cap < first) {
                std::cout << "unresolved\t" << it->n << '\t' << it->cap << std::endl;
                it = pending.erase(it);
                continue;
            }
            const u64 hi = std::min(last, it->cap);
            const u64 n = it->n;
            const u64 p = it->value;
            u64 witness = 0;
            if ((block[0]+p+hi+n-1)/(hi+n) <= (block[hi-first]+p)/(first+n)) {
                for (u64 sub = first; sub <= hi && !witness; sub += 64) {
                    const u64 end = std::min(hi, sub+63);
                    if ((block[sub-first]+p+end+n-1)/(end+n) > (block[end-first]+p)/(sub+n)) {
                        continue;
                    }
                    for (u64 m = sub; m <= end; ++m) {
                        if ((block[m-first]+p) % (m+n) == 0) {
                            witness = m;
                            break;
                        }
                    }
                }
            }
            if (witness) {
                std::cout << "witness\t" << n << '\t' << witness << '\t'
                          << (block[witness-first]+p)/(witness+n) << std::endl;
                it = pending.erase(it);
            } else {
                ++it;
            }
        }
        if (last >= next_progress) {
            std::cout << "progress\t" << last << '\t' << pending.size() << std::endl;
            next_progress = last + 10000000;
        }
    }
    for (const auto& p : pending) {
        std::cout << "unresolved\t" << p.n << '\t' << p.cap << '\n';
    }
    std::cout << "complete\t" << start << '\t' << last << '\t' << rank << '\t' << value << '\n';
}
#endif
