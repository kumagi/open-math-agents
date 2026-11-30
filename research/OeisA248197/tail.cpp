#define A248197_LIBRARY_ONLY
#include "scan.cpp"

#include <array>

struct Pending {
    u64 n, prime, cap;
};

int main(int argc, char** argv) {
    if (argc != 5 && argc != 6) {
        std::cerr << "usage: tail TABLE UNRESOLVED START CAP [BLOCK]\n";
        return 2;
    }
    const auto table = read_table(argv[1]);
    const u64 start = std::stoull(argv[3]), limit = std::stoull(argv[4]);
    const u64 block_size = argc == 6 ? std::stoull(argv[5]) : 64;
    if (start != table.size() || limit < start || limit > 2000000000 ||
        !block_size || block_size > 65536) {
        return 2;
    }
    std::ifstream input(argv[2]);
    if (!input) {
        return 2;
    }
    std::vector<Pending> pending;
    u64 n;
    while (input >> n) {
        if (n <= 2 || n >= table.size() || n*(n-1) <= start) {
            return 2;
        }
        pending.push_back({n, table[n], std::min(limit, n*(n-1)-1)});
    }
    if (!input.eof() || pending.empty()) {
        return 2;
    }

    PrimeStream indices, values;
    u64 rank = 0, value = 0;
    auto next_double_prime = [&] {
        const u64 needed = indices.next();
        while (rank < needed) {
            value = values.next();
            ++rank;
        }
        return value;
    };
    for (u64 m = 1; m < start; ++m) {
        if (next_double_prime() != table[m]) {
            throw std::runtime_error("recreated double-prime prefix disagrees");
        }
    }
    std::vector<u64> block(block_size);
    u64 stop = start - 1, next_progress = start;
    for (u64 first = start; first <= limit && !pending.empty(); first += block.size()) {
        const u64 last = std::min(limit, first + block.size() - 1);
        for (u64 m = first; m <= last; ++m) {
            block[m-first] = next_double_prime();
        }
        stop = last;
        auto it = pending.begin();
        while (it != pending.end()) {
            if (it->cap < first) {
                std::cout << "unresolved\t" << it->n << '\t' << it->cap << '\n';
                it = pending.erase(it);
                continue;
            }
            const u64 hi = std::min(last, it->cap);
            const u64 n = it->n;
            const u64 p = it->prime;
            const u64 min_quotient = (block[0]+p+hi+n-1)/(hi+n);
            const u64 max_quotient = (block[hi-first]+p)/(first+n);
            u64 witness = 0;
            if (min_quotient <= max_quotient) {
                for (u64 sub = first; sub <= hi && !witness; sub += 64) {
                    const u64 end = std::min(hi, sub+63);
                    if (block_size > 64 &&
                        (block[sub-first]+p+end+n-1)/(end+n) >
                            (block[end-first]+p)/(sub+n)) {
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
        if (first >= next_progress) {
            std::cout << "progress\t" << last << '\t' << pending.size() << std::endl;
            next_progress = first + 10000000;
        }
    }
    for (const auto& p : pending) {
        std::cout << "unresolved\t" << p.n << '\t' << p.cap << '\n';
    }
    std::cout << "complete\t" << stop << '\n';
}
