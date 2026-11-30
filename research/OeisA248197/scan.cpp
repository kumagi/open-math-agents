#include <algorithm>
#include <atomic>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <thread>
#include <vector>

using u64 = std::uint64_t;

class PrimeStream {
    static constexpr u64 segment_size = 1 << 19;
    std::vector<unsigned char> marked;
    std::vector<u64> bases;
    u64 low = 3;
    u64 next_base = 3;
    u64 index = segment_size;
    bool emitted_two = false;

    void extend_bases(u64 end) {
        while (next_base <= end / next_base) {
            bool prime = true;
            for (u64 p : bases) {
                if (p > next_base / p) {
                    break;
                }
                if (next_base % p == 0) {
                    prime = false;
                    break;
                }
            }
            if (prime) {
                bases.push_back(next_base);
            }
            next_base += 2;
        }
    }

    void fill() {
        const u64 end = low + 2 * (segment_size - 1);
        extend_bases(end);
        std::fill(marked.begin(), marked.end(), 0);
        for (u64 p : bases) {
            u64 first = std::max(p * p, ((low + p - 1) / p) * p);
            if (first % 2 == 0) {
                first += p;
            }
            for (u64 i = (first - low) / 2; i < segment_size; i += p) {
                marked[i] = 1;
            }
        }
        index = 0;
    }

public:
    PrimeStream() : marked(segment_size) {
        fill();
    }

    u64 next() {
        if (!emitted_two) {
            emitted_two = true;
            return 2;
        }
        for (;;) {
            while (index < segment_size) {
                if (!marked[index++]) {
                    return low + 2 * (index - 1);
                }
            }
            low += 2 * segment_size;
            fill();
        }
    }
};

std::vector<u64> double_primes(u64 size) {
    PrimeStream indices, values;
    std::vector<u64> table(size + 1);
    u64 index = 0, prime = 0;
    for (u64 i = 1; i <= size; ++i) {
        const u64 target = indices.next();
        while (index < target) {
            prime = values.next();
            ++index;
        }
        table[i] = prime;
    }
    return table;
}

u64 least_witness(const std::vector<u64>& table, u64 n, bool skip_blocks) {
    const u64 size = table.size() - 1;
    const u64 cap = n <= 2 ? size : std::min(size, n * (n - 1) - 1);
    const u64 p = table[n];
    const u64 block = skip_blocks ? 64 : 1;
    for (u64 first = 1; first <= cap; first += block) {
        const u64 last = std::min(cap, first + block - 1);
        if (skip_blocks) {
            const u64 lower = (table[first] + p + last + n - 1) / (last + n);
            const u64 upper = (table[last] + p) / (first + n);
            if (lower > upper) {
                continue;
            }
        }
        for (u64 m = first; m <= last; ++m) {
            if ((table[m] + p) % (m + n) == 0) {
                return m;
            }
        }
    }
    return 0;
}

void write_table(const char* filename, u64 size) {
    const auto table = double_primes(size);
    std::ofstream stream(filename, std::ios::binary);
    stream.write(reinterpret_cast<const char*>(table.data()), table.size() * sizeof(u64));
    if (!stream) {
        throw std::runtime_error("could not write double-prime table");
    }
    std::cout << "table\t" << size << '\t' << table.back() << '\n';
}

std::vector<u64> read_table(const char* filename) {
    std::ifstream stream(filename, std::ios::binary | std::ios::ate);
    const auto bytes = stream.tellg();
    if (bytes <= 0 || bytes % sizeof(u64)) {
        throw std::runtime_error("invalid double-prime table");
    }
    std::vector<u64> table(bytes / sizeof(u64));
    stream.seekg(0);
    stream.read(reinterpret_cast<char*>(table.data()), bytes);
    if (!stream || table.size() < 2 || table[0] != 0 || table[1] != 3 ||
        !std::is_sorted(table.begin(), table.end())) {
        throw std::runtime_error("invalid double-prime table");
    }
    return table;
}

#ifndef A248197_LIBRARY_ONLY
int main(int argc, char** argv) {
    if (argc == 4 && std::string(argv[1]) == "table") {
        const u64 size = std::stoull(argv[2]);
        if (!size || size > 200000000) {
            return 2;
        }
        write_table(argv[3], size);
        return 0;
    }
    if (argc < 5 || argc > 7 || std::string(argv[1]) != "search") {
        std::cerr << "usage: scan table SIZE FILE or scan search FILE N THREADS [--direct | --from START]\n";
        return 2;
    }
    const auto table = read_table(argv[2]);
    const u64 n = std::stoull(argv[3]);
    const unsigned jobs = std::stoul(argv[4]);
    const bool direct = argc == 6 && std::string(argv[5]) == "--direct";
    const bool from = argc == 7 && std::string(argv[5]) == "--from";
    const u64 first = from ? std::stoull(argv[6]) : 1;
    if (!first || first > n || !n || n >= table.size() || n > 10000000 ||
        !jobs || jobs > 32 || (argc == 6 && !direct) || (argc == 7 && !from)) {
        return 2;
    }

    std::vector<u64> witness(n + 1);
    std::atomic<u64> next_n{first};
    std::vector<std::thread> threads;
    for (unsigned job = 0; job < jobs; ++job) {
        threads.emplace_back([&] {
            for (;;) {
                const u64 start = next_n.fetch_add(32, std::memory_order_relaxed);
                if (start > n) {
                    break;
                }
                for (u64 i = start; i <= std::min(n, start + 31); ++i) {
                    witness[i] = least_witness(table, i, !direct);
                }
            }
        });
    }
    for (auto& thread : threads) {
        thread.join();
    }
    u64 unresolved = 0, failures = 0, maximum = 0;
    for (u64 i = first; i <= n; ++i) {
        const u64 m = witness[i];
        if (!m) {
            if (i > 2 && i * (i - 1) <= table.size()) {
                ++failures;
                std::cout << "failure\t" << i << '\n';
            } else {
                ++unresolved;
                std::cout << "unresolved\t" << i << '\n';
            }
            continue;
        }
        maximum = std::max(maximum, m);
        std::cout << "witness\t" << i << '\t' << m << '\t' << (table[m]+table[i])/(m+i) << '\n';
    }
    std::cout << "complete\t" << n << '\t' << table.size() - 1 << '\t' << unresolved
              << '\t' << failures << '\t' << maximum << '\n';
}
#endif
