#define A248197_LIBRARY_ONLY
#include "scan.cpp"

#include <cmath>

u64 exact_root(u64 n) {
    u64 s = std::sqrt(static_cast<long double>(n));
    while ((s+1) <= n/(s+1)) {
        ++s;
    }
    while (s > n/s) {
        --s;
    }
    return s;
}

bool prime_test(u64 n) {
    if (n < 2 || n % 2 == 0) {
        return n == 2;
    }
    for (u64 p = 3; p <= n/p; p += 2) {
        if (n % p == 0) {
            return false;
        }
    }
    return true;
}

u64 prime_count(u64 n) {
    if (n < 2) {
        return 0;
    }
    const u64 s = exact_root(n);
    std::vector<u64> small(s+1), large(s+1);
    for (u64 i = 1; i <= s; ++i) {
        small[i] = i-1;
        large[i] = n/i-1;
    }
    for (u64 p = 2; p <= s; ++p) {
        const u64 before = small[p-1];
        if (small[p] == before) {
            continue;
        }
        const u64 square = p*p;
        const u64 limit = std::min(s, n/square);
        for (u64 i = 1; i <= limit; ++i) {
            const u64 q = n/(i*p);
            large[i] -= (q <= s ? small[q] : large[i*p]) - before;
        }
        for (u64 j = s; j >= square; --j) {
            small[j] -= small[j/p] - before;
        }
    }
    return large[1];
}

u64 check_double_prime(u64 n, u64 q) {
    if (!prime_test(q)) {
        throw std::runtime_error("outer value is composite");
    }
    const u64 inner = prime_count(q);
    if (!prime_test(inner) || prime_count(inner) != n) {
        throw std::runtime_error("outer or inner rank disagrees");
    }
    return inner;
}

#ifndef A248197_RANK_LIBRARY_ONLY
int main(int argc, char** argv) {
    if (argc != 3) {
        return 2;
    }
    const auto table = read_table(argv[1]);
    std::ifstream report(argv[2]);
    if (!report) {
        return 2;
    }
    std::string tag;
    while (report >> tag) {
        if (tag != "witness") {
            std::string rest;
            std::getline(report, rest);
            continue;
        }
        u64 n, m, quotient;
        if (!(report >> n >> m >> quotient) || n >= table.size()) {
            return 2;
        }
        const u64 qn = table[n];
        const u64 qm = quotient*(m+n) - qn;
        const u64 pn = check_double_prime(n, qn);
        const u64 pm = check_double_prime(m, qm);
        std::cout << n << '\t' << pn << '\t' << qn << '\t'
                  << m << '\t' << pm << '\t' << qm << '\t' << quotient << std::endl;
    }
}
#endif
