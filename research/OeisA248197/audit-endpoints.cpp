#define A248197_RANK_LIBRARY_ONLY
#include "audit-ranks.cpp"

// Independently check the double-prime and inner-prime rank at each endpoint.
int main() {
    u64 m, p, q;
    while (std::cin >> m >> p >> q) {
        if (check_double_prime(m, q) != p) {
            throw std::runtime_error("recorded inner value disagrees");
        }
        std::cout << m << '\t' << p << '\t' << q << std::endl;
    }
    return std::cin.eof() ? 0 : 2;
}
