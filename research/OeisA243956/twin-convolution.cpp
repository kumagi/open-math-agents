#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {

constexpr std::uint32_t modulus = 2013265921;
constexpr std::uint32_t primitive_root = 31;
constexpr std::size_t transform_limit = std::size_t{1} << 27;

static_assert(modulus - 1 == (15u << 27));

std::uint32_t multiply(std::uint32_t a, std::uint32_t b) {
    return std::uint64_t{a} * b % modulus;
}

std::uint32_t power(std::uint32_t base, std::uint32_t exponent) {
    std::uint32_t result = 1;
    for (; exponent; exponent >>= 1) {
        if (exponent & 1) {
            result = multiply(result, base);
        }
        base = multiply(base, base);
    }
    return result;
}

void check_field() {
    for (std::uint32_t d = 2; d <= modulus / d; ++d) {
        if (modulus % d == 0) {
            throw std::logic_error("transform modulus is composite");
        }
    }
    for (std::uint32_t p : std::array<std::uint32_t, 3>{2, 3, 5}) {
        if (power(primitive_root, (modulus - 1) / p) == 1) {
            throw std::logic_error("transform root has insufficient order");
        }
    }
}

void transform(std::vector<std::uint32_t>& values, bool inverse) {
    const std::size_t n = values.size();
    for (std::size_t i = 1, reversed = 0; i < n; ++i) {
        std::size_t bit = n >> 1;
        while (reversed & bit) {
            reversed ^= bit;
            bit >>= 1;
        }
        reversed ^= bit;
        if (i < reversed) {
            std::swap(values[i], values[reversed]);
        }
    }
    const auto root = inverse ? power(primitive_root, modulus - 2) : primitive_root;
    for (std::size_t length = 2; length <= n; length <<= 1) {
        const auto step = power(root, (modulus - 1) / length);
        const std::size_t half = length >> 1;
        for (std::size_t start = 0; start < n; start += length) {
            std::uint32_t factor = 1;
            for (std::size_t offset = 0; offset < half; ++offset) {
                const auto a = values[start + offset];
                const auto b = multiply(values[start + offset + half], factor);
                const auto total = a + b;
                values[start + offset] = total >= modulus ? total - modulus : total;
                values[start + offset + half] = a >= b ? a - b : a + modulus - b;
                factor = multiply(factor, step);
            }
        }
    }
}

std::vector<bool> twin_indices(std::size_t n) {
    const std::size_t limit = 6 * n + 1;
    std::vector<bool> composite(limit + 1);
    composite[1] = true;
    for (std::size_t p = 3; p <= limit / p; p += 2) {
        if (!composite[p]) {
            for (std::size_t j = p * p; j <= limit; j += 2 * p) {
                composite[j] = true;
            }
        }
    }
    std::vector<bool> twin(n + 1);
    for (std::size_t i = 1; i <= n; ++i) {
        twin[i] = !composite[6 * i - 1] && !composite[6 * i + 1];
    }
    return twin;
}

}  // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        return 2;
    }
    const auto limit = std::stoull(argv[1]);
    if (limit < 702 || limit > (transform_limit - 1) / 2) {
        return 2;
    }
    check_field();
    std::size_t length = 1;
    while (length < 2 * limit + 1) {
        length <<= 1;
    }
    const auto twin = twin_indices(limit);
    std::vector<std::uint32_t> values(length);
    std::size_t count = 0;
    for (std::size_t i = 1; i <= limit; ++i) {
        values[i] = twin[i];
        count += twin[i];
    }
    std::cout << "setup\t" << limit << '\t' << length << '\t' << count << std::endl;
    transform(values, false);
    for (auto& value : values) {
        value = multiply(value, value);
    }
    transform(values, true);
    const auto scale = power(static_cast<std::uint32_t>(length), modulus - 2);

    constexpr std::size_t max_threshold = 32;
    std::array<std::size_t, max_threshold + 1> last_at_most{};
    std::uint32_t min_tail = modulus;
    std::size_t first_min_tail = 0;
    for (std::size_t n = 1; n <= limit; ++n) {
        const auto ordered = multiply(values[n], scale);
        const auto diagonal = n % 2 == 0 && twin[n / 2];
        if (ordered >= n || (ordered + diagonal) % 2 != 0) {
            throw std::logic_error("coefficient is outside its exact range");
        }
        const auto unordered = (ordered + diagonal) / 2;
        if (unordered == 0) {
            std::cout << "exception\t" << n << '\n';
        }
        if (n >= 702 && unordered < min_tail) {
            min_tail = unordered;
            first_min_tail = n;
        }
        for (std::size_t k = unordered; k <= max_threshold; ++k) {
            last_at_most[k] = n;
        }
    }
    for (std::size_t k = 0; k <= max_threshold; ++k) {
        std::cout << "last_at_most\t" << k << '\t' << last_at_most[k] << '\n';
    }
    std::cout << "minimum_tail\t" << min_tail << '\t' << first_min_tail << '\n';
}
