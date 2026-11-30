// Resolve machines that need at most the first read-one instruction.
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>

constexpr unsigned horizon = 96;
constexpr unsigned center = horizon + 1;
using Tape = std::bitset<2 * center + 1>;
using Rows = std::array<unsigned, 5>;

struct Config {
    Tape tape;
    unsigned state = 0;
    bool operator==(const Config& other) const {
        return state == other.state && tape == other.tape;
    }
};

struct ConfigHash {
    std::size_t operator()(const Config& config) const {
        return std::hash<Tape>{}(config.tape) ^ (config.state * 0x9e3779b9U);
    }
};

bool running(unsigned code) {
    return code > 0 && code <= 20;
}

void step(Config& config, unsigned code) {
    if (!running(code)) {
        throw std::logic_error("step requires a running instruction");
    }
    --code;
    config.tape.set(center, (code & 2) != 0);
    if ((code & 1) != 0) {
        config.tape >>= 1;
    } else {
        config.tape <<= 1;
    }
    config.state = code >> 2;
}

enum class Result { halt, repeats, needs_row, cutoff };

Result classify(Config config, unsigned elapsed, const Rows& row,
                unsigned marked_state, unsigned marked_row) {
    std::unordered_set<Config, ConfigHash> seen;
    for (; elapsed <= horizon; ++elapsed) {
        if (!seen.insert(config).second) {
            return Result::repeats;
        }
        const bool marked = config.tape.test(center);
        if (marked && config.state != marked_state) {
            return Result::needs_row;
        }
        const unsigned code = marked ? marked_row : row[config.state];
        if (!running(code)) {
            return Result::halt;
        }
        if (elapsed == horizon) {
            return Result::cutoff;
        }
        step(config, code);
    }
    throw std::logic_error("unreachable simulation cutoff");
}

int main() {
    std::array<std::array<std::uint64_t, 4>, 9> totals{};
    for (unsigned a = 0; a < 25; ++a) {
        for (unsigned b = 0; b < 25; ++b) {
            for (unsigned c = 0; c < 25; ++c) {
                for (unsigned d = 0; d < 25; ++d) {
                    const Rows rows{6, a, b, c, d};
                    Config config;
                    for (unsigned n = 0; n <= 8; ++n) {
                        if (config.tape.test(center)) {
                            for (unsigned mark = 1; mark <= 20; ++mark) {
                                const auto result = classify(config, n, rows, config.state, mark);
                                ++totals[n][static_cast<unsigned>(result)];
                            }
                            break;
                        }
                        const unsigned code = rows[config.state];
                        if (!running(code)) {
                            break;
                        }
                        step(config, code);
                    }
                }
            }
        }
    }
    std::cout << "first-one\thalt\trepeats\tneeds-row\tcutoff\n";
    for (unsigned n = 3; n <= 8; ++n) {
        std::cout << n;
        for (const auto count : totals[n]) {
            std::cout << '\t' << count;
        }
        std::cout << '\n';
    }
}
