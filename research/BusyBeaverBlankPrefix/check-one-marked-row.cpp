// Resolve machines that need at most the first read-one instruction.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <unordered_set>

constexpr unsigned horizon = 96;
constexpr unsigned center = horizon + 1;
using Tape = std::bitset<2 * center + 1>;
using Rows = std::array<unsigned, 5>;

struct Config {
    Tape tape;
    unsigned state = 0;
    int head = 0;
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
        ++config.head;
    } else {
        config.tape <<= 1;
        --config.head;
    }
    config.state = code >> 2;
}

enum class Result { halt, repeats, needs_row, cutoff, drifting };

bool half_recurrence(const std::array<Config, horizon + 1>& history,
                     unsigned first, unsigned elapsed, const Config& current) {
    int left = current.head;
    int right = current.head;
    for (unsigned i = elapsed; i > first;) {
        const Config& previous = history[--i];
        left = std::min(left, previous.head);
        right = std::max(right, previous.head);
        if (previous.state != current.state || previous.head == current.head) {
            continue;
        }
        const Tape changed = previous.tape ^ current.tape;
        if (current.head > previous.head) {
            const unsigned cut = static_cast<int>(center) + left - previous.head;
            if ((changed >> cut).none()) {
                return true;
            }
        } else {
            const unsigned cut = static_cast<int>(center) + right - previous.head;
            if ((changed << (2 * center - cut)).none()) {
                return true;
            }
        }
    }
    return false;
}

Result classify(Config config, unsigned elapsed, const Rows& row,
                unsigned marked_state, unsigned marked_row, bool check_half) {
    std::unordered_set<Config, ConfigHash> seen;
    std::array<Config, horizon + 1> history;
    const unsigned first = elapsed;
    for (; elapsed <= horizon; ++elapsed) {
        if (!seen.insert(config).second) {
            return Result::repeats;
        }
        if (check_half && half_recurrence(history, first, elapsed, config)) {
            return Result::drifting;
        }
        history[elapsed] = config;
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

int main(int argc, char** argv) {
    const bool check_half = argc == 2 && std::string_view(argv[1]) == "--half";
    if (argc != 1 && !check_half) {
        return 2;
    }
    std::array<std::array<std::uint64_t, 5>, 9> totals{};
    for (unsigned a = 0; a < 25; ++a) {
        for (unsigned b = 0; b < 25; ++b) {
            for (unsigned c = 0; c < 25; ++c) {
                for (unsigned d = 0; d < 25; ++d) {
                    const Rows rows{6, a, b, c, d};
                    Config config;
                    for (unsigned n = 0; n <= 8; ++n) {
                        if (config.tape.test(center)) {
                            for (unsigned mark = 1; mark <= 20; ++mark) {
                                const auto result = classify(config, n, rows, config.state, mark, check_half);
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
    std::cout << "first-one\thalt\trepeats\tneeds-row\tcutoff";
    if (check_half) {
        std::cout << "\tdrifting";
    }
    std::cout << '\n';
    for (unsigned n = 3; n <= 8; ++n) {
        std::cout << n;
        const unsigned columns = check_half ? 5 : 4;
        for (unsigned i = 0; i < columns; ++i) {
            std::cout << '\t' << totals[n][i];
        }
        std::cout << '\n';
    }
}
