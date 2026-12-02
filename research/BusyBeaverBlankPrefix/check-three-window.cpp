// Classify partial five-state machines at successive first reads of marked rows.
#include <algorithm>
#include <array>
#include <vector>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <unordered_set>

#ifndef TRACE_HORIZON
#define TRACE_HORIZON 96
#endif

constexpr unsigned horizon = TRACE_HORIZON;
static_assert(horizon >= 8, "the horizon must include every first read of one");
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

constexpr unsigned missing = 25;

// Every step introduces one unconstrained bit at the edge of the window.
bool window_closed(const Config& config, const Rows& blank, const Rows& marked, unsigned radius) {
    const unsigned size = 1U << (2*radius+1);
    const unsigned center_bit = 1U << radius;
    unsigned pattern = 0;
    for (unsigned bit = 0; bit < 2*radius+1; ++bit)
        if (config.tape.test(center-radius+bit)) pattern |= 1U << bit;
    std::vector<unsigned char> seen(5*size);
    std::vector<unsigned> queue;
    auto add = [&](unsigned id) {
        if (!seen[id]) {
            seen[id]=1;
            queue.push_back(id);
        }
    };
    add(config.state*size+pattern);
    for (std::size_t i=0; i<queue.size(); ++i) {
        const unsigned word = queue[i]%size, state = queue[i]/size;
        const unsigned code = (word & center_bit) ? marked[state] : blank[state];
        if (!running(code)) return false;
        const unsigned op = code-1, next = op>>2;
        const unsigned written = (op&2) ? (word|center_bit) : (word&~center_bit);
        const bool right = op&1;
        const unsigned shifted = right ? (written>>1) : ((written<<1)&(size-1));
        const unsigned edge = right ? size/2 : 1;
        add(next*size+shifted);
        add(next*size+shifted+edge);
    }
    return true;
}

struct Outcome {
    Result result;
    Config config;
    unsigned time;
};

Outcome classify(Config config, unsigned elapsed, const Rows& blank,
                 const Rows& marked, bool check_half) {
    std::unordered_set<Config, ConfigHash> seen;
    std::array<Config, horizon + 1> history;
    const unsigned first = elapsed;
    for (; elapsed <= horizon; ++elapsed) {
        if (!seen.insert(config).second) {
            return {Result::repeats, config, elapsed};
        }
        if (check_half && half_recurrence(history, first, elapsed, config)) {
            return {Result::drifting, config, elapsed};
        }
        history[elapsed] = config;
        const unsigned code = config.tape.test(center) ? marked[config.state] : blank[config.state];
        if (code == missing) {
            return {Result::needs_row, config, elapsed};
        }
        if (!running(code)) {
            return {Result::halt, config, elapsed + unsigned(code != 0)};
        }
        if (elapsed == horizon) {
            return {Result::cutoff, config, elapsed};
        }
        step(config, code);
    }
    throw std::logic_error("unreachable simulation cutoff");
}

int main(int argc, char** argv) {
    const std::string_view mode = argc > 1 ? argv[1] : "";
    const bool three = mode == "--three";
    const bool two = three || mode == "--two";
    const bool check_half = two || mode == "--half";
    if (argc > 2 || (argc != 1 && !check_half)) {
        return 2;
    }
    std::array<std::array<std::uint64_t, 5>, 9> totals{};
    std::array<unsigned, 5> latest{};
    std::array<unsigned, 7> certified{};
    const auto count = [&](unsigned first, const Outcome& outcome) {
        const auto index = static_cast<unsigned>(outcome.result);
        ++totals[first][index];
        latest[index] = std::max(latest[index], outcome.time);
    };
    for (unsigned a = 0; a < 25; ++a) {
        for (unsigned b = 0; b < 25; ++b) {
            for (unsigned c = 0; c < 25; ++c) {
                for (unsigned d = 0; d < 25; ++d) {
                    const Rows rows{6, a, b, c, d};
                    Config config;
                    for (unsigned n = 0; n <= 8; ++n) {
                        if (config.tape.test(center)) {
                            Rows marked;
                            marked.fill(missing);
                            for (unsigned mark = 1; mark <= 20; ++mark) {
                                marked[config.state] = mark;
                                const auto first = classify(config, n, rows, marked, check_half);
                                if (!two) {
                                    count(n, first);
                                } else if (first.result == Result::needs_row) {
                                    if (first.config.state == config.state) {
                                        throw std::logic_error("the second row was already assigned");
                                    }
                                    for (unsigned other = 0; other < 25; ++other) {
                                        marked[first.config.state] = other;
                                        const auto second = classify(first.config, first.time, rows, marked, true);
                                        if (!three) {
                                            count(n, second);
                                        } else if (second.result == Result::needs_row) {
                                            unsigned& next = marked[second.config.state];
                                            if (next != missing) {
                                                throw std::logic_error("the third row was already assigned");
                                            }
                                            for (unsigned third = 0; third < 25; ++third) {
                                                next = third;
                                                const auto last = classify(second.config, second.time, rows, marked, true);
                                                count(n, last);
                                                if (last.result == Result::cutoff) {
                                                    for (unsigned r=0; r<certified.size(); ++r) {
                                                        if (window_closed(last.config,rows,marked,r)) {
                                                            ++certified[r];
                                                            break;
                                                        }
                                                    }
                                                }
                                            }
                                            next = missing;
                                        }
                                    }
                                    marked[first.config.state] = missing;
                                }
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
    if (two) {
        std::cout << "latest";
        for (const auto time : latest) {
            std::cout << '\t' << time;
        }
        std::cout << '\n';
    }    std::cout << "first-certified-radius";
    for (const auto count : certified) std::cout << '\t' << count;
    std::cout << '\n';
}
