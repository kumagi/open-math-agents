#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <stdexcept>
#include <vector>

constexpr int capacity = 349;
using Mask = std::bitset<capacity>;

struct Progression {
    int start;
    int step;
    Mask sites;
};

struct SearchLimit {};

class Search {
    const int length;
    std::ostream* trace;
    std::vector<Progression> lines;
    std::vector<std::vector<Mask>> third;
    std::vector<int> selected;
    Mask active;
    std::uint64_t node_limit = 0;

public:
    std::uint64_t nodes = 0;
    std::uint64_t empty_lines = 0;
    std::uint64_t pack_prunings = 0;
    std::vector<int> witness;

    explicit Search(int n, std::ostream* output = nullptr)
        : length(n), trace(output), third(n, std::vector<Mask>(n)) {
        for (int i = 0; i < n; ++i) {
            active.set(i);
            for (int j = 0; j < n; ++j) {
                if (i == j) {
                    continue;
                }
                for (int k : {2*i-j, 2*j-i}) {
                    if (0 <= k && k < n) {
                        third[i][j].set(k);
                    }
                }
                if ((i+j) % 2 == 0) {
                    third[i][j].set((i+j)/2);
                }
            }
        }
        for (int gap = 1; 18*gap < length; ++gap) {
            for (int a = 0; a+18*gap < length; ++a) {
                Progression ap{a, gap, Mask{}};
                for (int i = 0; i < 19; ++i) {
                    ap.sites.set(a+i*gap);
                }
                lines.push_back(ap);
            }
        }
    }

    bool run(int residues, std::uint64_t limit) {
        node_limit = limit;
        Mask blue;
        for (int i = 0; i < length; ++i) {
            if (!(residues & (1 << (i%19)))) {
                blue.set(i);
            }
        }
        return visit(Mask{}, blue, {});
    }

private:
    void emit(int code) const {
        if (trace) {
            trace->put(static_cast<char>(code % 256));
            trace->put(static_cast<char>(code / 256));
        }
    }

    void mark_red(int j, Mask& red, Mask& blue, std::vector<int>& chosen) const {
        red.set(j);
        for (int i : chosen) {
            blue |= third[i][j];
        }
        if ((red & blue).any()) {
            throw std::logic_error("branch broke the red/blue partition");
        }
        chosen.push_back(j);
    }

    bool visit(Mask red, Mask blue, std::vector<int> chosen) {
        for (;;) {
            if (++nodes > node_limit) {
                throw SearchLimit{};
            }
            const Mask available = active & ~blue;
            Mask first;
            int minimum = 20;
            const Progression* smallest = nullptr;
            for (const auto& ap : lines) {
                if ((red & ap.sites).any()) {
                    continue;
                }
                const Mask possible = available & ap.sites;
                const int count = static_cast<int>(possible.count());
                if (count == 0) {
                    emit(ap.start + length*ap.step);
                    return false;
                }
                if (count < minimum) {
                    minimum = count;
                    first = possible;
                    smallest = &ap;
                }
            }
            if (minimum == 20) {
                witness = chosen;
                std::sort(witness.begin(), witness.end());
                return true;
            }
            std::vector<int> candidates;
            for (int i = 0; i < length; ++i) {
                if (first.test(i)) {
                    candidates.push_back(i);
                }
            }
            if (minimum == 1) {
                emit(smallest->start + length*smallest->step);
                mark_red(candidates.front(), red, blue, chosen);
                continue;
            }
            std::array<std::uint64_t,capacity> scores{};
            for (const auto& ap : lines) {
                if ((red & ap.sites).any() || (ap.sites & first).none()) {
                    continue;
                }
                const int k = static_cast<int>((ap.sites & available).count());
                const std::uint64_t impact = std::uint64_t{1} << (38-2*k);
                for (int j : candidates) {
                    if (ap.sites.test(j)) {
                        scores[j] += impact;
                    }
                }
            }
            const int j = *std::max_element(candidates.begin(), candidates.end(),
                [&](int x, int y) { return scores[x] < scores[y]; });
            emit(j);
            Mask new_red = red, new_blue = blue;
            auto new_chosen = chosen;
            mark_red(j, new_red, new_blue, new_chosen);
            if (visit(new_red, new_blue, new_chosen)) {
                return true;
            }
            blue.set(j);
        }
    }
};

int main(int argc, char** argv) {
    if (argc < 5) {
        return 2;
    }
    const int length = std::stoi(argv[1]);
    const auto limit = std::stoull(argv[2]);
    if (length < 1 || length > capacity || limit == 0) {
        return 2;
    }
    const std::string directory = argv[3];
    for (int i = 4; i < argc; ++i) {
        const int mask = std::stoi(argv[i]);
        std::ofstream trace;
        if (directory != "-") {
            trace.open(directory + "/" + std::to_string(mask) + ".bin", std::ios::binary);
            if (!trace) {
                throw std::runtime_error("cannot open residue certificate output");
            }
        }
        Search search(length, directory == "-" ? nullptr : &trace);
        int result;
        try {
            result = search.run(mask, limit);
        } catch (const SearchLimit&) {
            result = -1;
        }
        std::cout << length << '\t' << mask << '\t' << result << '\t' << search.nodes;
        for (int j : search.witness) {
            std::cout << '\t' << j;
        }
        std::cout << std::endl;
    }
}
