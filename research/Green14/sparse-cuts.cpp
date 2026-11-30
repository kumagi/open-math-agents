#include <algorithm>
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

class Search {
    const int length;
    std::ostream* trace;
    std::vector<Progression> lines;
    std::vector<std::vector<Mask>> third;
    std::vector<int> selected;
    Mask active;
    std::vector<std::pair<Mask,int>> cuts;
    int total_cap = 0;

public:
    std::uint64_t nodes = 0;
    std::uint64_t empty_lines = 0;
    std::uint64_t cut_prunings = 0;
    std::uint64_t pack_prunings = 0;
    std::vector<int> witness;

    explicit Search(int n, std::ostream* output, int cut_length, int cut_need)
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
        add_cuts(cut_length, cut_need);
    }

    void add_cuts(int cut_length, int cut_need) {
        for (int a = 0; a+cut_length <= length; ++a) {
            Mask outside = active;
            for (int i = a; i < a+cut_length; ++i) {
                outside.reset(i);
            }
            cuts.emplace_back(outside, cut_need);
        }
    }

    bool run(int budget) {
        total_cap = budget;
        return visit(Mask{}, Mask{}, budget);
    }

private:
    bool visit(const Mask& red, Mask blue, int budget) {
        ++nodes;
        for (const auto& [outside, need] : cuts) {
            const int gap = total_cap - need - static_cast<int>((outside & red).count());
            if (gap < 0) {
                ++cut_prunings;
                return false;
            }
            if (gap == 0) {
                blue |= outside & ~red;
            }
        }
        const Mask available = active & ~blue;
        Mask first, packing;
        const Progression* selected_line = nullptr;
        std::vector<const Progression*> packed;
        int minimum = 20;
        int pack_count = 0;
        for (const auto& ap : lines) {
            if ((red & ap.sites).any()) {
                continue;
            }
            const Mask possible = available & ap.sites;
            const int count = static_cast<int>(possible.count());
            if (count == 0) {
                ++empty_lines;
                if (trace) {
                    *trace << "b\t" << ap.start << '\t' << ap.step << '\n';
                }
                return false;
            }
            if ((packing & possible).none()) {
                packing |= possible;
                if (trace) {
                    packed.push_back(&ap);
                }
                if (++pack_count > budget) {
                    ++pack_prunings;
                    if (trace) {
                        *trace << "p";
                        for (const auto* item : packed) {
                            *trace << '\t' << item->start << '\t' << item->step;
                        }
                        *trace << '\n';
                    }
                    return false;
                }
            }
            if (count < minimum) {
                minimum = count;
                first = possible;
                selected_line = &ap;
            }
        }
        if (minimum == 20) {
            if (trace) {
                *trace << "w\n";
            }
            witness = selected;
            std::sort(witness.begin(), witness.end());
            return true;
        }
        if (trace) {
            *trace << "s\t" << selected_line->start << '\t' << selected_line->step
                   << '\t' << minimum << '\n';
        }
        for (int j = 0; j < length; ++j) {
            if (!first.test(j)) {
                continue;
            }
            Mask next_red = red;
            next_red.set(j);
            Mask next_blue = blue;
            for (int i : selected) {
                next_blue |= third[i][j];
            }
            if ((next_red & next_blue).any()) {
                throw std::logic_error("branch broke the red/blue partition");
            }
            selected.push_back(j);
            if (visit(next_red, next_blue, budget-1)) {
                return true;
            }
            selected.pop_back();
            blue.set(j);
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc != 5) {
        return 2;
    }
    const int length = std::stoi(argv[1]), budget = std::stoi(argv[2]);
    const int cut_length = std::stoi(argv[3]), cut_need = std::stoi(argv[4]);
    if (length < 1 || length > capacity || budget < 0 || budget > length ||
        cut_length < 1 || cut_length > length || cut_need < 1 || cut_need > cut_length) {
        return 2;
    }
    Search search(length, nullptr, cut_length, cut_need);
    const bool possible = search.run(budget);
    std::cout << length << '\t' << budget << '\t' << possible << '\t'
              << search.nodes << '\t' << search.empty_lines << '\t'
              << search.pack_prunings << '\t' << search.cut_prunings;
    for (int j : search.witness) {
        std::cout << '\t' << j;
    }
    std::cout << std::endl;
}
