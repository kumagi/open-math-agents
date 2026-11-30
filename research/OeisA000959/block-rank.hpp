#pragma once

#include <algorithm>
#include <cstdint>
#include <vector>

class BlockRankTree {
    using Word = std::uint64_t;
    using Index = std::uint32_t;

    std::vector<Word> live_words;
    std::vector<Index> counts;
    Index highest = 1;

    static Index popcount(Word word) {
        return static_cast<Index>(__builtin_popcountll(word));
    }

    // Select the one-based set-bit rank within a nonempty word.
    static Index bit_at_rank(Word word, Index rank) {
        Index offset = 0;
        for (Index half = 32; half; half >>= 1) {
            const Word low_mask = (Word{1} << half)-1;
            const Index left_count = popcount(word & low_mask);
            if (rank <= left_count) {
                word &= low_mask;
            } else {
                offset += half;
                rank -= left_count;
                word >>= half;
            }
        }
        return offset;
    }

    struct Position {
        Index word;
        Index offset;
    };

    Position locate(Index rank) const {
        Index i = 0;
        for (Index jump = highest; jump; jump >>= 1) {
            const Index next = i+jump;
            if (next < counts.size() && counts[next] < rank) {
                rank -= counts[next];
                i = next;
            }
        }
        return {i, bit_at_rank(live_words[i], rank)};
    }

    void rebuild() {
        std::fill(counts.begin(), counts.end(), 0);
        for (Index i = 1; i < counts.size(); ++i) {
            counts[i] += popcount(live_words[i-1]);
            const Index parent = i + (i & -i);
            if (parent < counts.size()) {
                counts[parent] += counts[i];
            }
        }
    }

public:
    explicit BlockRankTree(Index size)
        : live_words((size+63)/64, ~Word{0}), counts(live_words.size()+1) {
        if (size%64) {
            live_words.back() = (Word{1} << (size%64))-1;
        }
        while (highest <= live_words.size()/2) {
            highest *= 2;
        }
        rebuild();
    }

    Index select(Index rank) const {
        const Position p = locate(rank);
        return 64*p.word+p.offset+1;
    }

    void erase_every(Index stride, Index size) {
        if (size/stride > live_words.size()/8) {
            Index before = 0;
            for (Word& word : live_words) {
                const Word original = word;
                const auto length = popcount(original);
                for (Index target = stride-before%stride; target <= length; target += stride) {
                    word &= ~(Word{1} << bit_at_rank(original, target));
                }
                before += length;
            }
            rebuild();
            return;
        }

        for (Index rank = size/stride*stride; rank; rank -= stride) {
            const Position p = locate(rank);
            live_words[p.word] &= ~(Word{1} << p.offset);
            for (Index i = p.word+1; i < counts.size(); i += i & -i) {
                --counts[i];
            }
        }
    }

    void append_rest(std::vector<Index>& output, Index requested) const {
        if (output.size() == requested) {
            return;
        }
        const Position first = locate(static_cast<Index>(output.size())+1);
        for (Index i = first.word; i < live_words.size(); ++i) {
            Word word = live_words[i];
            if (i == first.word) {
                word &= ~Word{0} << first.offset;
            }
            while (word) {
                const Index offset = static_cast<Index>(__builtin_ctzll(word));
                output.push_back(2*(64*i+offset)+1);
                if (output.size() == requested) {
                    return;
                }
                word &= word-1;
            }
        }
    }
};
