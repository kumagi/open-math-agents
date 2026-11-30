"""Check the step and block recurrences and the rectangular endpoint bound."""

import argparse
from collections import defaultdict
from math import comb


def ordinary_counts(limit):
    counts = {(0, 0): 1}
    result = [1]
    for step in range(1, 4 * limit + 1):
        following = defaultdict(int)
        for (x, y), weight in counts.items():
            following[x + 1, y] += weight
            if x:
                following[x - 1, y + 2] += weight
            if y:
                following[x, y - 1] += weight
        counts = following
        if step % 4 == 0:
            result.append(counts.get((0, 0), 0))
    return result


def next_blocks(counts, max_x):
    following = defaultdict(int)
    for (x, y), weight in counts.items():
        for u in range(max(0, 1 - x), max_x - x + 2):
            for l in range(y + 3):
                following[x + u - 1, y + 2 - l] += weight * comb(u + l, u)
    return following


def by_down_steps(limit, cutoff):
    counts = {(r, 0): 1 for r in range(min(limit, cutoff))}
    result = [1]
    for d in range(1, limit + 1):
        result.append(sum(weight for (x, y), weight in counts.items()
                          if x == 0 and y < cutoff))
        if d < limit:
            counts = next_blocks(counts, limit - d - 1)
    return result


def return_counts(limit):
    counts = {(0, 0): 1}
    result = [1]
    for d in range(1, limit + 1):
        counts = next_blocks(counts, limit - d)
        result.append(counts.get((0, 0), 0))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, default=24, nargs="?")
    args = parser.parse_args()
    limit = args.limit
    if limit < 1:
        parser.error("limit must be positive")
    ordinary = ordinary_counts(limit)
    assert ordinary == by_down_steps(limit, 2 * limit + 1)
    returns = return_counts(limit + 1)
    for cutoff in (0, 1, 2, 4, 8, 16, 2 * limit + 1):
        restricted = by_down_steps(limit, cutoff)
        for d in range(1, limit + 1):
            tail_count = ordinary[d] - restricted[d]
            assert 0 <= 3 * (cutoff + 3) * tail_count <= returns[d + 1]
    for n, count in enumerate(ordinary):
        print(n, count, sep="\t")


if __name__ == "__main__":
    main()
