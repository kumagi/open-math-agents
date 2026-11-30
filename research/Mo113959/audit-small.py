"""Compare the finite scan with a forward search using exact trial division."""
from collections import Counter
from math import isqrt
from pathlib import Path
from sys import argv


def min_factor(n):
    if n % 2 == 0:
        return 2
    for d in range(3, isqrt(n) + 1, 2):
        if n % d == 0:
            return d
    return n


def audit(path, all_starts):
    counts, result = {}, {}
    lines = path.read_text().splitlines()
    limit = int(lines[-1].split()[1])
    assert limit <= 100_000
    for start in range(2 if all_starts else 3, limit + 1, 1 if all_starts else 2):
        n, trail = start, []
        while n not in result:
            p = min_factor(n)
            if p == n:
                result[n] = 0
                break
            trail.append(n)
            n += n // p - 1
        length = result[n]
        for value in reversed(trail):
            length += 1
            result[value] = length
        counts[start] = result[start]
    actual = {}
    for row in lines[:-1]:
        tag, length, total = row.split()
        assert tag == "length"
        actual[int(length)] = int(total)
    expected = Counter(counts.values())
    assert actual == {i: expected[i] for i in range(max(expected) + 1)}
    print(len(counts), max(expected), "verified", sep="\t")


audit(Path(argv[1]), len(argv) == 3 and argv[2] == "--all")
