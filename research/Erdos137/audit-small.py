"""Independently check scan summaries by sieving exponent-one prime factors."""

import sys
from math import isqrt
from pathlib import Path


def exponent_one_parts(limit):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if is_prime[p]:
            start = p * p
            is_prime[start::p] = b"\x00" * ((limit - start) // p + 1)
    parts = [1] * (limit + 1)
    for p in range(2, limit + 1):
        if is_prime[p]:
            for k in range(1, limit // p + 1):
                if k % p:
                    parts[p * k] *= p
    return parts


def audit(report):
    rows = [line.split() for line in Path(report).read_text().splitlines()]
    complete = next(row for row in rows if row[0] == "complete")
    limit, exponent, width_limit, candidates = map(int, complete[1:])
    parts = exponent_one_parts(limit + width_limit)
    thresholds = [part ** exponent for part in parts]
    assert candidates == sum(threshold < n and threshold <= limit
                             for n, threshold in enumerate(thresholds))
    expected = {}
    exact = set()
    for t in range(1, limit + 1):
        for width, threshold in enumerate(thresholds[t + 1:t + width_limit + 1], 1):
            if threshold > t:
                break
            count, first, _ = expected.get(width, (0, t, 0))
            expected[width] = count + 1, first, t
            if width >= 3:
                exact.add((width, t))
    for row in rows:
        if row[0] == "width":
            width, *summary = map(int, row[1:])
            assert tuple(summary) == expected.get(width, (0, 0, 0))
    assert exact == {tuple(map(int, row[1:])) for row in rows if row[0] == "exception"}
    print(f"Verified exponent {exponent} through offset {limit:,}.")


if __name__ == "__main__":
    for name in sys.argv[1:]:
        audit(name)
