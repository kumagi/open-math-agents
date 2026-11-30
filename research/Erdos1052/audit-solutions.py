"""Check reported unitary perfect numbers by enumerating their unitary divisors."""

import argparse
from pathlib import Path

from scan import factors, valuation_two


def audit(path):
    found = []
    for line in path.read_text().splitlines():
        tag, a, *fields = line.split()
        if tag != "solution":
            continue
        n, *components = map(int, fields)
        a = int(a)
        assert valuation_two(n) == a
        prime_powers = [p**e for p, e in factors(n)]
        assert sorted(prime_powers) == sorted([2**a, *components])
        divisors = [1]
        for q in prime_powers:
            divisors += [q*d for d in divisors]
        assert max(divisors) == n and len(set(divisors)) == len(divisors)
        assert sum(d for d in divisors if d != n) == n
        found.append((a, n, len(divisors)))
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    args = parser.parse_args()
    for a, n, total in audit(args.report):
        print(a, n, total, sep="\t")


if __name__ == "__main__":
    main()
