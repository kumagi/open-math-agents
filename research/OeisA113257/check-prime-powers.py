"""Check selected prime-power shifts and composite-period distributions."""

from collections import Counter
from math import prod


def residue(n, m):
    return sum(pow(b, 2 * (n + 1 - b) ** 2, m) for b in range(1, n + 1)) % m


def check_shifts():
    count = 0
    for p, max_power in ((2, 9), (3, 6), (5, 4), (7, 3), (11, 3), (13, 3)):
        shift = sum((2 * e * e) % (p - 1) == 0 for e in range(p - 1))
        for k in range(1, max_power + 1):
            modulus = p**k
            length = modulus * (p - 1)
            for n in (0, 1, 2, 3, 7, 13, p, p + 3, 37):
                if k <= 2 * (n + 1) ** 2:
                    assert (residue(n + length, modulus) - residue(n, modulus)) % modulus == (
                        -p ** (k - 1) * shift
                    ) % modulus
                    count += 1
    return count


def check_joint_periods():
    cases = (
        ((2, 1),), ((2, 2),), ((2, 3),), ((2, 4),), ((3, 1),),
        ((3, 2),), ((3, 3),), ((5, 2),), ((2, 1), (3, 1)),
        ((2, 2), (3, 1)), ((2, 1), (3, 2)), ((2, 3), (3, 1)),
        ((2, 2), (3, 2)), ((3, 1), (5, 1)), ((2, 2), (5, 1)),
    )
    for factors in cases:
        m = prod(p**k for p, k in factors)
        period = prod(p ** (k + 1) * (p - 1) for p, k in factors)
        start = max(k for _, k in factors)
        counts = Counter(residue(n, m) for n in range(start, start + period))
        assert counts == Counter({r: period // m for r in range(m)})
        print(m, period, period // m, sep="\t")


if __name__ == "__main__":
    print("shifts", check_shifts(), sep="\t")
    check_joint_periods()
