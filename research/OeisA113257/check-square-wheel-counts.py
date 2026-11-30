"""Recount the reported modulo-16 and small-prime wheel independently."""

import argparse
from math import lcm
from pathlib import Path


def direct_mask(modulus, period):
    squares = {r * r % modulus for r in range(modulus)}
    mask = 0
    for n in range(period):
        residue = sum(pow(b, 2 * (n - b + 1) ** 2, modulus) for b in range(1, n + 1))
        if residue % modulus in squares:
            mask |= 1 << n
    return mask


def repeat_mask(mask, period, length):
    assert length % period == 0
    return mask * (((1 << length) - 1) // ((1 << period) - 1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    rows = [line.split("\t") for line in parser.parse_args().scan.read_text().splitlines()]
    small_periods = [(16, 32)] + [(p, p * p * (p - 1)) for p in (3, 5, 7, 11)]
    length = lcm(*(period for _, period in small_periods))
    mask = (1 << length) - 1
    for modulus, period in small_periods:
        mask &= repeat_mask(direct_mask(modulus, period), period, length)

    def count_below(limit):
        blocks, remainder = divmod(limit, length)
        return blocks * mask.bit_count() + (mask & ((1 << remainder) - 1)).bit_count()

    previous = 2
    wheel_total = through_37 = 0
    for kind, lower, upper, cutoff, wheel, after_37, survivors in rows:
        lo, hi = int(lower), int(upper)
        assert kind == "complete" and lo == previous and lo < hi
        assert int(cutoff) >= 37 and int(survivors) == 0
        assert count_below(hi) - count_below(lo) == int(wheel)
        wheel_total += int(wheel)
        through_37 += int(after_37)
        previous = hi
    assert rows
    print(f"{previous - 1}\t{wheel_total}\t{through_37}\t0")


if __name__ == "__main__":
    main()
