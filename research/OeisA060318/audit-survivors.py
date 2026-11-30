"""Independently re-evaluate each low-ternary survivor and finish its check."""

import argparse
from collections import Counter
from pathlib import Path


def first_two(value):
    offset = 0
    while value:
        value, digit = divmod(value, 3)
        if digit == 2:
            return offset
        offset += 1
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("--digits", type=int, choices=(40, 72, 80), default=40)
    args = parser.parse_args()
    modulus, high_modulus = 3**args.digits, 3**160
    limb = 3 ** (args.digits//2)
    seen = set()
    late = {}
    largest = (-1, 0)
    positions = Counter()
    with args.report.open() as report:
        for line in report:
            kind, *parts = line.split()
            if kind == "survivor":
                if args.digits == 40:
                    n, residue = map(int, parts)
                else:
                    n, low, high = map(int, parts)
                    assert 0 <= low < limb and 0 <= high < limb
                    residue = low + high*limb
                assert n not in seen
                seen.add(n)
                value = pow(2, n, high_modulus)-1
                assert residue == value % modulus and first_two(residue) is None
                position = first_two(value)
                if position is None:
                    late[n] = value
                else:
                    assert position >= args.digits
                    positions[position] += 1
                    largest = max(largest, (position,n))
            elif kind == "nodes":
                level, count = map(int, parts)
                assert 0 < count <= 2**level
            else:
                assert kind == "complete"
                limit, digits, count = map(int, parts)
                assert digits == args.digits and count == len(seen) and max(seen) <= limit
                assert report.readline() == ""
                break
        else:
            raise AssertionError("missing complete row")
    assert sorted(late) == [0, 1, 2, 5, 8]
    for n, residue in late.items():
        assert residue == (1 << n) - 1
        assert first_two(residue) is None
    maximum, index = largest
    print(f"range\t0\t{limit}")
    print(f"verified-low-prefix-survivors\t{len(seen)}")
    print("exceptions\t0\t1\t2\t5\t8")
    print(f"largest-first-two\t{maximum}\t{index}")
    for position, found in sorted(positions.items()):
        print(f"first-two\t{position}\t{found}")


if __name__ == "__main__":
    main()
