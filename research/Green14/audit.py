"""Independently verify sparse coloring witnesses and preorder refutations."""

import argparse
from pathlib import Path


def valid(length, start, stride):
    assert 0 <= start and 0 < stride and start+18*stride < length
    return set(range(start, start+19*stride, stride))


def audit_witnesses(files):
    witnesses = 0
    for path in files:
        for line in path.read_text().splitlines():
            n, cap, possible, _, _, _, *sites = map(int, line.split())
            if not possible:
                continue
            red = set(sites)
            assert len(red) == len(sites) <= cap and all(0 <= i < n for i in red)
            for step in range(1, (n-1)//2+1):
                for a in range(n-2*step):
                    assert a not in red or a+step not in red or a+2*step not in red
            for step in range(1, (n-1)//18+1):
                for a in range(n-18*step):
                    assert red.intersection(valid(n, a, step))
            witnesses += 1
    print(f"checked {witnesses} explicit colorings")


def audit_refutation(path, n, cap):
    with path.open() as trace:
        def read(red, blue):
            assert red.isdisjoint(blue)
            tag, *fields = next(trace).split()
            values = list(map(int, fields))
            if tag == 'b':
                assert valid(n, *values) <= blue
            elif tag == 'p':
                assert len(values) % 2 == 0 and len(red)+len(values)//2 > cap
                used = set(red)
                for a, d in zip(values[::2], values[1::2]):
                    active = valid(n, a, d) - blue
                    assert active and used.isdisjoint(active)
                    used.update(active)
            else:
                assert tag == 's'
                a, d, count = values
                row = valid(n, a, d)
                assert red.isdisjoint(row)
                options = sorted(row-blue)
                assert len(options) == count and count > 0
                used = set(blue)
                for i in options:
                    forced = {k for j in red for k in (2*i-j, 2*j-i)}
                    forced.update((i+j)//2 for j in red if (i+j)%2 == 0)
                    read(red | {i}, used | {j for j in forced if 0 <= j < n})
                    used.add(i)
        read(set(), set())
        assert next(trace, None) is None
    print(f"verified the refutation of cap {cap} on length {n}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='action', required=True)
    witness = commands.add_parser('witness')
    witness.add_argument('logs', nargs='+', type=Path)
    refute = commands.add_parser('refute')
    refute.add_argument('trace', type=Path)
    refute.add_argument('length', type=int)
    refute.add_argument('cap', type=int)
    args = parser.parse_args()
    if args.action == 'witness':
        audit_witnesses(args.logs)
    else:
        audit_refutation(args.trace, args.length, args.cap)


if __name__ == '__main__':
    main()
