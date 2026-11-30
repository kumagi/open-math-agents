"""Check completeness and join the initial and residual A248197 searches."""

import argparse
from pathlib import Path


def read_report(path):
    found, unresolved = {}, set()
    for line in path.read_text().splitlines():
        kind, *fields = line.split()
        if kind == "witness":
            n, m, quotient = map(int, fields)
            if n in found or m <= 0 or quotient <= 0 or (n > 2 and m >= n*(n-1)):
                raise ValueError(f"invalid witness row {line}")
            found[n] = m, quotient
        elif kind == "unresolved":
            unresolved.add(int(fields[0]))
        elif kind == "failure":
            raise ValueError(f"counterexample row {line}")
    return found, unresolved


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("initial", type=Path)
    parser.add_argument("tail", type=Path)
    parser.add_argument("limit", type=int)
    parser.add_argument("--from", type=int, default=1, dest="start")
    parser.add_argument("--expect-unresolved", type=int, action="append", default=[])
    args = parser.parse_args()
    prefix, pending = read_report(args.initial)
    tail, remaining = read_report(args.tail)
    expected = set(range(args.start, args.limit+1))
    if (remaining != set(args.expect_unresolved) or set(tail) | remaining != pending
            or set(tail) & remaining or set(prefix) & pending):
        raise ValueError("the tail does not account for all missing cases")
    results = prefix | tail
    if set(results) != expected - remaining or not remaining <= expected:
        raise ValueError("reports do not cover the requested domain")
    for n in range(args.start, args.limit+1):
        if n not in remaining:
            print(n, *results[n], sep="\t")


if __name__ == "__main__":
    main()
