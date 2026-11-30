"""Check consecutive scan coverage and extract exact margin records."""

import argparse
import sys
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("reports", nargs="+", type=Path)
    parser.add_argument("--end", required=True, type=int)
    args = parser.parse_args()
    expected, maximum, records, returns, near = 2, -1, 0, [], []
    for report in args.reports:
        first, retries = expected, 0
        with report.open() as stream:
            for line in stream:
                tag, *row = line.split()
                if tag == "complete":
                    assert list(map(int, row)) == [first, expected-1, retries, 0]
                    assert not stream.read()
                    break
                assert tag == "digit"
                n, digit, margin, precision_guard = map(int, row)
                assert n == expected and 0 <= digit < n
                assert margin == min(digit, n-1-digit)
                retries += precision_guard != 24
                if margin > maximum:
                    maximum = margin
                    records += 1
                    print(n, digit, margin, sep="\t")
                if margin == 0:
                    returns.append(n)
                if margin <= 1:
                    near.append(n)
                expected += 1
            else:
                raise ValueError(f"incomplete certificate {report}")
    assert expected == args.end+1
    print(f"n ≤ {args.end}, {records} strict margin records, maximum {maximum}",
          file=sys.stderr)
    print("margin zero:", *returns, file=sys.stderr)
    print("last margin at most one:", near[-1], file=sys.stderr)


if __name__ == "__main__":
    main()
