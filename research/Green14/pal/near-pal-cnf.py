"""Reflection-orient an avoiding word with at most one asymmetric pair."""
import argparse
from itertools import combinations
from pathlib import Path


def rows(length, size):
    for d in range(1, (length-1)//(size-1)+1):
        for a in range(length-(size-1)*d):
            yield tuple(a+d*i+1 for i in range(size))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("length", type=int)
    args = parser.parse_args()
    n = args.length
    clauses = [tuple(-j for j in row) for row in rows(n, 3)]
    clauses.extend(rows(n, 19))
    defects = tuple(range(n+1, n+(n//2)+1))
    for i, flag in enumerate(defects, 1):
        j = n+1-i
        clauses.extend(((-i, j), (-i,-j,-flag), (i,j,-flag), (-i,j,flag), (i,-j,flag)))
    clauses.extend((-i,-j) for i,j in combinations(defects,2))
    with args.output.open("w") as handle:
        print("p", "cnf", n+len(defects), len(clauses), file=handle)
        for clause in clauses:
            print(*clause, 0, file=handle)


if __name__ == "__main__":
    main()
