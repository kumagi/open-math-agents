"""DIMACS and direct witness audit for reflection-invariant (3,19)-avoiding words."""
import argparse
from pathlib import Path


def reflect_index(n, i):
    return min(i, n - 1 - i) + 1


def arithmetic_rows(n, length):
    for step in range(1, (n - 1) // (length - 1) + 1):
        for start in range(n - (length - 1) * step):
            yield tuple(start + i * step for i in range(length))


def write_cnf(n, target):
    clauses = set()
    for sign, length in ((-1, 3), (1, 19)):
        for row in arithmetic_rows(n, length):
            clause = tuple(sorted({sign * reflect_index(n, i) for i in row}))
            clauses.add(clause)
    lines = [f"p cnf {(n+1)//2} {len(clauses)}"]
    lines.extend(" ".join(map(str, clause)) + " 0" for clause in sorted(clauses))
    target.write_text("\n".join(lines) + "\n")
    print(n, (n+1)//2, len(clauses), sep="\t")


def audit_witness(n, path):
    assignment = {}
    for line in path.read_text().splitlines():
        if line.startswith("v "):
            for signed in map(int, line.split()[1:]):
                if signed:
                    i = abs(signed)
                    assert i not in assignment
                    assignment[i] = signed > 0
    assert set(assignment) == set(range(1, (n+1)//2+1))
    word = [assignment[reflect_index(n, i)] for i in range(n)]
    assert word == word[::-1]
    for row in arithmetic_rows(n, 3):
        assert not all(word[i] for i in row)
    for row in arithmetic_rows(n, 19):
        assert any(word[i] for i in row)
    print(" ".join(str(i-1) for i, red in sorted(assignment.items()) if red))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("cnf", "audit"))
    parser.add_argument("n", type=int)
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    if args.n < 3:
        parser.error("n must be at least 3")
    (write_cnf if args.mode == "cnf" else audit_witness)(args.n, args.path)
