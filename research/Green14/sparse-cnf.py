"""Generate the exact sparse-coloring CNF for a finite interval."""

import argparse
import sys


def progressions(length, terms):
    for step in range(1, (length-1)//(terms-1)+1):
        for start in range(1, length-(terms-1)*step+1):
            yield [start+j*step for j in range(terms)]


def generate(length, cap):
    clauses = [[-i for i in row] for row in progressions(length, 3)]
    clauses.extend(progressions(length, 19))

    def at_least(prefix, count):
        return length+(prefix-1)*cap+count

    for prefix in range(1, length+1):
        clauses.append([-prefix, at_least(prefix, 1)])
        if prefix == 1:
            continue
        clauses.append([-prefix, -at_least(prefix-1, cap)])
        for count in range(1, cap+1):
            clauses.append([-at_least(prefix-1, count), at_least(prefix, count)])
        for count in range(2, cap+1):
            clauses.append([-prefix, -at_least(prefix-1, count-1), at_least(prefix, count)])
    return length+length*cap, clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    parser.add_argument("cap", type=int)
    args = parser.parse_args()
    if not 1 <= args.cap <= args.length:
        parser.error("require 1 <= cap <= length")
    variables, clauses = generate(args.length, args.cap)
    print(f"p cnf {variables} {len(clauses)}")
    for clause in clauses:
        print(*clause, 0)

if __name__ == "__main__":
    main()
