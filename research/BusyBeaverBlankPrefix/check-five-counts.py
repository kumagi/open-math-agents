"""Enumerate all encoded blank rows of five-state machines starting with 0RB."""
import argparse
from collections import Counter
from itertools import product


def always_fresh(table, state, direction):
    for _ in range(5):
        code = table[state]
        if code == 0:
            return False
        state, action = divmod(code - 1, 4)
        if state == 5 or action % 2 != direction:
            return False
    return True


def classify(table):
    state = 0
    seen = set()
    elapsed = 0
    while state not in seen:
        seen.add(state)
        code = table[state]
        if code == 0:
            return "halt", elapsed, False
        next_state, action = divmod(code - 1, 4)
        if next_state == 5:
            return "halt", elapsed, False
        if action >= 2:
            return "mark", elapsed, always_fresh(table, state, action % 2)
        state = next_state
        elapsed += 1
    return "cycle", 0, False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directed", action="store_true")
    args = parser.parse_args()
    counts = Counter(classify((6, *rows)) for rows in product(range(25), repeat=4))
    if args.directed:
        directed = [counts["mark", elapsed, True] for elapsed in range(1, 5)]
        print(f"straight\t{sum(directed)}")
        for elapsed, count in enumerate(directed, 1):
            print(f"{elapsed}\t{count}")
    else:
        print(f"total\t{sum(counts.values())}")
        print(f"cycle\t{counts['cycle', 0, False]}")
        for elapsed in range(1, 5):
            mark = counts["mark", elapsed, False] + counts["mark", elapsed, True]
            print(f"{elapsed}\t{mark}\t{counts['halt', elapsed, False]}")


if __name__ == "__main__":
    main()
