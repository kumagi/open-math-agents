"""Enumerate all encoded blank rows of five-state machines starting with 0RB."""
from collections import Counter
from itertools import product


def classify(table):
    state = 0
    seen = set()
    elapsed = 0
    while state not in seen:
        seen.add(state)
        code = table[state]
        if code == 0:
            return "halt", elapsed
        state, action = divmod(code - 1, 4)
        if state == 5:
            return "halt", elapsed
        if action >= 2:
            return "mark", elapsed
        elapsed += 1
    return "cycle", 0


def main():
    counts = Counter(classify((6, *rows)) for rows in product(range(25), repeat=4))
    print(f"total\t{sum(counts.values())}")
    print(f"cycle\t{counts['cycle', 0]}")
    for elapsed in range(1, 5):
        print(f"{elapsed}\t{counts['mark', elapsed]}\t{counts['halt', elapsed]}")


if __name__ == "__main__":
    main()
