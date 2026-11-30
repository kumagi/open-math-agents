"""Classify blank rows by the first nonblank reading or an earlier halt."""

from collections import Counter
from itertools import product


def observe(table):
    marks = set()
    state = head = 0
    for steps in range(9):
        if head in marks:
            return "read-one", steps, state
        code = table[state]
        if code == 0:
            return "halts", steps, 0
        state, instruction = divmod(code - 1, 4)
        if state == 5:
            return "halts", steps + 1, 0
        if instruction >= 2:
            marks.add(head)
        head += 1 if instruction % 2 else -1
    return "nonhalting", 0, 0


def main():
    result = Counter(observe((6, *free)) for free in product(range(25), repeat=4))
    for n in range(10):
        count = result["halts", n, 0]
        if count:
            print("halts", n, count, sep="\t")
    for n in range(9):
        by_state = [result["read-one", n, q] for q in range(5)]
        if any(by_state):
            print("read-one", n, *by_state, sum(by_state), sep="\t")
    print("nonhalting", result["nonhalting", 0, 0], sep="\t")


if __name__ == "__main__":
    main()
