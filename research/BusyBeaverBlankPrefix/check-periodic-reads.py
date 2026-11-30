"""Count blank-read runs whose marked cells are never revisited."""

from collections import Counter
from itertools import product

from importlib import import_module

classify = import_module("check-five-counts").classify


def hits_on_shift(mark, phase, drift, minimum):
    difference = mark - phase
    if drift == 0:
        return difference == 0
    shift, remainder = divmod(difference, drift)
    return remainder == 0 and shift >= minimum


def no_revisit(table):
    first_visit = {}
    positions = []
    marks = []
    state = position = 0
    while state not in first_visit:
        first_visit[state] = len(positions)
        positions.append(position)
        code = table[state]
        if code == 0:
            return False
        state, action = divmod(code - 1, 4)
        if state == 5:
            return False
        if action >= 2:
            marks.append(len(positions) - 1)
        position += 1 if action % 2 else -1

    prefix = first_visit[state]
    drift = position - positions[prefix]
    for index in marks:
        mark = positions[index]
        if index < prefix:
            if mark in positions[index + 1 : prefix]:
                return False
            if any(hits_on_shift(mark, phase, drift, 0)
                   for phase in positions[prefix:]):
                return False
        else:
            if any(hits_on_shift(mark, positions[phase], drift, int(phase <= index))
                   for phase in range(prefix, len(positions))):
                return False
    return True


def main():
    extra = Counter()
    total = baseline = 0
    for rows in product(range(25), repeat=4):
        table = (6, *rows)
        kind, elapsed, directed = classify(table)
        known = kind == "cycle" or directed
        certified = no_revisit(table)
        if known:
            baseline += 1
            assert certified
        if certified:
            total += 1
            if not known:
                assert kind == "mark"
                extra[elapsed] += 1
    print(f"previous\t{baseline}")
    print(f"periodic\t{total}")
    print(f"extra\t{total - baseline}")
    for elapsed in range(1, 5):
        print(f"{elapsed}\t{extra[elapsed]}")


if __name__ == "__main__":
    main()
