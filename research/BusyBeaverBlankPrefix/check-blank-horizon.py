"""Independently count by simulating at most 25 blank reads."""

from itertools import product


def survives(rows):
    tape = set()
    head = state = 0
    for _ in range(25):
        if head in tape:
            return False
        instruction = rows[state] - 1
        if instruction < 0 or instruction >= 20:
            return False
        if instruction & 2:
            tape.add(head)
        head += 1 if instruction & 1 else -1
        state = instruction >> 2
    return True


if __name__ == "__main__":
    print(sum(survives((6, *tail)) for tail in product(range(25), repeat=4)))
