"""Cross-check the first marked row using an absolute tape with no width limit."""

from itertools import product


def decode(code):
    if code in range(1, 21):
        state, instruction = divmod(code - 1, 4)
        return state, instruction >= 2, 2 * (instruction % 2) - 1
    return None


OPERATIONS = tuple(map(decode, range(25)))


def first_marked(entries):
    marks = set()
    head = state = 0
    for time in range(9):
        if head in marks:
            return time, head, state, marks
        op = entries[state]
        if op is None:
            return None
        state, symbol, move = op
        if symbol:
            marks.add(head)
        head += move
    return None


def classify(entries, first, instruction):
    time, head, marked_state, initial = first
    state = marked_state
    marks = initial.copy()
    seen = set()
    for t in range(time, 97):
        cfg = state, frozenset(cell - head for cell in marks)
        if cfg in seen:
            return 1
        seen.add(cfg)
        if head in marks:
            if state != marked_state:
                return 2
            op = instruction
        else:
            op = entries[state]
        if op is None:
            return 0
        if t == 96:
            return 3
        state, symbol, move = op
        if symbol:
            marks.add(head)
        else:
            marks.discard(head)
        head += move
    raise AssertionError("unreachable")


def main():
    totals = [[0, 0, 0, 0] for _ in range(9)]
    for free in product(OPERATIONS, repeat=4):
        entries = (OPERATIONS[6], *free)
        first = first_marked(entries)
        if first is not None:
            for instruction in OPERATIONS[1:21]:
                totals[first[0]][classify(entries, first, instruction)] += 1
    assert sum(sum(row) for row in totals) == 20 * 78202
    print("first-one\thalt\trepeats\tneeds-row\tcutoff")
    for time in range(3, 9):
        print(time, *totals[time], sep="\t")


if __name__ == "__main__":
    main()
