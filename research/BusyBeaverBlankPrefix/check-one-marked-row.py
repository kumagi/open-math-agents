"""Cross-check the first marked row using an absolute tape with no width limit."""

import argparse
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


def classify(entries, first, instruction, check_half, limit):
    time, head, marked_state, initial = first
    state = marked_state
    marks = initial.copy()
    seen = set()
    history = []
    for t in range(time, limit + 1):
        relative = frozenset(cell - head for cell in marks)
        cfg = state, relative
        if cfg in seen:
            return 1
        seen.add(cfg)
        if check_half:
            low = high = head
            for old_state, old_head, old_relative in reversed(history):
                low, high = min(low, old_head), max(high, old_head)
                if old_state != state or old_head == head:
                    continue
                if head > old_head:
                    cut = low - old_head
                    if all(mark < cut for mark in relative ^ old_relative):
                        return 4
                else:
                    cut = high - old_head
                    if all(mark > cut for mark in relative ^ old_relative):
                        return 4
        history.append((state, head, relative))
        if head in marks:
            if state != marked_state:
                return 2
            op = instruction
        else:
            op = entries[state]
        if op is None:
            return 0
        if t == limit:
            return 3
        state, symbol, move = op
        if symbol:
            marks.add(head)
        else:
            marks.discard(head)
        head += move
    raise AssertionError("unreachable")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--half", action="store_true")
    parser.add_argument("--limit", type=int, default=96)
    args = parser.parse_args()
    if args.limit < 8:
        parser.error("limit must include the first marked read")
    totals = [[0, 0, 0, 0, 0] for _ in range(9)]
    for free in product(OPERATIONS, repeat=4):
        entries = (OPERATIONS[6], *free)
        first = first_marked(entries)
        if first is not None:
            for instruction in OPERATIONS[1:21]:
                category = classify(entries, first, instruction, args.half, args.limit)
                totals[first[0]][category] += 1
    assert sum(sum(row) for row in totals) == 20 * 78202
    header = "first-one\thalt\trepeats\tneeds-row\tcutoff"
    print(header + ("\tdrifting" if args.half else ""))
    for time in range(3, 9):
        print(time, *totals[time][:5 if args.half else 4], sep="\t")


if __name__ == "__main__":
    main()
