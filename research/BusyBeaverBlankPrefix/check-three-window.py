"""Cross-check successive marked rows using an absolute tape with no width limit."""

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


MISSING = object()


def classify(entries, snapshot, marked_rows, check_half, limit):
    time, head, state, initial = snapshot
    marks = initial.copy()
    seen = set()
    history = []
    for t in range(time, limit + 1):
        relative = frozenset(cell - head for cell in marks)
        cfg = state, relative
        if cfg in seen:
            return 1, t, None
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
                        return 4, t, None
                else:
                    cut = high - old_head
                    if all(mark > cut for mark in relative ^ old_relative):
                        return 4, t, None
            history.append((state, head, relative))
        if head in marks:
            code = marked_rows[state]
            if code is MISSING:
                return 2, t, (t, head, state, marks)
            op = OPERATIONS[code]
        else:
            code, op = entries[state]
        if op is None:
            return 0, t + int(code != 0), None
        if t == limit:
            return 3, t, (t, head, state, marks)
        state, symbol, move = op
        if symbol:
            marks.add(head)
        else:
            marks.discard(head)
        head += move
    raise AssertionError("unreachable")


def closed_window(entries, marked, snapshot, radius):
    _, head, state, marks = snapshot
    initial = tuple(cell in marks for cell in range(head-radius, head+radius+1))
    waiting = [(state, initial)]
    reached = set(waiting)
    while waiting:
        q, word = waiting.pop()
        if word[radius]:
            if marked[q] is MISSING:
                return False
            op = OPERATIONS[marked[q]]
        else:
            _, op = entries[q]
        if op is None:
            return False
        target, symbol, move = op
        written = (*word[:radius], symbol, *word[radius+1:])
        for incoming in (False, True):
            result = (incoming, *written[:-1]) if move == -1 else (*written[1:], incoming)
            successor = target, result
            if successor not in reached:
                reached.add(successor)
                waiting.append(successor)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--half", action="store_true")
    mode.add_argument("--two", action="store_true")
    mode.add_argument("--three", action="store_true")
    parser.add_argument("--shard", type=int, choices=range(25))
    parser.add_argument("--limit", type=int, default=96)
    args = parser.parse_args()
    if args.limit < 8:
        parser.error("limit must include the first marked read")
    two_or_more = args.two or args.three
    check_half = args.half or two_or_more
    rows = tuple(enumerate(OPERATIONS))
    totals = [[0, 0, 0, 0, 0] for _ in range(9)]
    latest = [0] * 5
    certified = [0] * 7

    def record(start, outcome):
        category, end, _ = outcome
        totals[start][category] += 1
        latest[category] = max(latest[category], end)

    first_codes = rows if args.shard is None else (rows[args.shard],)
    for free in product(first_codes,rows,rows,rows):
        entries = (rows[6], *free)
        first = first_marked(tuple(op for _, op in entries))
        if first is None:
            continue
        marked = [MISSING] * 5
        start, _, first_state, _ = first
        for code in range(1, 21):
            marked[first_state] = code
            outcome = classify(entries, first, marked, check_half, args.limit)
            if not two_or_more:
                record(start, outcome)
            elif outcome[0] == 2:
                second = outcome[2]
                second_state = second[2]
                assert second_state != first_state and marked[second_state] is MISSING
                for second_code in range(25):
                    marked[second_state] = second_code
                    after_second = classify(entries, second, marked, True, args.limit)
                    if not args.three:
                        record(start, after_second)
                    elif after_second[0] == 2:
                        third = after_second[2]
                        third_state = third[2]
                        assert marked[third_state] is MISSING
                        for third_code in range(25):
                            marked[third_state] = third_code
                            end = classify(entries, third, marked, True, args.limit)
                            record(start, end)
                            if end[0] == 3:
                                for radius in range(len(certified)):
                                    if closed_window(entries, marked, end[2], radius):
                                        certified[radius] += 1
                                        break
                        marked[third_state] = MISSING
                marked[second_state] = MISSING

    if args.shard is not None:
        pass
    elif not two_or_more:
        assert sum(sum(row) for row in totals) == 20 * 78202
    elif args.limit == 96:
        assert sum(sum(row) for row in totals) == 25 * (4957350 if args.three else 596236)
    header = "first-one\thalt\trepeats\tneeds-row\tcutoff"
    print(header + ("\tdrifting" if check_half else ""))
    for time in range(3, 9):
        print(time, *totals[time][:5 if check_half else 4], sep="\t")
    if two_or_more:
        print("latest", *latest, sep="\t")
        if args.three:
            print("first-certified-radius", *certified, sep="\t")


if __name__ == "__main__":
    main()
