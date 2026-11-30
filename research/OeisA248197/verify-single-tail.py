"""Check contiguous single-index block logs and every skipped quotient interval."""

import argparse
import struct
from pathlib import Path


def end_state(report, n, qn, start, previous):
    lines = report.read_text().splitlines()
    anchor, *data, answer, completion = [line.split() for line in lines]
    assert anchor[0] == "anchor"
    m, p, q = map(int, anchor[1:])
    assert m == start-1
    if previous is not None:
        assert (m, p, q) == previous
    assert completion[0] == "complete"
    begin, stop, stop_p, stop_q = map(int, completion[1:])
    assert begin == start

    checked = skipped = 0
    for row in data:
        assert row[0] == "block"
        left, right, left_p, left_q, right_p, right_q, maybe = map(int, row[1:])
        assert (left, left_p, left_q) == (m, p, q)
        assert right > left and left_p < right_p and left_q < right_q
        lower = (left_q+1+qn+right+n-1)//(right+n)
        upper = (right_q+qn)//(left+1+n)
        assert maybe == int(lower <= upper)
        assert left < stop
        if maybe:
            checked += min(right, stop)-left
        else:
            skipped += right-left
        m, p, q = right, right_p, right_q

    if answer[0] == "unresolved":
        assert tuple(map(int, answer[1:])) == (n, stop)
        assert (m, p, q) == (stop, stop_p, stop_q)
    else:
        assert answer[0] == "witness" and data[-1][-1] == "1"
        witness_n, witness_m, quotient = map(int, answer[1:])
        assert witness_n == n and witness_m == stop and quotient > 0
        assert stop_q+qn == quotient*(n+stop)
        assert left < stop <= right
    assert checked+skipped == stop-begin+1
    print(f"{report.name}: {checked} scanned and {skipped} excluded by endpoints")
    return stop, stop_p, stop_q


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime_table", type=Path)
    parser.add_argument("n", type=int)
    parser.add_argument("anchor_report", type=Path)
    parser.add_argument("reports", nargs="+", type=Path)
    args = parser.parse_args()
    with args.prime_table.open("rb") as file:
        file.seek(8*args.n)
        qn, = struct.unpack("=Q", file.read(8))
    complete = args.anchor_report.read_text().splitlines()[-1].split()
    assert complete[0] == "complete"
    current = tuple(map(int, complete[2:]))
    for report in args.reports:
        current = end_state(report, args.n, qn, current[0]+1, current)
    print("final", args.n, *current)


if __name__ == "__main__":
    main()
