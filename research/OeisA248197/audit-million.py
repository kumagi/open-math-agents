"""Check the split tail and all 1,070 independent rank audits."""

import argparse
from pathlib import Path


def rows(path, tag):
    return [tuple(map(int, line.split()[1:])) for line in path.read_text().splitlines()
            if line.startswith(tag + "\t")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("anchored_prefix", type=Path)
    parser.add_argument("anchored_tail", type=Path)
    parser.add_argument("ranks", type=Path)
    args = parser.parse_args()

    prefix = rows(args.original, "witness")
    prefix_check = rows(args.anchored_prefix, "witness")
    tail = rows(args.anchored_tail, "witness")
    assert len(prefix) == 1068 and len(tail) == 2
    assert set(prefix) == set(prefix_check)
    assert all(20_000_000 < m <= 1_000_000_000 for _, m, _ in prefix)
    assert all(1_000_000_000 < m for _, m, _ in tail)
    assert rows(args.anchored_prefix, "unresolved") == [
        (523122, 1_000_000_000), (981124, 1_000_000_000)]
    assert not rows(args.anchored_tail, "unresolved")
    progress = rows(args.original, "progress")
    assert progress[-1][0] >= 1_000_000_000 and progress[-1][1] == 2

    [(first, last, p, q)] = rows(args.anchored_prefix, "complete")
    assert first == 20_000_001 and last == 1_000_000_000
    assert rows(args.anchored_tail, "anchor") == [(last, p, q)]
    [(first, last, _, _)] = rows(args.anchored_tail, "complete")
    assert first == 1_000_000_001 and last >= max(m for _, m, _ in tail)

    checked = set()
    for line in args.ranks.read_text().splitlines():
        n, p_n, q_n, m, p_m, q_m, quotient = map(int, line.split())
        assert n <= p_n <= q_n and m <= p_m <= q_m
        assert q_n + q_m == (n+m)*quotient
        checked.add((n, m, quotient))
    assert len(checked) == 1070 and checked == set(prefix + tail)
    print("All 1,070 tail witnesses agree with the rank audit.")


if __name__ == "__main__":
    main()
