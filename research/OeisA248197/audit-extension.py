"""Check an exact witness tail against its independent double-prime rank audit."""

import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("rank_audit", type=Path)
    args = parser.parse_args()
    expected = set()
    for line in args.report.read_text().splitlines():
        kind, *fields = line.split()
        assert kind not in {"failure", "unresolved"}
        if kind == "witness":
            n, m, q = map(int, fields)
            assert (n, m, q) not in expected
            expected.add((n, m, q))
    checked = set()
    for line in args.rank_audit.read_text().splitlines():
        n, p_n, q_n, m, p_m, q_m, q = map(int, line.split())
        assert n <= p_n <= q_n and m <= p_m <= q_m and q_n+q_m == (n+m)*q
        assert (n, m, q) not in checked
        checked.add((n, m, q))
    assert expected and expected == checked
    print(f"{len(checked)} independent double-prime rank audits agree")


if __name__ == "__main__":
    main()
