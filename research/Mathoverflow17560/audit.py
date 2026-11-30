"""Verify logarithm inequalities with integer bounds and a rational tail."""

import argparse
import math
from pathlib import Path

SCALE = 1 << 160
TERMS = 60
assert 18*SCALE <= 8*3**(2*TERMS+1)


def small_lower(u, v):
    """Lower endpoint for SCALE*log(u/v), where 1 <= u/v <= 2."""
    assert 0 < v <= u <= 2*v
    return 2*sum(SCALE*(u-v)**k//((u+v)**k*k) for k in range(1, 2*TERMS, 2))


LOG_TWO_LOWER = small_lower(2, 1)


def bound_log(m):
    assert m > 0
    k = m.bit_length()-1
    lo = k*LOG_TWO_LOWER + small_lower(m, 1 << k)
    return lo, lo + (2*TERMS+1)*(k+1)


LOG_TWO = bound_log(2)
LOG_THREE = bound_log(3)


def separates(m, n):
    mlo, mhi = bound_log(m)
    _, nhi = bound_log(n)
    next_lo, _ = bound_log(n+1)
    return nhi*LOG_TWO[1] < mlo*LOG_THREE[0] and mhi*LOG_THREE[1] < next_lo*LOG_TWO[0]


def audit(paths, small):
    checks = 0
    for path in paths:
        for row in path.read_text().splitlines():
            tag, *fields = row.split()
            if tag == 'closest':
                m, n = map(int, fields[:2])
                assert separates(m, n), (m, n)
                checks += 1
    for m in range(1, small+1):
        if m & (m-1):
            guess = math.floor(m**(math.log(3)/math.log(2)))
            assert any(separates(m, guess+d) for d in (0, -1, 1)), m
            checks += 1
    print(f"{checks} pairs passed the independent integer interval check")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('outputs', nargs='*', type=Path)
    parser.add_argument('--small', type=int, default=1024)
    a = parser.parse_args()
    audit(a.outputs, a.small)
