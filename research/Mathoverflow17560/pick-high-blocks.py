"""Identify quick-grid blocks that need tighter certified logarithm bounds."""

import argparse
import re
from pathlib import Path

BITS = 64
SCALE = 1 << BITS


def series(u, v, odd_exponents):
    return 2*sum(SCALE*(u-v)**e//((u+v)**e*e) for e in odd_exponents)


LOG_TWO = series(2, 1, range(1, 48, 2))
GRID = [series(j, 1024, range(1, 48, 2)) for j in range(1024, 2048)]


def bounds(m):
    k = m.bit_length()-1
    base = 1 << k
    u = 1024*m
    j = u//base
    lo = k*LOG_TWO + GRID[j-1024] + series(u, j*base, (1, 3, 5))
    return lo, lo+49*k+56


TWO = bounds(2)
THREE = bounds(3)


def checks(m, label):
    if m & (m-1) == 0:
        return True
    if label == 0:
        return False
    ml, mh = bounds(m)
    _, lh = bounds(label)
    nl, _ = bounds(label+1)
    return lh*TWO[1] < ml*THREE[0] and mh*THREE[1] < nl*TWO[0]


def failing_module(source):
    labels = re.findall(r'def entries\d+ : List ℕ := \[([^]]+)\]', source)
    starts = list(map(int, re.findall(r'checkBlockWith gridTest (\d+) entries\d+', source)))
    if len(labels) != len(starts) or not starts:
        raise ValueError('unexpected generated block layout')
    for start, arr in zip(starts, labels):
        for m, label in enumerate(map(int, arr.split(',')), start):
            if not checks(m, label):
                return True
    return False


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('build', type=Path)
    p.add_argument('--start', type=int, default=0)
    args = p.parse_args()
    for file in sorted(args.build.glob('BoundsBlock*.lean'),
                       key=lambda f: int(f.stem.removeprefix('BoundsBlock'))):
        i = int(file.stem.removeprefix('BoundsBlock'))
        if i >= args.start and failing_module(file.read_text()):
            print(i, flush=True)


if __name__ == '__main__':
    main()
