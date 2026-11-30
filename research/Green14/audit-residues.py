"""Replay binary residue refutations without the search heuristic."""

import argparse
import struct
from pathlib import Path


def geometry(n, extended=False):
    triples = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            candidates = [2*i-j, 2*j-i]
            if (i+j)%2 == 0:
                candidates.append((i+j)//2)
            mask = sum(1 << k for k in candidates if 0 <= k and (extended or k < n))
            triples[i][j] = triples[j][i] = mask
    rows = {a+n*d: sum(1 << (a+t*d) for t in range(19))
            for d in range(1, (n-1)//18+1) for a in range(n-18*d)}
    return triples, rows


def initial(n, allowed):
    return ((), 0, sum(1 << i for i in range(n) if not (allowed >> (i%19)) & 1))


def transitions(n, allowed, source, triples, rows):
    frontier = [initial(n, allowed)]
    def red_branch(reds, red, blue, i):
        for j in reds:
            blue |= triples[i][j]
        assert not ((red | 1 << i) & blue)
        return ((i, *reds), red | 1 << i, blue)
    for (action,) in struct.iter_unpack('<H', source):
        reds, red, blue = frontier.pop()
        if action < n:
            bit = 1 << action
            assert not ((red | blue) & bit)
            frontier.append((reds, red, blue | bit))
            frontier.append(red_branch(reds, red, blue, action))
            kind = 'split'
        else:
            line = rows[action]
            assert not (red & line)
            choices = line & ~blue
            if choices:
                assert choices & (choices-1) == 0
                i = choices.bit_length() - 1
                frontier.append(red_branch(reds, red, blue, i))
                kind = 'force'
            else:
                kind = 'close'
        yield action, kind, frontier
    assert not frontier


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('length', type=int)
    p.add_argument('certificates', nargs='+', type=Path)
    a = p.parse_args()
    triples, rows = geometry(a.length)
    for path in a.certificates:
        mask = int(path.stem)
        counts = {'split': 0, 'force': 0, 'close': 0}
        for _, kind, _ in transitions(a.length, mask, path.read_bytes(), triples, rows):
            counts[kind] += 1
        assert counts['close'] == counts['split'] + 1
        print(a.length, mask, *counts.values(), sep='\t')


if __name__ == '__main__':
    main()
