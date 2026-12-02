"""Check exact local Fourier constraints for every period in a bounded strip."""
from fractions import Fraction
from itertools import product
from math import lcm, prod
from pathlib import Path
import argparse
import runpy

mod = runpy.run_path(str(Path(__file__).with_name("periodic-decision.py")))
zero = (0,0,0)


def block_choices(lo,hi):
    even, odd = mod['components'](hi+1)
    pairs = [(c,d) for c in range(lo,hi+1) for d in range(c,hi+2)]
    polys = [mod['combine']((1,0,even[c]),(1,0,odd[d])) for c,d in pairs]
    groups = []
    for h in range(max(map(len,polys))):
        pool = {}
        for pair,poly in zip(pairs,polys):
            v = tuple(poly[h][1:]) if h < len(poly) else zero
            pool.setdefault(v,[]).append(pair)
        groups.append(pool)
    den = lcm(*(v.denominator for pool in groups for key in pool for v in key))
    return [{tuple(int(den*v) for v in key):pairs for key,pairs in pool.items()} for pool in groups]


def halves(groups):
    sides = [[],[]]
    sizes = [1,1]
    for h in sorted(range(len(groups)),key=lambda i:-len(groups[i])):
        i = sizes.index(min(sizes))
        sides[i].append(h)
        sizes[i] *= len(groups[h])
    return sorted(sides,key=lambda side:prod(len(groups[h]) for h in side))


def totals(groups, side):
    for choice in product(*(groups[h] for h in side)):
        yield tuple(map(sum,zip(*choice))) if choice else zero, choice


def check(lo,hi):
    groups = block_choices(lo,hi)
    left,right = halves(groups)
    lookup = {}
    for key,choice in totals(groups,left):
        lookup.setdefault(key,[]).append(choice)
    matches = 0
    for key,choice in totals(groups,right):
        matches += len(lookup.get(tuple(-v for v in key),[]))
    return [len(g) for g in groups],matches

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('low',type=int);p.add_argument('high',type=int)
    args=p.parse_args()
    print(args.low,args.high,*check(args.low,args.high))
