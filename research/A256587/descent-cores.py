"""Enumerate the seeds of persistent failures for weights (1,3,9) and three 2 mod 3 entries."""
from argparse import ArgumentParser
from math import isqrt


def build(limit,r):
    mask=(1<<(limit+1))-1
    one=two=three=0
    values=[x*x for x in range(1,isqrt(limit)+1,2) if x*x%16==r]
    for v in values:
        if 9*v<=limit: three |= (two << (9*v))&mask
        if 3*v<=limit: two |= (one << (3*v))&mask
        one |= 1<<v
    unrestricted=one
    for w in (3,9):
        out=0
        for v in values:
            if w*v>limit: break
            out |= (unrestricted << (w*v))&mask
        unrestricted=out
    size=limit//8+1
    return [b.to_bytes(size,'little') for b in (unrestricted,three)]


def misses(limit):
    lists=[[],[]]
    for r,first in [(1,13),(9,5)]:
        tables=build(limit,r)
        for core in range(first,limit+1,16):
            if core%9!=3 and not(core%9==0 and core%27!=0): continue
            for result,table in zip(lists,tables):
                if not(table[core//8]>>(core%8))&1: result.append(core)
    return [sorted(a) for a in lists]


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('limit',type=int,nargs='?',default=2**24)
    n=parser.parse_args().limit
    lists=misses(n)
    for label,seeds in zip(('unordered variables','strictly increasing variables'),lists):
        print(label,'verified through',n,'missing seeds',len(seeds))
        print(' '.join(map(str,seeds)))
