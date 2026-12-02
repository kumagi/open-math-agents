"""Eliminate periodic block types by exact one-coordinate congruences."""
from math import gcd, isqrt, lcm
from pathlib import Path
import argparse
import runpy

mod = runpy.run_path(str(Path(__file__).with_name('periodic-decision.py')))


def columns(lo,hi):
    even, odd = mod['signed_components'](range(lo,hi+1),range(lo,hi+2))
    pairs = [(c,d) for c in range(lo,hi+1) for d in range(c,hi+2)]
    lags = sorted(set().union(*(poly.keys() for poly in (*even.values(),*odd.values()))))
    cols = []
    for j in range(1,4):
        rows = []
        for h in lags:
            raw = [(even[c][h][j] if h in even[c] else 0)
                   +(odd[d][h][j] if h in odd[d] else 0) for c,d in pairs]
            rows.append(raw)
        den = lcm(*(v.denominator for row in rows for v in row))
        cols.append([[int(v*den) for v in row] for row in rows])
    return pairs,cols


def plus(a,b,p):
    if len(a)==p or len(b)==p:
        return set(range(p))
    return {(x+y)%p for x in a for y in b}


def unsupported(rows,active,p):
    vals = [{row[i]%p for i in active} for row in rows]
    prefix=[{0}]
    for v in vals:
        prefix.append(plus(prefix[-1],v,p))
    if 0 not in prefix[-1]:
        return set(active)
    suffix={0}
    bad=set()
    for h in reversed(range(len(rows))):
        support=plus(prefix[h],suffix,p)
        if len(support)<p:
            bad.update(i for i in active if (-rows[h][i])%p not in support)
        suffix=plus(suffix,vals[h],p)
    return bad


def sieve(lo,hi):
    pairs,cols=columns(lo,hi)
    primes=[p for p in range(2,2*hi+43) if all(p%q for q in range(2,isqrt(p)+1))]
    active=set(range(len(pairs)))
    while active:
        old=len(active)
        for j,rows in enumerate(cols):
            g=gcd(*(row[i] for row in rows for i in active))
            if not g: continue
            reduced=[[v//g for v in row] for row in rows]
            for p in reversed(primes):
                bad=unsupported(reduced,active,p)
                if bad:
                    active.difference_update(bad)
                    print('coordinate',('J','T','B1')[j],'prime',p,'removed',len(bad),'remaining',len(active),flush=True)
                    break
            if len(active)<old: break
        if old==len(active): break
    print('strip',lo,hi,'survivors',len(active),[pairs[i] for i in sorted(active)[:15]],flush=True)
    return active

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('low',type=int);parser.add_argument('high',type=int)
    args=parser.parse_args()
    sieve(args.low,args.high)
