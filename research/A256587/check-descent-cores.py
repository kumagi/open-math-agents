"""Verify the seed search by directly enumerating the first two coordinates."""
from math import isqrt
from pathlib import Path
from runpy import run_path

root=Path(__file__).resolve().parent
api=run_path(str(root/'descent-cores.py'))
small=api['misses'](4096)
published=(root/'descent-cores-check.log').read_text().splitlines()
tables=[set(map(int,published[i].split())) for i in (1,3)]


def direct(n):
    r=1 if n%16==13 else 9
    vals=[x for x in range(1,isqrt(n)+1,2) if x*x%16==r]
    unrestricted=strict=False
    for x in vals:
        for y in vals:
            t=n-x*x-3*y*y
            if t<=0: break
            if t%9: continue
            z=isqrt(t//9)
            if 9*z*z==t and z*z%16==r:
                unrestricted=True
                if x<y<z: return True,True
    return unrestricted,strict


def verify(n):
    expected=[n not in t for t in tables]
    assert list(direct(n))==expected,(n,expected)


for n in range(1,4097):
    if n%8==5 and (n%9==3 or n%9==0 and n%27!=0): verify(n)
assert all(sorted(n for n in full if n<=4096)==part for full,part in zip(tables,small))
for n in [max(tables[1]),max(tables[1])-144,max(tables[1])+144]:
    if n%9==3 or n%9==0 and n%27!=0: verify(n)
print('all admissible reduced seeds through 4096 and samples around the largest listed strict failure')
