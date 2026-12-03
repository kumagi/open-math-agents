"""Recover every legal bottom pair from integer square roots at an extremal input."""
from math import isqrt

n = 613751464385
largest = isqrt(16*n+15)
largest -= (largest-1)%2
assert largest*largest//16 <= n < (largest+2)**2//16
for depth in range(1,46):
    z=largest-2*(depth-1)
    t=z*z//16
    b=n-t
    pairs=[]
    for y in range(3,min(z,isqrt(16*b+15))+1,2):
        s=y*y//16
        if not s%2 or s>b or 2*s<b:
            continue
        r=b-s
        x=isqrt(16*r+15)
        x -= (x-1)%2
        if x>=3 and x<=y and x*x//16==r:
            assert r<=s<=t and r+s+t==n
            pairs.append((r,s,t))
    assert bool(pairs) == (depth==45)
    if pairs:
        print(f"n={n} largest_root={largest} depth={depth} pairs={pairs}")

from bisect import bisect_right

limit=16383
values=[u*u//16 for u in range(3,isqrt(16*limit+15)+1,2)]
largest_t=[-1]*(limit+1)
for k,t in enumerate(values):
    for j,s in enumerate(values[:k+1]):
        if s%2==0:
            continue
        for r in values[:j+1]:
            if r+s+t>limit:
                break
            largest_t[r+s+t]=k
assert min(largest_t[2:])>=0
worst=max(bisect_right(values,m)-largest_t[m] for m in range(2,limit+1))
print(f"Prefix 2..{limit}: greatest exact depth {worst}")
