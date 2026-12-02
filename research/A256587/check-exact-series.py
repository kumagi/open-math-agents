"""Compare a generated table with independent enumeration and truncated evaluations."""
from array import array
from math import isqrt
from pathlib import Path
import sys

path=Path(sys.argv[1])
coeff=array('I')
with path.open() as inp:
    coeff.extend(int(line) for line in inp)
limit=len(coeff)-1
values=[u*u//16 for u in range(3,isqrt(16*limit+15)+1,2)]
small=min(65536,limit)
direct=[0]*(small+1)
for i,x in enumerate(values):
    if 3*x>small: break
    for j in range(i,len(values)):
        y=values[j]
        if x+2*y>small: break
        if not y%2: continue
        for k in range(j,len(values)):
            n=x+y+values[k]
            if n>small: break
            direct[n]+=1
assert all(a==b for a,b in zip(direct,coeff))
print('all coefficients compared individually through',small)

def verify(base,p):
    powers=[pow(base,v,p) for v in values]
    prefix=[0]
    for v in powers: prefix.append((prefix[-1]+v)%p)
    target=0
    for j,y in enumerate(values):
        if 2*y>limit: break
        if y%2==0: continue
        upper=len(values)-1
        acc=0
        for i in range(j+1):
            cap=limit-y-values[i]
            while upper>=j and values[upper]>cap: upper-=1
            if upper<j: break
            acc+=powers[i]*(prefix[upper+1]-prefix[j])
        target=(target+powers[j]*acc)%p
    observed=0
    for c in reversed(coeff): observed=(observed*base+c)%p
    assert target==observed
    print('direct truncated evaluation',base,'mod',p,'=',target)
for base,p in ((1,1000000007),(147,1000000007),(683,1000000009)):
    verify(base,p)
