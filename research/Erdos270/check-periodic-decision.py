"""Compare every Laurent representation with the original factorial coefficients."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import runpy
import sys

m=runpy.run_path(str(Path(__file__).with_name('periodic-decision.py')))
limit=int(sys.argv[1])
x0=m['X0']
offsets=range(-15,limit+1)
even,odd=m['signed_components'](offsets,offsets)
size=max(h for table in (even,odd) for poly in table.values() for h in poly)+1
basis={}
for n in range(size+22):
    a=Q(factorial(2*n),factorial(3*n+1))
    basis[n]=(int(n==0),a,n*a,a/(n+1))
count=0
for offset in offsets:
    for parity,poly in enumerate((even[offset],odd[offset])):
        for k in range(1-size,22):
            got=sum(v*w for h,row in poly.items() if k+h>=0 for v,w in zip(row,basis[k+h]))
            want=0 if k<0 or 3*k+parity+offset<0 else Q(factorial(2*k+parity),factorial(3*k+parity+offset))
            assert got==want,(offset,parity,k,got,want)
            count+=1
print('exact factorial and principal-part coefficient checks',count,'offsets',min(offsets),max(offsets))
for p in (1,2,3,5,8,13):
    c=[(r*r+3*r+2)%8 for r in range(p)]
    d=[(r*r+5*r+1)%9 for r in range(p)]
    assert m['decide'](c,d)[0]=='transcendental'
    assert m['decide'](c*2,d*2)==m['decide'](c,d)
print('period doubling agrees on six variable profiles')
