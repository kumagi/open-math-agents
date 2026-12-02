"""Cross-check the NTT table against rational partial fractions and the original factorial sums."""
from fractions import Fraction as Q
from math import factorial
import runpy
import sys

m=runpy.run_path(str(__import__('pathlib').Path(__file__).with_name('shift-rank.py')))
p=998244353
def mod(x): return x.numerator*pow(x.denominator,-1,p)%p
def rows(path):
    for line in open(path):
        a=line.split()
        if a and a[0]=='row': yield int(a[1]),list(map(int,a[2:]))
data=list(rows(sys.argv[1]))
bound=max(c for c,_ in data)
B=m['coefficients'](bound)
for c,nums in data:
    F,D=m['vectors'](c,B)
    assert nums==[mod(v) for v in F[1:]+D[1:]], c
print('exact rational and modular rows agree:',len(data),'rows, maximum shift',bound)
N=110
a=[Q(factorial(2*k),factorial(3*k+1)) for k in range(N+1)]
basis=(Q(1),sum(a),sum(k*u for k,u in enumerate(a)),sum(u/(k+1) for k,u in enumerate(a)))
for c in range(31):
    F,D=m['vectors'](c,B)
    f=sum(Q(factorial(2*k),factorial(3*k+c))+Q(factorial(2*k+1),factorial(3*k+c+1)) for k in range(N+1))
    d=sum(Q(factorial(2*k+1)*(3*k+c+1),factorial(3*k+c+2)) for k in range(N+1))
    assert abs(f-m['dot'](basis,F))<Q(1,10**100)
    assert abs(d-m['dot'](basis,D))<Q(1,10**100)
print('original factorial sums agree with specialized expressions to 100 decimal places at shifts 0..30')
