"""Independent exact comparisons for the two projection formulas and recurrences."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import runpy

def sequences(m,s):
    if m<0: return 0
    return sum(Q(1, factorial(2*h+s)*factorial(m-3*h)) for h in range(m//3+1))

root=Path(__file__).parent
decision=runpy.run_path(str(root/'periodic-decision.py'))
limit=120
e,o=decision['components'](limit)
u=[sequences(m,0) for m in range(limit+1)]
v=[sequences(m,1) for m in range(limit+1)]
for m in range(limit):
    assert 2*(m+1)*u[m+1]==2*u[m]+(3*v[m-2] if m>=2 else 0)
    assert (2*m+5)*v[m+1]==2*v[m]+3*u[m+1]
for c in range(2,limit+1):
    assert 3*sum(row[3] for row in e[c])==-sequences(c-3,1)
    assert 3*sum(row[3] for row in o[c])==sequences(c-2,0)
    for h,row in enumerate(e[c]):
        want=Q(-1,3*factorial(2*h+1)*factorial(c-3-3*h)) if c>=3+3*h else 0
        assert row[3]==want
    for h,row in enumerate(o[c]):
        want=Q(1,3*factorial(2*h)*factorial(c-2-3*h)) if c>=2+3*h else 0
        assert row[3]==want
for p in range(1,5):
    last=1
    for m in range(1,limit):
        if not (u[m]>p*v[m-1] and v[m-1]>p*u[m+1]): last=m+1
    assert last==[4,16,49,112][p-1]
print('all lag-wise primitive coefficients and both factorial recurrences agree through 120')
print('exact fractions reproduce interval cutoff for periods 1 through 4')
