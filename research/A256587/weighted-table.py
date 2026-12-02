"""Recompute the nine printed congruence tables by exhaustive modular arithmetic."""
from itertools import product
from math import gcd

pairs = [(1,c) for c in (2,3,4,5,6,8,9)] + [(2,2),(2,3)]
for b,c in pairs:
    g = 3 if c in (3,6,9) else 5 if c == 5 else 1
    modulus = 32*g
    divisors = [d for d in range(1,2*b*c+1)
                if (2*b*c)%d == 0 and all(d%(p*p) for p in (2,3,5))]
    bad = {d*s*s%modulus for d in divisors for s in range(modulus)}
    shifts = sorted({x+b*y+c*z for x,y,z in product((1,9), repeat=3)})
    row = []
    for n in range(2*g):
        chosen = next(e for e in shifts
                      if (16*n+e)%32 and gcd(16*n+e,g)==1 and (16*n+e)%modulus not in bad)
        row.append(chosen)
    print((b,c), row)
