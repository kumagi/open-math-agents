"""Decide rationality of any specified periodic integer half-linear offsets."""
import argparse
from fractions import Fraction as Q
from math import factorial

X0 = Q(4, 27)
ZERO = (Q(0),) * 4
ONE, J, T, B1 = tuple(tuple(Q(i == k) for i in range(4)) for k in range(4))


def combine(*terms):
    """Sum (scalar, shift, polynomial) terms in the variable u=x0/x."""
    length = max((shift + len(poly) for _, shift, poly in terms), default=0)
    out = [list(ZERO) for _ in range(length)]
    for scalar, shift, poly in terms:
        for h, vec in enumerate(poly, start=shift):
            for j, entry in enumerate(vec):
                out[h][j] += scalar * entry
    while out and not any(out[-1]):
        out.pop()
    return tuple(map(tuple, out))


def primitives(limit):
    B = {2: combine((6, 0, [J]), (2/X0, 1, [ONE]), (-2/X0, 1, [J]), (-6/X0, 1, [T])),
         3: (B1,),
         4: combine((Q(6,5), 0, [J]), (-Q(2,5)/X0, 1, [ONE]),
                    (Q(2,5)/X0, 1, [J]), (-Q(6,5)/X0, 1, [T]))}
    for s in range(5, limit + 1):
        a = Q(s-3, 3)
        r = 1 / (a + Q(1,2))
        B[s] = combine((r, 0, [J]), (-r/(9*a*X0), 1, [ONE]), (r*a/X0, 1, [J]),
                       (-r/X0, 1, [T]), (r*(Q(1,9)-a*a)/X0, 1, B[s-3]))
    return B


def partial(last, numerator, B):
    terms = []
    for s in range(2, last+1):
        residue = Q((-1)**(s-2), 3*factorial(s-2)*factorial(last-s))
        terms.append((residue * numerator(-Q(s,3)), 0, B[s]))
    return combine(*terms)


def components(limit):
    B = primitives(limit+1)
    even = {0: combine((1,0,[J]), (3,0,[T])), 1: (J,)}
    odd = {0: combine((1,0,[J]), (2,0,[T])),
           1: combine((Q(2,3),0,[J]), (-Q(1,9),0,B[2]))}
    for c in range(2, limit+1):
        even[c] = partial(c, lambda k: 1, B)
        odd[c] = partial(c+1, lambda k: 2*k+1, B)
    return even, odd


def theta(poly):
    """Apply x*d/dx to a Laurent combination of (1,J,T,B1)."""
    out = {}
    for h, row in poly.items():
        one, j, t, b = row
        same = (-h*one-t/9, -h*j+t/9+b, -h*t+j, -(h+1)*b)
        lower = (0,X0*t/2,X0*t,0)
        for power, value in ((h,same),(h-1,lower)):
            out[power] = tuple(v+w for v,w in zip(out.get(power,ZERO), value))
    return {h:vec for h,vec in out.items() if any(vec)}


def linear_factor(poly, slope, intercept):
    deriv = theta(poly)
    return {h:tuple(slope*v+intercept*w for v,w in zip(deriv.get(h,ZERO),poly.get(h,ZERO)))
            for h in deriv.keys() | poly.keys()}


def signed_components(c_values,d_values):
    even, odd = components(max(1,*c_values,*d_values))
    tables = []
    for parity, offsets, initial in ((0,c_values,even),(1,d_values,odd)):
        table = {c:dict(enumerate(initial[c])) for c in set(offsets) if c>=0}
        if min(offsets)<0:
            poly = {0:J} if parity==0 else {0:tuple(j+2*t for j,t in zip(J,T))}
            for c in range(-parity,min(offsets)-1,-1):
                poly = linear_factor(poly,3,c+parity+1)
                if c in offsets:
                    table[c] = poly
        tables.append(table)
    return tables


def coordinate_vector(even_offsets, odd_offsets):
    p = len(even_offsets)
    if not p or p != len(odd_offsets):
        raise ValueError("supply equal nonempty periods of integer offsets")
    even, odd = signed_components(even_offsets,odd_offsets)
    rows = [list(ZERO) for _ in range(p)]
    for r, (c,d) in enumerate(zip(even_offsets,odd_offsets)):
        for poly in (even[c], odd[d]):
            for h, v in poly.items():
                row = rows[(r+h) % p]
                for i, entry in enumerate(v):
                    row[i] += entry
    c0 = even_offsets[0]
    constant = rows[0][0] - (Q(1, factorial(c0)) if c0>=0 else 0)
    return [constant] + [v for row in rows for v in row[1:]]


def decide(even_offsets, odd_offsets):
    vector = coordinate_vector(even_offsets,odd_offsets)
    for i, entry in enumerate(vector[1:]):
        if entry:
            lag, component = divmod(i,3)
            return ('transcendental', lag, ('J','T','B1')[component], entry)
    return ('rational', vector[0])


def offsets(word):
    return tuple(map(int, word.split(',')))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--even', type=offsets, required=True)
    parser.add_argument('--odd', type=offsets, required=True)
    args = parser.parse_args()
    print(*decide(args.even, args.odd))
