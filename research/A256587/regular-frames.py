"""Finite shell certificates for x²+y²+k z², k=3 or 6."""
from itertools import product
from math import isqrt, lcm


def vectors(weights, norm):
    a, b, c = weights
    values = []
    for x in range(-isqrt(norm // a), isqrt(norm // a) + 1):
        bound = isqrt((norm - a*x*x) // b)
        for y in range(-bound, bound + 1):
            left = norm - a*x*x - b*y*y
            z = isqrt(left // c)
            if c*z*z == left:
                values.extend((x, y, t) for t in {z, -z})
    return values


def frames(weights, d):
    first = vectors(weights, weights[0]*d*d)
    second = vectors(weights, weights[1]*d*d)
    result = set()
    denominator = weights[0]*weights[1]*d
    for a in first:
        u = [x*w for x,w in zip(a,weights)]
        for b in second:
            if sum(x*y for x,y in zip(u,b)):
                continue
            v = [x*w for x,w in zip(b,weights)]
            cross = [u[(i+1)%3]*v[(i+2)%3] - u[(i+2)%3]*v[(i+1)%3] for i in range(3)]
            if any(x % denominator for x in cross):
                continue
            rows = [min(row, tuple(-x for x in row))
                    for row in zip(a, b, (x//denominator for x in cross))]
            matrix = tuple(sorted(rows[:2]) + [rows[2]])
            columns = list(zip(*matrix))
            assert all(sum(w*x*y for w,x,y in zip(weights,a,b)) ==
                       (weights[i]*d*d if i == j else 0)
                       for i,a in enumerate(columns) for j,b in enumerate(columns))
            result.add(matrix)
    return sorted(result)


def scan(k, d):
    weights = (1,1,k)
    matrices = frames(weights,d)
    shifts = {sum(w*t for w,t in zip(weights,lows)) for lows in product((1,9),repeat=3)}
    modulus = lcm(16,8*d)
    good = {r:{m for m in range(modulus) if m%16 == r%16} for r in shifts}
    half = modulus//2
    for x in range(half+1):
        for y in range(x,half+1):
            for z in range(half+1):
                vector = (x,y,z)
                norm = (x*x + y*y + k*z*z) % modulus
                need = {r for r in shifts if norm in good[r]}
                if not need:
                    continue
                for matrix in matrices:
                    out = [sum(a*b for a,b in zip(row,vector)) for row in matrix]
                    if any(t%d or (t//d)%2 == 0 for t in out):
                        continue
                    shift = sum(w*((t//d)**2%16) for w,t in zip(weights,out))
                    need.discard(shift)
                    if not need:
                        break
                for r in need:
                    good[r].remove(norm)
    return good
