"""Construct original positive floor witnesses and test both reduced shells."""
from itertools import permutations
from math import isqrt


def factors(n):
    p = 3
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 2
    if n > 1:
        yield n


def three_squares(m):
    for a in range(1, isqrt(m)+1, 2):
        for b in range(a, isqrt(m-a*a)+1, 2):
            c2 = m-a*a-b*b
            c = isqrt(c2)
            if c*c == c2:
                return a, b, c
    raise AssertionError(m)


def orientations(q, v):
    x, y, z = map(abs, v)
    assert x*x+y*y+8*z*z == 2*q*q
    if x*x % 16 != z*z % 16:
        x, y = y, x
    assert x*x % 16 == z*z % 16 and y*y % 16 == 10-x*x % 16
    return z*z % 16, (x,y,z)


def quaternion_bases(q):
    assert q % 4 == 3 and q >= 7
    if q == 11:
        return {1:(15,3,1), 9:(13,1,3)}
    bases = {}
    for d0 in ([2] if q % 8 == 7 else [0,4]):
        for a,b,c in permutations(three_squares(q-d0*d0)):
            for d in (d0, -d0):
                w = a*a+b*b-c*c-d*d
                v = a*c+b*d
                kind, coordinates = orientations(q,(w+2*v,w-2*v,a*d-b*c))
                bases[kind] = coordinates
    assert set(bases) == {1,9}
    return bases


def construct(q):
    inert = next((p for p in factors(q) if p % 4 == 3), None)
    if inert is None:
        return {}
    if q == 3:
        return {1:(1,3,1)}
    if q == 9:
        return {9:(3,9,3)}
    base = inert if inert >= 7 else (q if q % 4 == 3 else q//3)
    k = q//base
    result = {}
    for v in quaternion_bases(base).values():
        kind, xyz = orientations(q,[k*a for a in v])
        result[kind] = xyz
    return result


def main():
    count = [0,0,0]
    for q in range(1, 65536, 2):
        witnesses = construct(q)
        count[len(witnesses)] += 1
        for kind,(x,y,z) in witnesses.items():
            assert orientations(q,(x,y,z)) == (kind,(x,y,z))
            if kind == 9:
                indices = [(5*a-3)//2 for a in (x,y,z)]
                r,s,t = [(i+1)*(i+2)//4 for i in indices]
                assert (r%5,s%5,t%5) == (4,1,4)
                assert 8*(r+s+8*t)+9 == 25*q*q
        if q < 512:
            # Separate direct norm search; x is determined by y,z.
            possible = set()
            for z in range(1, q//2+1, 2):
                m = 2*q*q-8*z*z
                for y in range(1, isqrt(m)+1, 2):
                    x = isqrt(m-y*y)
                    if x*x+y*y == m and x%2 == 1:
                        possible.add(z*z%16)
            assert possible == set(witnesses), (q,possible,witnesses)
    print("Odd q through 65535. Neither, one, both residue systems:", *count)
    print("Both systems independently searched for all odd q through 511")
    print("Exceptional single systems: q=3 only low square 1; q=9 only low square 9")


if __name__ == '__main__':
    main()
