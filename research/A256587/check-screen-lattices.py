"""Exact checks of the triangular count and of normalized dyadic masses."""
from math import isqrt


def shells(cap, c):
    counts = [0]*(cap+1)
    for z in range(isqrt(cap//c)+1):
        for y in range(isqrt((cap-c*z*z)//6)+1):
            rem = cap-c*z*z-6*y*y
            for x in range(isqrt(rem)+1):
                counts[cap-rem+x*x] += (1+(x>0))*(1+(y>0))*(1+(z>0))
    return counts


def triangular_counts(limit):
    tri = [j*(j+1)//2 for j in range(1+isqrt(2*limit))]
    counts = [0]*(limit+1)
    for c in tri:
        if 8*c>limit: break
        for b in tri:
            rest = limit-8*c-6*b
            if rest<0: break
            for a in tri:
                if a>rest: break
                counts[limit-rest+a]+=1
    return counts


if __name__ == '__main__':
    limit = 4096
    total, even = (shells(8*limit+15,c) for c in (8,32))
    tri = triangular_counts(limit)
    assert all(8*n==total[8*t+15]-even[8*t+15] for t,n in enumerate(tri))
    print('full lattice subtraction equals eight times each count through',limit)
    for k in range(3,8):
        m = 1<<k
        for c in (8,32):
            hist = [0]*m
            for x in range(m):
                for y in range(m):
                    for z in range(m):
                        hist[(x*x+6*y*y+c*z*z)%m]+=1
            assert all(hist[j]==2*m*m for j in range(7,m,8))
    print('both local masses equal two for every 7 mod 8 target through modulus 128')
