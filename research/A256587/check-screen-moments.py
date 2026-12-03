"""Exact witness-index totals, counted once per successful (n,i)."""
from bisect import bisect_right
from math import isqrt


def shifts(limit):
    return [w for i in range(isqrt(2*limit)+1)
            if (w := 2*((i+1)*(i+2)//4)) <= limit]


def binary_norms(limit):
    norm = bytearray(limit+1)
    for v in range(isqrt(limit//3)+1):
        base = 3*v*v
        for u in range(isqrt(limit-base)+1):
            norm[base+u*u] = 1
    return norm


def factor_test(n):
    p = 3
    while p*p <= n:
        e = 0
        while n%p == 0:
            e += 1
            n //= p
        if p%3 == 2 and e%2:
            return False
        p += 2
    return n%3 != 2


def totals(n, norms):
    values = shifts(n)
    even = odd = single = 0
    for m in range(n+1):
        hits = (sum(norms[4*m+d] for d in (1,3,9)) if m%2 else norms[4*m+7])
        if hits:
            count = bisect_right(values,n-m)
            if m%2:
                odd += count
                single += hits*count
            else:
                even += count
    return even,odd,single


if __name__ == '__main__':
    norms = binary_norms(4*2**20+9)
    assert all(bool(norms[n]) == factor_test(n) for n in range(1,65536,2))
    for n in (64,4096,65536,1048576):
        even,odd,singles = totals(n,norms)
        if n==64:
            ref=[0,0]
            for j in range(n+1):
                for shift in shifts(j):
                    m=j-shift
                    ref[j%2]+=any(norms[4*m+d] for d in ((1,3,9) if j%2 else (7,)))
            assert ref==[even,odd]
        print(n,'even',even,'odd union',odd,'odd sum of three channels',singles)
