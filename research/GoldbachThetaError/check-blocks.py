"""Independently cover the finite range by intervals using integer primorial bounds."""
from math import isqrt, prod

N = 5_000_000
Q = 64
UNIT = Q * 10**9

def logs(value):
    k = (value**Q).bit_length()-1
    return k * 693147180, (k+1) * 693147181

def primes():
    # Odd-only Eratosthenes. Index i represents 2*i+1.
    good = bytearray([1]) * ((N+1)//2)
    good[0] = 0
    for i in range(1, (isqrt(N)+1)//2):
        if good[i]:
            p = 2*i+1
            start = (p*p)//2
            good[start::p] = bytes((len(good)-1-start)//p+1)
    yield 2
    yield from (2*i+1 for i, ok in enumerate(good) if ok)

def weight_table(bound):
    phi = list(range(bound+1))
    mu = [1] * (bound+1)
    for p in range(2,bound+1):
        if phi[p] == p:
            for m in range(p,bound+1,p):
                phi[m] -= phi[m]//p
                mu[m] = -mu[m]
            for m in range(p*p,bound+1,p*p):
                mu[m] = 0
    sums = [0]
    for m in range(1,bound+1):
        add = 0
        if m > 1 and m%2 and mu[m]:
            add = -(-logs(m)[1]//phi[m])
        sums.append(sums[-1]+add)
    return sums

def main():
    ps = primes()
    head = next(ps, None)
    def segment_product(hi):
        nonlocal head
        values = []
        while head is not None and head <= hi:
            values.append(head)
            head = next(ps, None)
        return prod(values)
    lo,hi = logs(segment_product(50001))
    weights = weight_table(isqrt(N))
    a = 50002
    blocks = max_num = 0
    max_den = 1
    worst = None
    while a <= N:
        b = min(N,a+max(32,a//2500)-1)
        sl,su = logs(segment_product(b))
        right = hi+su
        cutoff = isqrt(b//isqrt(isqrt(a)))
        numerator = 24*max(b*UNIT-lo,right-a*UNIT)*weights[cutoff]
        denominator = a*UNIT**2
        if numerator > denominator:
            raise ArithmeticError((a,b,numerator,denominator))
        if numerator*max_den > max_num*denominator:
            max_num,max_den,worst = numerator,denominator,(a,b)
        lo,hi = lo+sl,right
        a = b+1
        blocks += 1
    print("covering intervals",blocks)
    print("maximum normalized interval bound",max_num,"/",max_den)
    print("on inclusive interval",*worst)
if __name__ == "__main__":
    main()
