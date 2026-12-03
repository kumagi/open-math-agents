"""Compare the Gaussian product formulas with direct signed pairs at 2q²."""
from math import isqrt


def predicted(q):
    rest = q
    product_one = product_five = 1
    exponent_five = 0
    p = 3
    while p*p <= rest:
        e = 0
        while rest%p == 0:
            e += 1
            rest //= p
        if p%8 == 1:
            product_one *= 2*e+1
        elif p%8 == 5:
            product_five *= 2*e+1
            exponent_five += e
        p += 2
    if rest>1 and rest%8 == 1:
        product_one *= 3
    if rest>1 and rest%8 == 5:
        product_five *= 3
        exponent_five += 1
    excess = (-1)**exponent_five
    same = 2*product_one*(product_five+excess)
    other = 2*product_one*(product_five-excess)
    return (same,other) if q*q%16 == 1 else (other,same)


def direct(q):
    norm = 2*q*q
    counts = {1:0,9:0}
    for x in range(1,isqrt(norm)+1,2):
        y = isqrt(norm-x*x)
        if x*x+y*y == norm:
            assert x*x%16 == y*y%16 and y>0
            counts[x*x%16] += 4
    return counts[1],counts[9]


if __name__ == '__main__':
    totals = [0,0]
    for q in range(1,8192,2):
        actual = direct(q)
        assert actual == predicted(q), (q,actual,predicted(q))
        for j in (0,1):
            totals[j] += actual[j]
    print('Verified signed ordered counts for all 4096 odd q through 8191.')
    print('Total in low classes 1 and 9:',*totals)
    for q in (1,5,17,25,41,65,85):
        print(q,*direct(q))
