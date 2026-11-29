#!/usr/bin/env python3
"""Independently verify the four exclusions after the first-digit sieve."""
from fractions import Fraction

WITNESSES = ((1027, 13, 79), (55225, 5, 2209),
             (7260125, 5, 58081), (33671875, 5, 431))

def odd_binomial_sum(n):
    assert n % 2 == 1
    coefficient = 1
    total = Fraction()
    for k in range(1, n):
        coefficient = coefficient * (n - k + 1) // k
        if k % 2:
            total += Fraction(2 * coefficient, k)
    return total

for n, p, cofactor in WITNESSES:
    assert cofactor % p != 0 and n % cofactor == 0
    quotient = n // cofactor
    while quotient % p == 0:
        quotient //= p
    assert quotient == 1
    result = odd_binomial_sum(cofactor)
    residue = result.numerator % p**3
    assert residue != 0
    print(n, p, cofactor, residue, sep='\t', flush=True)
