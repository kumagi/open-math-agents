#!/usr/bin/env python3
"""Independently verify the five exclusions after the first-digit sieve."""

WITNESSES = ((1027, 13, 79), (55225, 5, 2209),
             (7260125, 5, 58081), (33671875, 5, 431),
             (563398933, 3463, 162691))

def odd_binomial_residue(n, p):
    assert n % 2 == 1
    place = 1
    while place * p <= n:
        place *= p
    modulus = place * p**3
    coefficient = 1
    total = 0
    for k in range(1, n):
        coefficient = coefficient * (n - k + 1) // k
        if k % 2:
            unit, scale = k, place
            while unit % p == 0:
                unit //= p
                scale //= p
            total = (total + 2 * (coefficient % modulus) * scale *
                     pow(unit, -1, modulus)) % modulus
    return total, modulus

for n, p, cofactor in WITNESSES:
    assert cofactor % p != 0 and n % cofactor == 0
    quotient = n // cofactor
    while quotient % p == 0:
        quotient //= p
    assert quotient == 1
    residue, modulus = odd_binomial_residue(cofactor, p)
    assert residue != 0
    print(n, p, cofactor, modulus, residue, sep='\t', flush=True)
