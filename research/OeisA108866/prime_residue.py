#!/usr/bin/env python3
"""Compute F(p) in Z/p^5 Z and independently check it by pairing binomials."""
import argparse

def weighted_residue(p, digits):
    modulus = p**digits
    total = (pow(2, p, p*modulus)-2)//p
    power = 1
    for k in range(1, p):
        power = 2*power % modulus
        total = (total + power*pow(k, -1, modulus)) % modulus
    return total

def odd_binomial_residue(p, digits):
    modulus = p**digits
    quotient_modulus = p**(digits-1)
    partial = 1
    total = 0
    for k in range(1, p):
        # partial is C(p-1,k-1) modulo p^(digits-1).
        inverse = pow(k, -1, quotient_modulus)
        if k % 2:
            total = (total + partial * inverse**2) % quotient_modulus
        partial = partial * (p-k) * inverse % quotient_modulus
    return 2*p*total % modulus

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('primes', nargs='+', type=int)
    parser.add_argument('--digits', type=int, default=5)
    args = parser.parse_args()
    for p in args.primes:
        result = weighted_residue(p, args.digits)
        assert result == odd_binomial_residue(p, args.digits)
        valuation = args.digits
        if result:
            valuation, unit = 0, result
            while unit % p == 0:
                unit //= p
                valuation += 1
        print(p, result, valuation, sep='\t', flush=True)

if __name__ == '__main__':
    main()
