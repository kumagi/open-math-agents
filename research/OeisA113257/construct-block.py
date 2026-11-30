"""Construct a progression of starts of composite blocks in A113257."""

import argparse
from math import isqrt


def first_primes(count):
    primes = []
    p = 2
    while len(primes) < count:
        if all(p % q for q in primes if q <= isqrt(p)):
            primes.append(p)
        p += 1
    return primes


def good_exponents(p):
    return sum(2*j*j % (p-1) == 0 for j in range(1, p))


def affine_residue(n, p):
    """Evaluate a(n) modulo p using one affine period."""
    steps, r = divmod(n, p*(p-1))
    value = sum(pow(b, 2*(r-b+1)**2, p) for b in range(1, r+1))
    return (value - steps*good_exponents(p)) % p


def construct(primes):
    start, period = 0, 1
    for offset, p in enumerate(primes):
        phase_width = period*p*(p-1)
        slope = period*good_exponents(p) % p
        phase = affine_residue(start+offset, p)*pow(slope, -1, p) % p
        start += phase*phase_width
        period = p*phase_width
        assert start < period
    return start+period, period


def verify(start, period, primes):
    assert period <= start < 2*period
    for offset, p in enumerate(primes):
        local_period = p*p*(p-1)
        assert period % local_period == 0
        assert start+offset > p
        r = (start+offset) % local_period
        # Direct finite power sum within the full period.
        assert sum(pow(b, 2*(r-b+1)**2, p) for b in range(1, r+1)) % p == 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('length', type=int)
    args = parser.parse_args()
    if args.length < 0:
        parser.error('length must be nonnegative')
    primes = first_primes(args.length)
    start, period = construct(primes)
    verify(start, period, primes)
    print(f'{args.length}\t{start}\t{period}')
    print('offsets use primes: ' + ' '.join(map(str, primes)))


if __name__ == '__main__':
    main()
