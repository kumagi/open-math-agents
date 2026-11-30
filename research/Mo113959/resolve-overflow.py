"""Recompute the out-of-range orbits and certify the large prime factors."""
import argparse
from functools import cache
from itertools import count
import json
from math import gcd, isqrt, prod
from pathlib import Path

BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
UINT64_LIMIT = 1 << 64


def small_primes(limit):
    primes = []
    for n in range(2, limit + 1):
        if all(n % p for p in primes if p <= isqrt(n)):
            primes.append(n)
    return primes


TRIAL = small_primes(1000)


def passes_strong_tests(n):
    if n < 2:
        return False
    for a in BASES:
        if n % a == 0:
            return n == a
    odd_part = n - 1
    twos = 0
    while odd_part % 2 == 0:
        twos += 1
        odd_part //= 2
    for a in BASES:
        residue = pow(a, odd_part, n)
        if residue in (1, n - 1):
            continue
        for _ in range(1, twos):
            residue = residue * residue % n
            if residue == n - 1:
                break
        else:
            return False
    return True


def split(n):
    for c in count(1):
        u, v = c + 1, c + 1
        for _ in range(300000):
            u = (u*u + c) % n
            v = (v*v + c) % n
            v = (v*v + c) % n
            d = gcd(u - v, n)
            if d == n:
                break
            if d > 1:
                return d
    raise RuntimeError("unreachable")


@cache
def prime_factors(n):
    if n == 1:
        return ()
    for p in TRIAL:
        if p*p > n:
            return (n,)
        if n % p == 0:
            return (p, *prime_factors(n // p))
    # Above the uint64 range this is a factoring shortcut. Every resulting
    # wide-orbit prime is accepted only after its Lucas certificate verifies.
    if passes_strong_tests(n):
        return (n,)
    d = split(n)
    return tuple(sorted(prime_factors(d) + prime_factors(n // d)))


@cache
def minimum_factor(n):
    for p in TRIAL:
        if p*p > n:
            return n
        if n % p == 0:
            return p
    return min(prime_factors(n))


def certify_prime(n, certificates):
    if n in certificates:
        return
    if n == 2:
        certificates[n] = [1, []]
        return
    factors = prime_factors(n - 1)
    for q in set(factors):
        certify_prime(q, certificates)
    for a in range(2, min(n, 100002)):
        if pow(a, n - 1, n) == 1 and all(
            gcd(pow(a, (n - 1) // q, n) - 1, n) == 1 for q in set(factors)
        ):
            certificates[n] = [a, list(factors)]
            return
    raise ValueError(f"no Lucas witness for {n}")


def verify_certificates(certificates):
    proven = set()
    for n, (a, factors) in sorted(certificates.items()):
        if n != 2:
            assert n > 2 and all(q in proven for q in factors)
            assert prod(factors) == n - 1 and pow(a, n - 1, n) == 1
            assert all(gcd(pow(a, (n - 1) // q, n) - 1, n) == 1 for q in set(factors))
        proven.add(n)


def resolve(path, certificate_path):
    starts = [int(line.split()[1]) for line in path.read_text().splitlines()
              if line.startswith("unresolved\t")]
    certificates, large_terms = {}, {}
    for start in starts:
        n = start
        for length in count():
            if n >= UINT64_LIMIT:
                factors = large_terms.setdefault(n, prime_factors(n))
                assert prod(factors) == n
                for p in set(factors):
                    certify_prime(p, certificates)
                p = min(factors)
            else:
                p = minimum_factor(n)
            if p == n:
                print("resolved", start, length, n, sep="\t", flush=True)
                break
            n += n // p - 1
    verify_certificates(certificates)
    certificate_path.write_text(json.dumps(
        {"large_term_factors": large_terms, "prime_certificates": certificates}, indent=2
    ) + "\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scan", type=Path)
    parser.add_argument("certificate_output", type=Path)
    args = parser.parse_args()
    resolve(args.scan, args.certificate_output)
