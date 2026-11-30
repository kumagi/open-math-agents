"""Check every accelerated step with supplied factorizations and Lucas witnesses."""

import argparse
import json
from math import gcd, prod
from pathlib import Path


def certified_primes(data):
    verified = set()
    for n, (base, factors) in sorted((int(n), entry) for n, entry in data.items()):
        if n == 2:
            assert base == 1 and factors == []
        else:
            assert n > 2 and all(q in verified for q in factors)
            assert prod(factors) == n - 1
            assert pow(base, n - 1, n) == 1
            assert all(gcd(pow(base, (n - 1) // q, n) - 1, n) == 1 for q in set(factors))
        verified.add(n)
    return verified


def replay(bound, factors, primes):
    records = ["record\t2\t2\t2\t4\t0\t0"]
    events, max_diff, unaligned, non_twins = 1, 2, 0, 0
    i, current = 2, 4
    while i < bound:
        offset = current - i - 1
        assert offset > 0 and offset % 2 == 1
        earliest_even = min((2*p*(i//(2*p)+1) for p in factors(offset)), default=bound+1)
        earliest_odd = bound+1
        for p in factors(offset+2):
            q = (i-2)//p + 1
            if q % 2 == 0:
                q += 1
            earliest_odd = min(earliest_odd, p*q+2)
        n = min(earliest_even, earliest_odd)
        if n > bound:
            current += bound-i
            break
        prior = current + n-1-i
        d = gcd(n-2 if n % 2 else n, prior)
        assert d > 1
        current, i = prior+d, n
        events += 1
        if d > max_diff:
            max_diff = d
            alignment = int(n == d+2 and prior == 2*d)
            twin = int(primes(d) and primes(d-2))
            if d > 5:
                unaligned += not alignment
                non_twins += not twin
            records.append("\t".join(map(str, ("record", n, d, prior, current, alignment, twin))))
    records.append("\t".join(map(str, (
        "complete", bound, current, events, len(records), max_diff, unaligned, non_twins
    ))))
    return records


def audit(trace, certificate):
    data = json.loads(certificate.read_text())
    proven = certified_primes(data["prime_certificates"])
    offsets = {int(n): factors for n, factors in data["offset_factors"].items()}
    for n, factors in offsets.items():
        assert prod(factors) == n and all(p in proven for p in factors)
    rows = trace.read_text().splitlines()
    bound = int(rows[-1].split()[1])
    assert replay(bound, offsets.__getitem__, proven.__contains__) == rows
    print(rows[-1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    audit(args.trace, args.certificate)
