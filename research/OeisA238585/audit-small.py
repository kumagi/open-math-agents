"""Cross-check the full small-range rows using ordinary Eratosthenes sieves."""

import argparse
from math import isqrt
from pathlib import Path


def flags(limit):
    result = bytearray(b'\1') * (limit+1)
    result[0:2] = b'\0\0'
    for p in range(2, isqrt(limit)+1):
        if result[p]:
            result[p*p::p] = bytes((limit-p*p)//p+1)
    return result


def audit(trace):
    rows = [tuple(map(int, line.split()[1:])) for line in trace.read_text().splitlines()
            if line.startswith("row\t")]
    assert rows
    largest = rows[-1][1]
    is_prime = flags(2*largest**2)
    primes = [0] + [p for p in range(2, largest+1) if is_prime[p]]
    assert len(rows) == len(primes)-1
    for n, row in enumerate(rows, 1):
        p = primes[n]
        candidates = (primes[i] for i in primes[1:] if i < n)
        counts = [0]*4
        for q in candidates:
            values = [q*q+(p-1)**2, p*p+(q-1)**2, q+p+1, q*q+p*p-1]
            for k, value in enumerate(values):
                counts[k] += is_prime[value]
        limited = [min(count, cap) for count, cap in zip(counts, (2, 1, 1, 1))]
        assert row == (n, p, *limited), (row, n, p, limited)
    print(f"all {len(rows)} rows agree with independent Eratosthenes sieve")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('trace', type=Path)
    audit(parser.parse_args().trace)
