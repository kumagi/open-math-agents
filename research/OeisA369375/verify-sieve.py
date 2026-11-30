"""Check each listed divisor with independent modular exponentiation."""

import argparse
from math import isqrt
from pathlib import Path


def primes_up_to(bound):
    prime = bytearray(b"\x01") * (bound + 1)
    prime[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if prime[p]:
            prime[p * p :: p] = bytes((bound - p * p) // p + 1)
    return prime


def verify(path):
    lines = path.read_text().splitlines()
    tag, n, last_k, bound, rules, survivor_count = lines[-1].split()
    assert tag == "complete"
    n, last_k, bound, rules, survivor_count = map(int, (n, last_k, bound, rules, survivor_count))
    assert len(lines) == last_k
    prime = primes_up_to(bound)
    span = 1 << n
    survivors = 0
    for expected_k, line in enumerate(lines[:-1], 2):
        tag, index, k, *data = line.split()
        assert (int(index), int(k)) == (n, expected_k)
        if tag == "divisor":
            (p,) = map(int, data)
            assert 3 <= p <= bound and prime[p]
            assert (pow(2, span * expected_k - 1, p) + 1 - pow(2, span - 1, p)) % p == 0
            assert p < (1 << min(span - 1, bound.bit_length()))
        else:
            assert tag == "candidate" and not data
            survivors += 1
    assert survivors == survivor_count
    print(n, last_k, bound, rules, last_k - 1 - survivors, survivors, sep="\t")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path)
    args = parser.parse_args()
    for path in args.paths:
        verify(path)
