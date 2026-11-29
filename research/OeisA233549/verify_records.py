"""Verify the record minima using Python's arbitrary-precision integers."""

from math import gcd, prod
from pathlib import Path
import sys


def factors(value):
    result = {}
    divisor = 2
    while divisor * divisor <= value:
        while value % divisor == 0:
            result[divisor] = result.get(divisor, 0) + 1
            value //= divisor
        divisor += 1
    if value > 1:
        result[value] = result.get(value, 0) + 1
    return result


def totient(value):
    return prod(p ** (e - 1) * (p - 1) for p, e in factors(value).items())


def trial_prime(value):
    return factors(value) == {value: 1}


def certified_prime(root):
    value = root * root + 1
    if value % 2 == 0:
        return value == 2
    remaining = set(factors(root))
    for base in range(2, min(value, 128)):
        if pow(base, value - 1, value) != 1:
            return False
        for prime in tuple(remaining):
            common = gcd(pow(base, (value - 1) // prime, value) - 1, value)
            if common == 1:
                remaining.remove(prime)
            elif common != value:
                return False
        if not remaining:
            return True
    raise ValueError(f"Unresolved candidate {value}")


def verify_records(path):
    count = 0
    for line in Path(path).read_text().splitlines():
        if not line.startswith("record\t"):
            continue
        n, p, root, value = map(int, line.split("\t")[1:])
        if not 2 <= p < n or not trial_prime(p):
            raise ValueError(f"Invalid witness index {p} for {n}")
        if root != (p + 1) * totient(n - p) or value != root * root + 1:
            raise ValueError(f"Inconsistent root or prime at {n}")
        if not certified_prime(root):
            raise ValueError(f"Composite record value at {n}")
        for q in range(2, p):
            if trial_prime(q) and certified_prime((q + 1) * totient(n - q)):
                raise ValueError(f"Smaller witness {q} at {n}")
        count += 1
    if count == 0:
        raise ValueError("No record rows")
    return count


if __name__ == "__main__":
    print(f"Verified {verify_records(sys.argv[1])} record minima.")
